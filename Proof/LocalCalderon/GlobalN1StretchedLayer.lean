module

public import Proof.LocalCalderon.GlobalN1BulkStretch
public import Proof.LocalCalderon.GlobalN1TrialHalfSpaceCaller
public import Proof.LocalCalderon.GlobalN1FullBoundaryLayer

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology
open CalderonPatch.BoundaryLayer

variable {d : ℕ}

@[expose] def leadingLayerDirection (ξ : Fin d → ℝ) (ρ : ℝ) : Fin (d + 1) → ℂ :=
  Fin.cases (-(ρ : ℂ)) (fun i => Complex.I * (ξ i : ℂ))

structure StretchedLayer (ξ : Fin d → ℝ) (a : E d → ℂ) (ρ : E d → ℝ)
    (K : Set (E d)) (R : ℝ) where
  wave : ℕ → E (d + 1) → ℂ
  jet : ℕ → E d × ℝ → Option (Fin (d + 1)) → ℂ
  smooth : ∀ k, ContDiff ℝ ∞ (wave k)
  support : ∀ k, tsupport (wave k) ⊆ euclideanCollar d '' (K ×ˢ Icc (-R) R)
  trace : ∀ k y, wave k (euclideanCollar d (y, 0)) = tangentialWave ξ (reciprocalFrequency k) y * a y
  value_read : ∀ k y s,
    wave k (euclideanCollar d (y, reciprocalFrequency k * s)) =
      tangentialWave ξ (reciprocalFrequency k) y * jet k (y, s) none
  first_read : ∀ k y s i,
    (reciprocalFrequency k : ℂ) * partialD i (wave k) (euclideanCollar d (y, reciprocalFrequency k * s)) =
      tangentialWave ξ (reciprocalFrequency k) y * jet k (y, s) (some i)
  moment_bound : ∀ r : ℕ, ∃ J c : ℝ, 0 ≤ J ∧ 0 < c ∧
    ∀ k y, y ∈ K → ∀ s ≥ 0, ∀ i, s ^ r * ‖jet k (y, s) i‖ ≤ J * Real.exp (-c * s)
  limit : ∀ y ∈ K, ∀ s ≥ 0, ∀ i,
    Tendsto (fun k => jet k (y, s) i) atTop
      (𝓝 ((i.elim 1 (leadingLayerDirection ξ (ρ y))) *
        ((Real.exp (-(ρ y) * s) : ℝ) : ℂ) * a y))

namespace StretchedLayer

variable {ξ : Fin d → ℝ} {a : E d → ℂ} {ρ : E d → ℝ} {K : Set (E d)} {R : ℝ}
  (L : StretchedLayer ξ a ρ K R)

theorem jet_eq_zero_above (k : ℕ) (y : E d) {s : ℝ}
    (hs : R < reciprocalFrequency k * s) (i : Option (Fin (d + 1))) :
    L.jet k (y, s) i = 0 := by
  let p := euclideanCollar d (y, reciprocalFrequency k * s)
  have hp : p ∉ tsupport (L.wave k) := by
    intro hp
    obtain ⟨z, hz, he⟩ := L.support k hp
    have hz' : z = (y, reciprocalFrequency k * s) := (euclideanCollar d).injective he
    rw [hz'] at hz
    exact (not_le.mpr hs) hz.2.2
  have hw : tangentialWave ξ (reciprocalFrequency k) y ≠ 0 := Complex.exp_ne_zero _
  cases i with
  | none =>
    have he := L.value_read k y s
    rw [show L.wave k p = 0 from image_eq_zero_of_notMem_tsupport hp] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hw
  | some i =>
    have he := L.first_read k y s i
    rw [show partialD i (L.wave k) p = 0 from partialD_eq_zero_of_notMem_tsupport hp i,
      mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hw

theorem jet_continuous (k : ℕ) (i : Option (Fin (d + 1))) :
    Continuous (fun p => L.jet k p i) := by
  let h := reciprocalFrequency k
  let x (p : E d × ℝ) := euclideanCollar d (p.1, h * p.2)
  let v (p : E d × ℝ) := tangentialWave (-ξ) h p.1
  have hx : Continuous x := (euclideanCollar d).continuous.comp
    (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have hv : Continuous v := (tangentialWave_contDiff (-ξ) h).continuous.comp continuous_fst
  have hp (p : E d × ℝ) : v p * tangentialWave ξ h p.1 = 1 := by
    rw [mul_comm]
    exact tangentialWave_neg_mul ξ h p.1
  cases i with
  | none =>
    apply (hv.mul ((L.smooth k).continuous.comp hx)).congr
    intro p
    change v p * L.wave k (x p) = _
    rw [L.value_read, ← mul_assoc, hp, one_mul]
  | some i =>
    have hd : Continuous (partialD i (L.wave k)) :=
      ((L.smooth k).continuous_fderiv (by simp)).clm_apply continuous_const
    apply (hv.mul (continuous_const.mul (hd.comp hx))).congr
    intro p
    change v p * ((h : ℂ) * partialD i (L.wave k) (x p)) = _
    rw [L.first_read, ← mul_assoc, hp, one_mul]

end StretchedLayer

@[expose] def stretchedJetTerm (η : ℝ → ℝ) (ξ : Fin d → ℝ) (V : E d × ℝ → ℂ)
    (y : E d) (s : ℝ) (i : Option (Fin (d + 1))) (h : ℝ) : ℂ :=
  i.elim ((η (h * s) : ℂ) * V (y, s))
    (Fin.cases (stretchedProfileNormal η V y s h)
      (fun j => stretchedProfileTangent η ξ V y s j h))

theorem continuous_stretchedJetTerm {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η)
    (ξ : Fin d → ℝ) (V : E d × ℝ → ℂ) (y : E d) (s : ℝ)
    (i : Option (Fin (d + 1))) : Continuous (stretchedJetTerm η ξ V y s i) := by
  cases i with
  | none =>
    exact (Complex.continuous_ofReal.comp
      (hη.continuous.comp (continuous_id'.mul continuous_const))).mul continuous_const
  | some i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_stretchedProfileNormal hη V y s
    · exact continuous_stretchedProfileTangent hη.continuous ξ V y s j

theorem mul_norm_product_le {s B C : ℝ} (hs : 0 ≤ s)
    {u v : ℂ} (hu : ‖u‖ ≤ B) (hv : s * ‖v‖ ≤ C) :
    s * ‖u * v‖ ≤ B * C := by
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul hu hv (mul_nonneg hs (norm_nonneg _)) ((norm_nonneg _).trans hu)

private theorem mul_norm_add_le {s B C : ℝ} (hs : 0 ≤ s) {u v : ℂ}
    (hu : s * ‖u‖ ≤ B) (hv : s * ‖v‖ ≤ C) : s * ‖u + v‖ ≤ B + C := by
  calc
    _ ≤ s * (‖u‖ + ‖v‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
    _ ≤ _ := by rw [mul_add]; exact add_le_add hu hv

theorem stretchedJetTerm_moment_le
    (η : ℝ → ℝ) (ξ : Fin d → ℝ) (V : E d × ℝ → ℂ)
    (y : E d) (s h : ℝ) (r : ℕ) (hs : 0 ≤ s) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    {B F C : ℝ} (hB : 1 ≤ B) (hF : 0 ≤ F)
    (hη : |η (h * s)| ≤ B) (hη' : |deriv η (h * s)| ≤ B)
    (hξ : ∀ j, |ξ j| ≤ F)
    (hval : s ^ r * ‖V (y, s)‖ ≤ C)
    (hn : s ^ r * ‖splitNormal V y s‖ ≤ C)
    (ht : ∀ j, s ^ r * ‖splitFirst V y s j‖ ≤ C)
    (i : Option (Fin (d + 1))) :
    s ^ r * ‖stretchedJetTerm η ξ V y s i h‖ ≤ B * (B + F + 2) * C := by
  have hhC : ‖(h : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, abs_of_nonneg (show 0 ≤ h from hh)] using hh₁
  have hηC : ‖(η (h * s) : ℂ)‖ ≤ B := by simpa [Complex.norm_real] using hη
  have hηC' : ‖((deriv η (h * s) : ℝ) : ℂ)‖ ≤ B := by simpa [Complex.norm_real] using hη'
  have hpow : 0 ≤ s ^ r := pow_nonneg hs _
  have hC : 0 ≤ C := (mul_nonneg hpow (norm_nonneg _)).trans hval
  have hbig : B ≤ B * (B + F + 2) := by nlinarith
  cases i with
  | none =>
    exact (mul_norm_product_le hpow hηC hval).trans (mul_le_mul_of_nonneg_right hbig hC)
  | some i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change s ^ r * ‖stretchedProfileNormal η V y s h‖ ≤ _
      unfold stretchedProfileNormal
      have hp : ‖(h : ℂ) * ((deriv η (h * s) : ℝ) : ℂ)‖ ≤ B := by
        rw [norm_mul]
        exact (mul_le_mul hhC hηC' (norm_nonneg _) (by positivity)).trans_eq (one_mul _)
      exact (mul_norm_add_le hpow (mul_norm_product_le hpow hp hval)
        (mul_norm_product_le hpow hηC hn)).trans (by
          have hb : B + B ≤ B * (B + F + 2) := by nlinarith
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right hb hC)
    · change s ^ r * ‖stretchedProfileTangent η ξ V y s j h‖ ≤ _
      unfold stretchedProfileTangent
      have hip : ‖Complex.I * (ξ j : ℂ)‖ ≤ F := by
        simpa [norm_mul, Complex.norm_I, Complex.norm_real] using hξ j
      have he := mul_norm_product_le hpow hηC
        (mul_norm_add_le hpow (mul_norm_product_le hpow hip hval)
          (mul_norm_product_le hpow hhC (ht j)))
      have hb : B * (F + 1) ≤ B * (B + F + 2) := by nlinarith
      rw [← add_mul, ← mul_assoc] at he
      exact he.trans (mul_le_mul_of_nonneg_right hb hC)


theorem tsupport_bump_subset_Icc (η : ContDiffBump (0 : ℝ)) :
    tsupport (η : ℝ → ℝ) ⊆ Icc (-η.rOut) η.rOut := by
  rw [η.tsupport_eq]
  intro t ht
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at ht
  exact ht

theorem stretchedJetTerm_zero {η : ℝ → ℝ} (hη : η 0 = 1)
    (ξ : Fin d → ℝ) (ρ : ℝ) (V : E d × ℝ → ℂ) (y : E d) (a : ℂ)
    (hV : ∀ s, V (y, s) = (Real.exp (-ρ * s) : ℝ) • a)
    (s : ℝ) (i : Option (Fin (d + 1))) :
    stretchedJetTerm η ξ V y s i 0 =
      i.elim 1 (leadingLayerDirection ξ ρ) * (Real.exp (-ρ * s) : ℂ) * a := by
  have hn : splitNormal V y s = (-(ρ : ℂ)) * ((Real.exp (-ρ * s) : ℂ) * a) := by
    unfold splitNormal
    rw [show (fun t : ℝ => V (y, t)) = fun t => (Real.exp (-ρ * t) : ℝ) • a from funext hV]
    have h0 : HasDerivAt (fun x : ℝ => -ρ * x) (-ρ) s := by
      simpa using (hasDerivAt_id s).const_mul (-ρ)
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h0.exp).mul_const a
    convert h2.deriv using 1 <;> simp [Complex.real_smul, mul_assoc, mul_comm, mul_left_comm]
  cases i with
  | none => simp [stretchedJetTerm, hη, hV, Complex.real_smul]
  | some i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [stretchedJetTerm, stretchedProfileNormal, hη, leadingLayerDirection, hn, mul_assoc]
    · simp [stretchedJetTerm, stretchedProfileTangent, hη, leadingLayerDirection, hV,
        Complex.real_smul, mul_assoc]

set_option maxHeartbeats 800000 in
@[expose] def StretchedLayer.ofFullWave {ξ : Fin d → ℝ} {V K : Set (E d)}
    (B : BoundaryLayerCoefficients ξ V) (hV : IsOpen V) (hK : IsCompact K)
    (hKV : K ⊆ V) (q : ℕ → E d → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) V)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a V) (ha0 : ∀ z ∉ K, a z = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) : StretchedLayer ξ a B.kappa K η.rOut := by
  let L := B.fullProfile hV hK.isClosed q hq a
  let W := B.fullWave hV hK.isClosed q hq a η M
  let J (y : E d) (s : ℝ) (i : Option (Fin (d + 1))) (h : ℝ) :=
    ∑ j ∈ range (M + 1), (h : ℂ)^j * stretchedJetTerm η ξ (L j) y s i h
  let w (k : ℕ) := W (reciprocalFrequency k) ∘ (euclideanCollar d).symm
  have hw (k : ℕ) : w k ∘ euclideanCollar d = W (reciprocalFrequency k) := by
    funext p
    simp only [w, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hs (k : ℕ) : ContDiff ℝ ∞ (w k) :=
    (B.fullWave_contDiff hV hK.isClosed hKV q hq a ha ha0 η M _).comp
      (euclideanCollar d).symm.contDiff
  refine ⟨w, fun k p i => J p.1 p.2 i (reciprocalFrequency k), hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k y hy
    refine ⟨(euclideanCollar d).symm y, ?_, (euclideanCollar d).apply_symm_apply y⟩
    have he := B.fullWave_tsupport_subset hV hK.isClosed q hq a ha ha0 η M
      (reciprocalFrequency k) (tsupport_comp_subset_preimage _ (euclideanCollar d).symm.continuous hy)
    exact ⟨he.1, tsupport_bump_subset_Icc η he.2⟩
  · intro k y
    exact (congrFun (hw k) (y, 0)).trans
      (B.fullWave_face hV hK.isClosed q hq a η M (reciprocalFrequency k) y)
  · intro k y s
    rw [show w k (euclideanCollar d (y, reciprocalFrequency k * s)) =
      W (reciprocalFrequency k) (y, reciprocalFrequency k * s) from congrFun (hw k) _]
    dsimp only [W]
    rw [B.fullWave_stretched_value hV hK.isClosed q hq a η M y s (reciprocalFrequency_pos k).ne']
    congr 1
    simp only [J, stretchedJetTerm, Option.elim, mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  · intro k y s i
    let p := (y, reciprocalFrequency k * s)
    have hd := (hs k).differentiable (by simp) (euclideanCollar d p)
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [modelPartial_euclideanCollar_normal hd, hw]
      exact B.fullWave_stretched_normal hV hK.isClosed q hq a hKV ha ha0 η M y s
        (reciprocalFrequency_pos k).ne'
    · rw [modelPartial_euclideanCollar_tangent hd j, hw]
      exact B.fullWave_stretched_tangent hV hK.isClosed q hq a hKV ha ha0 η M y s j
        (reciprocalFrequency_pos k).ne'
  · intro r
    obtain ⟨c, C, hc, hC, hb⟩ :=
      B.exists_uniform_actual_fullLayerJet_moment_exp_bound hV hK hKV q hq a ha ha0 M r
    obtain ⟨Bη, hBη, hbη⟩ := exists_cutoff_two_jet_bound η
    let D := max 1 Bη
    let F := ∑ j : Fin d, |ξ j|
    have hF : 0 ≤ F := sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨(M + 1 : ℕ) * (D * (D + F + 2) * C), c, by positivity, hc, ?_⟩
    intro k y hy s hs' i
    let h := reciprocalFrequency k
    have hh := (reciprocalFrequency_pos k).le
    have hh₁ := reciprocalFrequency_le_one k
    have hbJ (j : ℕ) (hj : j ∈ range (M + 1)) :
        s ^ r * ‖(h : ℂ)^j * stretchedJetTerm η ξ (L j) y s i h‖ ≤
          D * (D + F + 2) * (C * Real.exp (-c * s)) := by
      have hhj : ‖(h : ℂ)^j‖ ≤ 1 := by
        simpa [norm_pow, Complex.norm_real, abs_of_nonneg (show 0 ≤ h from hh)] using (pow_le_one₀ (n := j) (show 0 ≤ h from hh) (show h ≤ 1 from hh₁))
      have hb' := hb j (by simpa [Finset.mem_range] using hj) y hy s hs'
      have ht := stretchedJetTerm_moment_le η ξ (L j) y s h r hs' hh hh₁
        (le_max_left 1 Bη) hF ((hbη _).1.trans (le_max_right 1 Bη))
        ((hbη _).2.1.trans (le_max_right 1 Bη))
        (fun i => single_le_sum (fun j _ => abs_nonneg (ξ j)) (mem_univ i))
        hb'.1 hb'.2.1 hb'.2.2.1 i
      simpa only [one_mul] using mul_norm_product_le (pow_nonneg hs' _) hhj ht
    change s ^ r * ‖J y s i h‖ ≤ _
    unfold J
    calc
      _ ≤ ∑ j ∈ range (M + 1), s ^ r * ‖(h : ℂ)^j * stretchedJetTerm η ξ (L j) y s i h‖ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hs' _)
      _ ≤ ∑ _j ∈ range (M + 1), D * (D + F + 2) * (C * Real.exp (-c * s)) :=
        sum_le_sum hbJ
      _ = _ := by simp [mul_assoc]
  · intro y hy s hsn i
    have hcont : Continuous (J y s i) := by
      apply continuous_finsetSum
      intro j hj
      exact (Complex.continuous_ofReal.pow j).mul (continuous_stretchedJetTerm η.contDiff ξ (L j) y s i)
    have hη : η 0 = 1 := η.one_of_mem_closedBall (Metric.mem_closedBall_self η.rIn_pos.le)
    have he : J y s i 0 = i.elim 1 (leadingLayerDirection ξ (B.kappa y)) *
        (Real.exp (-B.kappa y * s) : ℂ) * a y := by
      unfold J
      rw [sum_eq_single 0]
      · simpa using stretchedJetTerm_zero hη ξ (B.kappa y) (L 0) y (a y)
          (B.fullProfile_zero_order hV hK.isClosed q hq a y) s i
      · intro j hj hn0
        simp [zero_pow hn0]
      · intro h0
        exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ M))).elim
    rw [← he]
    exact hcont.continuousAt.tendsto.comp tendsto_reciprocalFrequency

@[simp] theorem StretchedLayer.ofFullWave_wave {ξ : Fin d → ℝ} {V K : Set (E d)}
    (B : BoundaryLayerCoefficients ξ V) (hV : IsOpen V) (hK : IsCompact K)
    (hKV : K ⊆ V) (q : ℕ → E d → ℂ) (hq : ∀ j, ContDiffOn ℝ ∞ (q j) V)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a V) (ha0 : ∀ z ∉ K, a z = 0)
    (η : ContDiffBump (0 : ℝ)) (M k : ℕ) :
    (StretchedLayer.ofFullWave B hV hK hKV q hq a ha ha0 η M).wave k =
      B.fullWave hV hK.isClosed q hq a η M (reciprocalFrequency k) ∘ (euclideanCollar d).symm := rfl

section LiftNorm

open LocalCalderon.Global.Cap LocalCalderon.Global.ElectricCap FinAtlas
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

-- The finite-dimensional component estimate is reused from GlobalN1TrialHalfSpaceCaller.
private theorem scaled_opNorm_le_of_axis {d : ℕ} (L : E d →L[ℝ] ℂ) {h C : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ C) (hb : ∀ i : Fin d, h * ‖L (axis i)‖ ≤ C) :
    h * ‖L‖ ≤ (d : ℝ) * C := by
  rw [← Real.norm_of_nonneg hh, ← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hC)
  intro x
  have hx : x = ∑ i : Fin d, x i • (axis i : E d) := by
    simpa [axis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
  calc
    _ = ‖∑ i : Fin d, x i • (h • L) (axis i)‖ := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul]
    _ ≤ ∑ i : Fin d, ‖x i • (h • L) (axis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, ‖x‖ * C := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, smul_apply, norm_smul, Real.norm_of_nonneg hh]
      exact mul_le_mul (PiLp.norm_apply_le x i) (hb i) (mul_nonneg hh (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by simp; ring


theorem StretchedLayer.traceLiftJets_scaled_bound
    {ξ : Fin d → ℝ} {a : E d → ℂ} {ρ : E d → ℝ} {K : Set (E d)} {R : ℝ}
    (L : StretchedLayer ξ a ρ K R) (hK : IsCompact K)
    (D : ProductBoundaryChart (d + 1) M) (𝒜 : FinAtlas (d + 1) M)
    (μ : Measure M) [IsFiniteMeasure μ] {Γ : Set M}
    (hrect : euclideanCollar d '' (K ×ˢ Icc (-R) R) ⊆ splitL (d + 1) ⁻¹' D.ambient)
    (v : ℕ → traceLifts (m := d) Γ)
    (hvS : ∀ k, tsupport (v k : M → ℂ) ⊆ D.coord.source)
    (hvR : ∀ k, EqOn (L.wave k) ((v k : M → ℂ) ∘ modelChartInverse D) (modelChartTarget D)) :
    ∃ C : ℝ, ∀ k, reciprocalFrequency k * ‖traceLiftJets 𝒜 μ Γ (v k)‖ ≤ C := by
  have hc : IsCompact (euclideanCollar d '' (K ×ˢ Icc (-R) R)) :=
    (hK.prod isCompact_Icc).image (euclideanCollar d).continuous
  obtain ⟨C, c, hC, hc', hb⟩ := L.moment_bound 0
  apply traceLiftJets_scaled_bound_halfspace 𝒜 μ D hc hrect L.smooth L.support hvS hvR
    (fun k => (reciprocalFrequency_pos k).le) (B := (d + 1 : ℕ) * C)
  rintro k _ ⟨⟨z,t⟩, hz, rfl⟩ ht
  let h := reciprocalFrequency k
  let s := t / h
  have hh := reciprocalFrequency_pos k
  have he : h * s = t := by dsimp only [s]; exact mul_div_cancel₀ _ hh.ne'
  have hst : 0 ≤ s := div_nonneg (show 0 ≤ t from ht) hh.le
  have hjet i : ‖L.jet k (z, s) i‖ ≤ C := by
    have hj := hb k z hz.1 s hst i
    simp only [pow_zero, one_mul] at hj
    exact hj.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc'.le) hst)))
  refine ⟨?_, scaled_opNorm_le_of_axis _ hh.le hC ?_⟩
  · have hv := L.value_read k z s
    change L.wave k (euclideanCollar d (z, h * s)) = _ at hv
    rw [he] at hv
    rw [hv, norm_mul, norm_tangentialWave, one_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (reciprocalFrequency_le_one k)).trans
      (hjet none)).trans (le_mul_of_one_le_left hC (by norm_num))
  · intro i
    have hv := L.first_read k z s i
    change (h : ℂ) * partialD i (L.wave k) (euclideanCollar d (z, h * s)) = _ at hv
    rw [he] at hv
    have hv' := congrArg norm hv
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ h from hh.le),
      norm_tangentialWave, one_mul] at hv'
    change h * ‖partialD i (L.wave k) (euclideanCollar d (z, t))‖ ≤ C
    exact hv'.trans_le (hjet (some i))

end LiftNorm
end LocalCalderon.GlobalN1
