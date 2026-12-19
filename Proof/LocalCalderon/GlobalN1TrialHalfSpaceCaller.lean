module

public import Proof.LocalCalderon.GlobalN1TrialHalfSpace
public import Proof.LocalCalderon.GlobalN1Tangential
public import Proof.LocalCalderon.GlobalN1FullChartTransfer
import all Proof.LocalCalderon.GlobalN1FullResidual
import all Proof.LocalCalderon.GlobalN1FullChartTransfer
import all Proof.LocalCalderon.GlobalN1Tangential
import all Proof.LocalCalderon.GlobalN1LayerResidual
import all Proof.LocalCalderon.GlobalN1Principal
import Mathlib

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set Finset MeasureTheory Global.Cap Global.ElectricCap
open CalderonPatch.BoundaryLayer
open scoped ContDiff Manifold Topology

private theorem profileSum_first_bound {d : ℕ} {ξ : Fin d → ℝ} {K : Set (E d)}
    (V : ℕ → E d × ℝ → ℂ) (hV : ∀ j, ContDiff ℝ ∞ (V j))
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) {c J : ℝ} (hc : 0 < c) (hJ : 0 ≤ J)
    (hjet : ∀ j ≤ M, ∀ y ∈ K, ∀ s : ℝ, 0 ≤ s →
      s ^ 0 * ‖V j (y, s)‖ ≤ J * Real.exp (-c * s) ∧
      s ^ 0 * ‖splitNormal (V j) y s‖ ≤ J * Real.exp (-c * s) ∧
      (∀ i, s ^ 0 * ‖splitFirst (V j) y s i‖ ≤ J * Real.exp (-c * s)) ∧
      (∀ i l, s ^ 0 * ‖splitSecond (V j) y s i l‖ ≤ J * Real.exp (-c * s))) :
    let F (h : ℝ) (p : E d × ℝ) := ∑ j ∈ range (M + 1),
      (h ^ j : ℂ) * normalCutoffWave η (scaledPlaneWave ξ h (V j)) p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ t ∈ tsupport η, 0 ≤ t → ∀ h : ℝ, 0 < h → h ≤ 1 →
      h * ‖F h (y,t)‖ ≤ C ∧ h * ‖splitNormal (F h) y t‖ ≤ C ∧
      ∀ i : Fin d, h * ‖splitFirst (F h) y t i‖ ≤ C := by
  dsimp only
  have hηd : Continuous (deriv (η : ℝ → ℝ)) :=
    (show ContDiff ℝ ∞ (deriv (η : ℝ → ℝ)) from η.contDiff.deriv').continuous
  obtain ⟨D, hD⟩ := η.hasCompactSupport.exists_bound_of_continuousOn hηd.continuousOn
  let R := 1 + |D| + ∑ i : Fin d, |ξ i|
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [abs_nonneg D, Finset.sum_nonneg (s := univ) (fun i _ => abs_nonneg (ξ i))]
  refine ⟨(M + 1 : ℕ) * (R * J), by positivity, ?_⟩
  intro y hy t ht ht₀ h hh hh₁
  let s := t / h
  have hs : 0 ≤ s := div_nonneg ht₀ hh.le
  have hst : h * s = t := by dsimp [s]; field_simp
  let W (j : ℕ) := normalCutoffWave η (scaledPlaneWave ξ h (V j))
  have hW (j : ℕ) : ContDiff ℝ ∞ (W j) :=
    contDiff_normalCutoffWave η.contDiff (contDiff_scaledPlaneWave ξ h (hV j))
  have hhb : ‖(h : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, abs_of_nonneg hh.le] using hh₁
  have hpow (j : ℕ) : ‖(h ^ j : ℂ)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hhb
  have hη : ‖(η t : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, abs_of_nonneg η.nonneg] using (η.le_one (x := t))
  have hη' : ‖((deriv (η : ℝ → ℝ) t : ℝ) : ℂ)‖ ≤ |D| := by
    simpa only [Complex.norm_real] using (hD t ht).trans (le_abs_self D)
  have hP (j : ℕ) (hj : j ∈ range (M + 1)) :
      ‖V j (y,s)‖ ≤ J ∧ ‖splitNormal (V j) y s‖ ≤ J ∧
        ∀ i, ‖splitFirst (V j) y s i‖ ≤ J := by
    have hle : J * Real.exp (-c * s) ≤ J := mul_le_of_le_one_right hJ
      (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le hs]))
    obtain ⟨hv, hn, hi, _⟩ := hjet j (by simpa using hj) y hy s hs
    simp only [pow_zero, one_mul] at hv hn hi
    exact ⟨hv.trans hle, hn.trans hle, fun i => (hi i).trans hle⟩
  have hv (j : ℕ) (hj : j ∈ range (M + 1)) : ‖W j (y,t)‖ ≤ R * J := by
    rw [show W j (y,t) = (η t : ℂ) * (tangentialWave ξ h y * V j (y,s)) from rfl,
      norm_mul, norm_mul, norm_tangentialWave, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hη).trans <|
      (hP j hj).1.trans (le_mul_of_one_le_left hJ hR)
  have hn (j : ℕ) (hj : j ∈ range (M + 1)) :
      ‖(h : ℂ) * splitNormal (W j) y t‖ ≤ R * J := by
    have he := stretchedProfileNormal_read η.contDiff ξ (hV j) y s hh.ne'
    rw [hst] at he
    change (h : ℂ) * splitNormal (W j) y t = _ at he
    rw [he, norm_mul, norm_tangentialWave, one_mul]
    change ‖(h : ℂ) * ((deriv (η : ℝ → ℝ) (h * s) : ℝ) : ℂ) * V j (y,s) +
      (η (h * s) : ℂ) * splitNormal (V j) y s‖ ≤ _
    rw [hst]
    have hp := hP j hj
    calc
      _ ≤ ‖(h : ℂ)‖ * ‖((deriv (η : ℝ → ℝ) t : ℝ) : ℂ)‖ * ‖V j (y,s)‖ +
          ‖(η t : ℂ)‖ * ‖splitNormal (V j) y s‖ := by
        simpa only [norm_mul] using (norm_add_le
          ((h : ℂ) * ((deriv (η : ℝ → ℝ) t : ℝ) : ℂ) * V j (y,s))
          ((η t : ℂ) * splitNormal (V j) y s))
      _ ≤ |D| * J + J := add_le_add
        (mul_le_mul (by simpa using mul_le_mul hhb hη' (norm_nonneg _) zero_le_one) hp.1
          (norm_nonneg _) (abs_nonneg _))
        ((mul_le_of_le_one_left (norm_nonneg _) hη).trans hp.2.1)
      _ ≤ _ := by
        have hle : |D| + 1 ≤ R := by
          dsimp [R]
          linarith [Finset.sum_nonneg (s := univ) (fun i _ => abs_nonneg (ξ i))]
        nlinarith [mul_le_mul_of_nonneg_right hle hJ]
  have hi (j : ℕ) (hj : j ∈ range (M + 1)) (i : Fin d) :
      ‖(h : ℂ) * splitFirst (W j) y t i‖ ≤ R * J := by
    have he := stretchedProfileTangent_read η ξ (hV j) y s i hh.ne'
    rw [hst] at he
    change (h : ℂ) * splitFirst (W j) y t i = _ at he
    rw [he, norm_mul, norm_tangentialWave, one_mul]
    change ‖(η (h * s) : ℂ) * (Complex.I * (ξ i : ℂ) * V j (y,s) +
      (h : ℂ) * splitFirst (V j) y s i)‖ ≤ _
    rw [hst]
    have hp := hP j hj
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hη).trans
    calc
      _ ≤ |ξ i| * ‖V j (y,s)‖ + ‖(h : ℂ)‖ * ‖splitFirst (V j) y s i‖ := by
        simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          using norm_add_le (Complex.I * (ξ i : ℂ) * V j (y,s))
            ((h : ℂ) * splitFirst (V j) y s i)
      _ ≤ |ξ i| * J + J := add_le_add (mul_le_mul_of_nonneg_left hp.1 (abs_nonneg _))
        ((mul_le_of_le_one_left (norm_nonneg _) hhb).trans (hp.2.2 i))
      _ ≤ _ := by
        have hle : |ξ i| + 1 ≤ R := by
          dsimp [R]
          linarith [abs_nonneg D, Finset.single_le_sum
            (f := fun i => |ξ i|) (fun i _ => abs_nonneg (ξ i)) (mem_univ i)]
        nlinarith [mul_le_mul_of_nonneg_right hle hJ]
  have hsum (f : ℕ → ℂ) (hf : ∀ j ∈ range (M + 1), ‖f j‖ ≤ R * J) :
      ‖∑ j ∈ range (M + 1), (h ^ j : ℂ) * f j‖ ≤ (M + 1 : ℕ) * (R * J) := by
    calc
      _ ≤ ∑ j ∈ range (M + 1), ‖(h ^ j : ℂ) * f j‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ range (M + 1), R * J := sum_le_sum fun j hj => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hpow j)).trans (hf j hj)
      _ = _ := by simp
  refine ⟨(mul_le_of_le_one_left (norm_nonneg _) hh₁).trans (hsum _ hv), ?_, ?_⟩
  · have hd : splitNormal (fun p => ∑ j ∈ range (M + 1), (h ^ j : ℂ) * W j p) y t =
        ∑ j ∈ range (M + 1), (h ^ j : ℂ) * splitNormal (W j) y t := by
      apply HasDerivAt.deriv
      apply HasDerivAt.fun_sum
      intro j hj
      exact (((hW j).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) t).hasDerivAt.const_mul _
    change h * ‖splitNormal (fun p => ∑ j ∈ range (M + 1), (h ^ j : ℂ) * W j p) y t‖ ≤ _
    rw [hd]
    have he : ‖(h : ℂ)‖ = h := by simp [Complex.norm_real, abs_of_nonneg hh.le]
    rw [← he, ← norm_mul, mul_sum, he]
    simpa only [mul_left_comm] using hsum _ hn
  · intro i
    have hd : splitFirst (fun p => ∑ j ∈ range (M + 1), (h ^ j : ℂ) * W j p) y t i =
        ∑ j ∈ range (M + 1), (h ^ j : ℂ) * splitFirst (W j) y t i := by
      unfold splitFirst
      have hf (j : ℕ) (_ : j ∈ range (M + 1)) :
          HasFDerivAt (fun z => (h ^ j : ℂ) * W j (z,t))
            ((h ^ j : ℂ) • fderiv ℝ (fun z => W j (z,t)) y) y :=
        (((hW j).comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable
          (by simp) y).hasFDerivAt.const_smul (h ^ j : ℂ)
      simpa only [_root_.sum_apply, smul_apply, smul_eq_mul, Pi.smul_apply, Function.comp_apply, id_eq] using
        congrArg (fun L => L (EuclideanSpace.basisFun (Fin d) ℝ i)) (HasFDerivAt.fun_sum hf).fderiv
    change h * ‖splitFirst (fun p => ∑ j ∈ range (M + 1), (h ^ j : ℂ) * W j p) y t i‖ ≤ _
    have he : ‖(h : ℂ)‖ = h := by simp [Complex.norm_real, abs_of_nonneg hh.le]
    rw [hd, ← he, ← norm_mul, mul_sum, he]
    simpa only [mul_left_comm] using hsum _ (fun j hj => hi j hj i)


private theorem finiteWave_first_bound {d : ℕ} {ξ : Fin d → ℝ} {U K : Set (E d)}
    (B : BoundaryLayerCoefficients ξ U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a U) (ha₀ : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ∀ t ∈ tsupport η, 0 ≤ t → ∀ h : ℝ, 0 < h → h ≤ 1 →
      h * ‖B.finiteWave a η M h (y,t)‖ ≤ C ∧
      h * ‖splitNormal (B.finiteWave a η M h) y t‖ ≤ C ∧
      ∀ i : Fin d, h * ‖splitFirst (B.finiteWave a η M h) y t i‖ ≤ C := by
  obtain ⟨c, J, hc, hJ, hjet⟩ :=
    B.exists_uniform_actual_layerJet_moment_exp_bound hU hK hKU a ha ha₀ M 0
  simpa only [B.finiteWave_eq_sum_scaledCutoff] using
    profileSum_first_bound (B.profile a) (B.profile_contDiff hU hK.isClosed hKU a ha ha₀)
      η M hc hJ hjet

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

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The actual signed principal waves satisfy the uniform trace-lift bound. -/
theorem principalLiftBound : PrincipalLiftBound d M := by
  intro D g A q y₀ S 𝒜 μ _ Γ ξ hξ K hK hKU a ha ha₀ η hrect u huS huR
  let K' := euclideanCollar d '' (K ×ˢ tsupport η)
  have hK' : IsCompact K' := (hK.prod η.hasCompactSupport).image (euclideanCollar d).continuous
  have hKD : K' ⊆ splitL (d + 1) ⁻¹' D.ambient := by
    rintro _ ⟨p, hp, rfl⟩
    exact S.ambient_sub (hrect hp)
  have htrial (k : ℕ) := S.principalTrial_support hξ hK hKU a ha ha₀ η k
  obtain ⟨C, hC, hF⟩ := finiteWave_first_bound (S.principalLayerCoeffs hξ)
    S.isOpen_signedFaceDomain hK hKU a ha ha₀ η 2
  apply traceLiftJets_scaled_bound_halfspace 𝒜 μ D hK' hKD (fun k => (htrial k).1)
    (fun k => (htrial k).2.2) huS huR (fun k => (reciprocalFrequency_pos k).le)
    (B := ((d + 1 : ℕ) : ℝ) * C)
  rintro k _ ⟨p, hp, rfl⟩ hy
  have ht : 0 ≤ p.2 := hy
  have h := hF p.1 hp.1 p.2 hp.2 ht (reciprocalFrequency k)
    (reciprocalFrequency_pos k) (reciprocalFrequency_le_one k)
  have he : S.principalTrial hξ a η k ∘ euclideanCollar d =
      (S.principalLayerCoeffs hξ).finiteWave a η 2 (reciprocalFrequency k) := by
    ext z
    simp only [SignedMagneticReads.principalTrial, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have hd := (htrial k).1.differentiable (by simp) (euclideanCollar d p)
  refine ⟨?_, scaled_opNorm_le_of_axis _ (reciprocalFrequency_pos k).le hC ?_⟩
  · have hv := congrFun he p
    change S.principalTrial hξ a η k (euclideanCollar d p) = _ at hv
    rw [hv]
    exact h.1.trans (le_mul_of_one_le_left hC (by norm_num))
  · intro i
    change reciprocalFrequency k * ‖partialD i (S.principalTrial hξ a η k) (euclideanCollar d p)‖ ≤ C
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [modelPartial_euclideanCollar_normal hd, he]
      exact h.2.1
    · rw [modelPartial_euclideanCollar_tangent hd, he]
      exact h.2.2 j


/-- The same supported half-space estimate holds for each fixed order of the full trial. -/
theorem SignedMagneticReads.fullTrialLiftBound
    {D : ProductBoundaryChart (d + 1) M} {g : Metric (d + 1) M}
    {A : Form (d + 1) M} {q : M → ℂ} {y₀ : E (d + 1)}
    (S : SignedMagneticReads D g A q y₀) (𝒜 : FinAtlas (d + 1) M)
    (μ : Measure M) [IsFiniteMeasure μ] {Γ : Set M}
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) {K : Set (E d)}
    (hK : IsCompact K) (hKU : K ⊆ S.signedFaceDomain)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ tsupport η ⊆ S.signedLayerDomain)
    (order : ℕ) (u : ℕ → traceLifts (m := d) Γ)
    (huS : ∀ k, tsupport (u k : M → ℂ) ⊆ D.coord.source)
    (huR : ∀ k, EqOn (S.fullTrial hξ hK a η order (reciprocalFrequency k))
      ((u k : M → ℂ) ∘ modelChartInverse D) (modelChartTarget D)) :
    ∃ C : ℝ, ∀ k, reciprocalFrequency k * ‖traceLiftJets 𝒜 μ Γ (u k)‖ ≤ C := by
  let B := S.principalLayerCoeffs hξ
  let Q := normalTaylorCoeff S.splitPotential
  have hQ : ∀ j, ContDiffOn ℝ ∞ (Q j) S.signedFaceDomain := normalTaylorCoeff_smooth S.isOpen_signedLayerDomain S.splitPotential_smooth.contDiffOn
    (fun _ h => h)
  let V := B.fullProfile S.isOpen_signedFaceDomain hK.isClosed Q hQ a
  have hV := B.fullProfile_contDiff S.isOpen_signedFaceDomain hK.isClosed Q hQ a hKU ha ha₀
  obtain ⟨c, J, hc, hJ, hjet⟩ :=
    B.exists_uniform_actual_fullLayerJet_moment_exp_bound S.isOpen_signedFaceDomain
      hK hKU Q hQ a ha ha₀ order 0
  obtain ⟨C, hC, hF⟩ := profileSum_first_bound (ξ := ξ) V hV η order hc hJ hjet
  let K' := euclideanCollar d '' (K ×ˢ tsupport η)
  have hK' : IsCompact K' := (hK.prod η.hasCompactSupport).image (euclideanCollar d).continuous
  have hKD : K' ⊆ splitL (d + 1) ⁻¹' D.ambient := by
    rintro _ ⟨p, hp, rfl⟩
    exact S.ambient_sub (hrect hp)
  have htrial (k : ℕ) := S.fullTrial_support hξ hK hKU a ha ha₀ η hrect order (reciprocalFrequency k)
  apply traceLiftJets_scaled_bound_halfspace 𝒜 μ D hK' hKD (fun k => (htrial k).1)
    (fun k => (htrial k).2.2.1) huS huR (fun k => (reciprocalFrequency_pos k).le)
    (B := ((d + 1 : ℕ) : ℝ) * C)
  rintro k _ ⟨p, hp, rfl⟩ hy
  have ht : 0 ≤ p.2 := hy
  have h := hF p.1 hp.1 p.2 hp.2 ht (reciprocalFrequency k)
    (reciprocalFrequency_pos k) (reciprocalFrequency_le_one k)
  have he : S.fullTrial hξ hK a η order (reciprocalFrequency k) ∘ euclideanCollar d =
      B.fullWave S.isOpen_signedFaceDomain hK.isClosed Q hQ a η order (reciprocalFrequency k) := by
    ext z
    simp only [SignedMagneticReads.fullTrial, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hd := (htrial k).1.differentiable (by simp) (euclideanCollar d p)
  refine ⟨?_, scaled_opNorm_le_of_axis _ (reciprocalFrequency_pos k).le hC ?_⟩
  · have hv := congrFun he p
    change S.fullTrial hξ hK a η order (reciprocalFrequency k) (euclideanCollar d p) = _ at hv
    rw [hv]
    exact h.1.trans (le_mul_of_one_le_left hC (by norm_num))
  · intro i
    change reciprocalFrequency k *
      ‖partialD i (S.fullTrial hξ hK a η order (reciprocalFrequency k)) (euclideanCollar d p)‖ ≤ C
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [modelPartial_euclideanCollar_normal hd, he]
      exact h.2.1
    · rw [modelPartial_euclideanCollar_tangent hd, he]
      exact h.2.2 j

end LocalCalderon.GlobalN1
