module

public import Proof.LocalCalderon.GlobalN1MomentCaller
public import Proof.LocalCalderon.GlobalN1BulkMoment
public import Proof.LocalCalderon.GlobalN1FullChartTransferCaller
public import Proof.LocalCalderon.GlobalN1NormalReadWeights
public import Proof.LocalCalderon.GlobalN1ComplexLocalization
public import Proof.LocalCalderon.GlobalN1MomentContraction

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter Matrix Finset FinAtlas
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.ElectricCap
open CalderonPatch.BoundaryLayer
open scoped ContDiff Manifold Topology ENNReal Matrix.Norms.Operator

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

local notation "I" => Option (Fin (m + 1)) × Option (Fin (m + 1))

namespace SignedMagneticReads

variable {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M}
    {A : Form (m + 1) M} {q : M → ℂ} {y₀ : E (m + 1)} (S : SignedMagneticReads D g A q y₀)

private def coefficient (ij : I) (p : E m × ℝ) : ℂ :=
  let y := euclideanCollar m p
  collarCoefficient (S.weightedInverse y)
    (weightedMagnetic (S.weightedInverse y) (S.magnetic y))
    (weightedElectric (S.weightedInverse y) (S.magnetic y) ((S.density y : ℂ) * S.potential y)) ij

private theorem coefficient_smooth (ij : I) : ContDiff ℝ ∞ (S.coefficient ij) := by
  have hK (i j) : ContDiff ℝ ∞ (fun p : E m × ℝ => S.weightedInverse (euclideanCollar m p) i j) := by
    apply (S.weightedInverse_smooth i j).comp (euclideanCollar m).contDiff
  have hA (i) := (S.magnetic_smooth i).comp (euclideanCollar m).contDiff
  have hQ := ((Complex.ofRealCLM.contDiff.comp S.density_smooth).mul S.potential_smooth).comp
    (euclideanCollar m).contDiff
  have hM j : ContDiff ℝ ∞ (fun p => weightedMagnetic (S.weightedInverse (euclideanCollar m p))
      (S.magnetic (euclideanCollar m p)) j) := ContDiff.sum (fun i _ => (hK i j).mul (hA i))
  have hE : ContDiff ℝ ∞ (fun p => weightedElectric (S.weightedInverse (euclideanCollar m p))
      (S.magnetic (euclideanCollar m p)) ((S.density (euclideanCollar m p) : ℂ) *
        S.potential (euclideanCollar m p))) :=
    hQ.add (ContDiff.sum fun j _ => ContDiff.sum fun i _ => ((hK i j).mul (hA i)).mul (hA j))
  obtain ⟨i,j⟩ := ij
  cases i <;> cases j
  · exact hE
  · exact contDiff_const.mul (hM _)
  · exact contDiff_const.mul (hM _)
  · exact hK _ _

private theorem bulk_eq_sum (U V : E (m + 1) → ℂ) (y : E (m + 1)) :
    S.bulk U V y = ∑ ij : I, layerMonomial (S.coefficient ij) U V ij.1 ij.2 y := by
  rw [SignedMagneticReads.bulk, collarFormDensity_eq_sum _ (S.weightedInverse_symm y)]
  apply sum_congr rfl
  intro ij _
  simp only [layerMonomial, coefficient, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨i,j⟩ := ij; cases i <;> cases j <;> rfl

private theorem bulk_transpose (U V : E (m + 1) → ℂ) (y : E (m + 1)) :
    S.transposeRead.bulk V U y = S.bulk U V y := by
  unfold SignedMagneticReads.bulk
  change collarFormDensity (S.weightedInverse y) (-S.magnetic y)
    ((S.density y : ℂ) * S.potential y) (V y) (U y)
      (fun i => partialD i V y) (fun i => partialD i U y) = _
  exact collarFormDensity_neg_swap _ (S.weightedInverse_symm y) _ _ _ _ _ _

private def stretchedTrial {ξ : Fin m → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E m)} (hK : IsCompact K) (hKV : K ⊆ S.signedFaceDomain)
    (a : E m → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ z ∉ K, a z = 0)
    (η : ContDiffBump (0 : ℝ)) (r : ℕ) :
    StretchedLayer ξ a (S.principalLayerCoeffs hξ).kappa K η.rOut :=
  StretchedLayer.ofFullWave (S.principalLayerCoeffs hξ) S.isOpen_signedFaceDomain hK hKV
    (normalTaylorCoeff S.splitPotential)
    (normalTaylorCoeff_smooth S.isOpen_signedLayerDomain S.splitPotential_smooth.contDiffOn
      (fun _ h => h)) a ha ha₀ η r

private theorem stretchedTrial_wave {ξ : Fin m → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E m)} (hK : IsCompact K) (hKV : K ⊆ S.signedFaceDomain)
    (a : E m → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ z ∉ K, a z = 0)
    (η : ContDiffBump (0 : ℝ)) (r k : ℕ) :
    (S.stretchedTrial hξ hK hKV a ha ha₀ η r).wave k =
      S.fullTrial hξ hK a η r (reciprocalFrequency k) := by
  unfold stretchedTrial fullTrial
  rw [StretchedLayer.ofFullWave_wave]

end SignedMagneticReads


namespace SignedNormalCollar

variable {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M}
    {A : Form (m + 1) M} {q : M → ℂ} {y₀ : E (m + 1)} (S : SignedNormalCollar D g A q y₀)

private theorem coefficient_eq (z : E m) (t : ℝ) (ij : I) :
    S.reads.coefficient ij (z,t) = collarCoefficient
      (weightedNormalBlock (WeightedJet.normalDensity (S.collar.h z.ofLp t) : ℂ)
        ((WeightedJet.tangentialDensity (S.collar.h z.ofLp t)).map (Complex.ofReal : ℝ → ℂ)))
      (normalMagneticBlock (fun j => S.collar.weightedMagneticSlice z.ofLp j t))
      (S.collar.weightedElectricSlice z.ofLp t) ij := by
  unfold SignedMagneticReads.coefficient
  dsimp only
  rw [S.reads_weightedElectric, S.reads_weightedMagnetic, S.reads_weightedInverse]

private theorem normalDensity_cast_jet (x : Fin m → ℝ) (k : ℕ) :
    iteratedDeriv k (fun t => (WeightedJet.normalDensity (S.collar.h x t) : ℂ)) 0 =
      ((iteratedDeriv k (WeightedJet.normalDensity ∘ S.collar.h x) 0 : ℝ) : ℂ) :=
  iteratedDeriv_clm_apply Complex.ofRealCLM ((S.collar.contDiffAt_weightedNormal x).of_le (by simp))

private theorem coefficient_jet (z : E m) (k : ℕ) (ij : I) :
    iteratedDeriv k (fun t => S.reads.coefficient ij (z,t)) 0 =
      collarCoefficient
        (weightedNormalBlock ((iteratedDeriv k (WeightedJet.normalDensity ∘ S.collar.h z.ofLp) 0 : ℝ) : ℂ)
          ((iteratedDeriv k (WeightedJet.tangentialDensity ∘ S.collar.h z.ofLp) 0).map
            (Complex.ofReal : ℝ → ℂ)))
        (normalMagneticBlock (fun j => iteratedDeriv k (S.collar.weightedMagneticSlice z.ofLp j) 0))
        (iteratedDeriv k (S.collar.weightedElectricSlice z.ofLp) 0) ij := by
  have he := funext (fun t => S.coefficient_eq z t ij)
  rw [he]
  have hM (j : Fin m) : ContDiffAt ℝ k (S.collar.weightedMagneticSlice z.ofLp j) 0 := by
    have he : S.collar.weightedMagneticSlice z.ofLp j =
        fun t => S.reads.coefficient (none, some j.succ) (z,t) / Complex.I := by
      funext t
      rw [S.coefficient_eq, collarCoefficient]
      simp [normalMagneticBlock, Fin.cases_succ]
    rw [he]
    exact ((((S.reads.coefficient_smooth (none, some j.succ)).comp
      (contDiff_const.prodMk contDiff_id)).div_const _).contDiffAt).of_le (by simp)
  obtain ⟨i,j⟩ := ij
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j =>
      refine Fin.cases ?_ (fun l => ?_) j
      · simp [collarCoefficient, normalMagneticBlock, iteratedDeriv_const]
      · simpa [collarCoefficient, normalMagneticBlock] using iteratedDeriv_const_mul Complex.I (hM l)
  | some i =>
    cases j with
    | none =>
      refine Fin.cases ?_ (fun l => ?_) i
      · simp [collarCoefficient, normalMagneticBlock, iteratedDeriv_const]
      · simpa [collarCoefficient, normalMagneticBlock] using iteratedDeriv_const_mul (-Complex.I) (hM l)
    | some j =>
      refine Fin.cases ?_ (fun l => ?_) i
      · refine Fin.cases ?_ (fun _ => ?_) j
        · simpa [collarCoefficient] using S.normalDensity_cast_jet z.ofLp k
        · simp [collarCoefficient, iteratedDeriv_const]
      · refine Fin.cases ?_ (fun n => ?_) j
        · simp [collarCoefficient, iteratedDeriv_const]
        · simpa [collarCoefficient, Matrix.map_apply] using
            S.collar.tangentialDensity_entry_jet z.ofLp l n k

private theorem kappa_eq {ξ : Fin m → ℝ} (hξ : ξ ≠ 0) (z : E m) :
    (S.reads.principalLayerCoeffs hξ).kappa z =
      Real.sqrt (ξ ⬝ᵥ ((S.collar.h z.ofLp 0)⁻¹ *ᵥ ξ)) := by
  change boundaryDecayRate S.reads.splitInverse ξ z = _
  unfold boundaryDecayRate
  have hh := S.reads_inverse ((z.ofLp, (0 : ℝ)) : (Fin m → ℝ) × ℝ)
  change S.reads.inverse (euclideanCollar m (z, 0)) = _ at hh
  have hT : S.reads.splitInverse (z, 0) = (S.collar.h z.ofLp 0)⁻¹ := by
    change (S.reads.inverse (euclideanCollar m (z, 0))).submatrix Fin.succ Fin.succ = _
    rw [hh]
    ext i j
    rfl
  rw [hT]

end SignedNormalCollar


section TwoCollars

variable {D₁ : ProductBoundaryChart (m + 1) M} {D₂ : ProductBoundaryChart (m + 1) N}
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {A : Form (m + 1) M} {A' : Form (m + 1) N}
    {q : M → ℂ} {q' : N → ℂ} {y₀ : E (m + 1)}
    (S : SignedNormalCollar D₁ g A q y₀) (T : SignedNormalCollar D₂ g' A' q' y₀)

private def coefficientDiff (ij : I) : E m × ℝ → ℂ :=
  S.reads.coefficient ij - T.reads.coefficient ij

private theorem coefficientDiff_smooth (ij : I) : ContDiff ℝ ∞ (coefficientDiff S T ij) :=
  (S.reads.coefficient_smooth ij).sub (T.reads.coefficient_smooth ij)

private theorem coefficientDiff_jet (ij : I) (z : E m) (n : ℕ) :
    iteratedDeriv n (fun t => coefficientDiff S T ij (z,t)) 0 =
      iteratedDeriv n (fun t => S.reads.coefficient ij (z,t)) 0 -
      iteratedDeriv n (fun t => T.reads.coefficient ij (z,t)) 0 := by
  apply iteratedDeriv_sub
  · exact (((S.reads.coefficient_smooth ij).comp (contDiff_const.prodMk contDiff_id)
      ).contDiffAt).of_le (by simp)
  · exact (((T.reads.coefficient_smooth ij).comp (contDiff_const.prodMk contDiff_id)
      ).contDiffAt).of_le (by simp)

private theorem coefficientDiff_jet_low {k n : ℕ} {z : E m}
    (h : S.collar.JetsBelow T.collar k z.ofLp) (ij : I)
    (hn : n < layerDegree k ij.1 ij.2) :
    iteratedDeriv n (fun t => coefficientDiff S T ij (z,t)) 0 = 0 := by
  rw [coefficientDiff_jet, sub_eq_zero, S.coefficient_jet, T.coefficient_jet]
  obtain ⟨i,j⟩ := ij
  cases i with
  | none =>
    cases j with
    | none =>
      exact h.weightedElectric_jet hn
    | some j =>
      have hn' : n < k - 1 := by
        unfold layerDegree layerDerivativeOrder at hn
        dsimp only [Option.elim] at hn
        omega
      refine Fin.cases ?_ (fun l => ?_) j
      · simp [collarCoefficient, normalMagneticBlock]
      · simp [collarCoefficient, normalMagneticBlock, h.weightedMagnetic_jet hn' l]
  | some i =>
    cases j with
    | none =>
      have hn' : n < k - 1 := by
        unfold layerDegree layerDerivativeOrder at hn
        dsimp only [Option.elim] at hn
        omega
      refine Fin.cases ?_ (fun l => ?_) i
      · simp [collarCoefficient, normalMagneticBlock]
      · simp [collarCoefficient, normalMagneticBlock, h.weightedMagnetic_jet hn' l]
    | some j =>
      have hn' : n < k := by
        unfold layerDegree layerDerivativeOrder at hn
        dsimp only [Option.elim] at hn
        omega
      refine Fin.cases ?_ (fun l => ?_) i
      · refine Fin.cases ?_ (fun _ => ?_) j
        · simp [collarCoefficient, h.normalDensity_jet hn']
        · simp [collarCoefficient]
      · refine Fin.cases ?_ (fun _ => ?_) j
        · simp [collarCoefficient]
        · simp [collarCoefficient, h.tangentialDensity_jet hn']

private theorem bulk_diff_eq_sum (U V : E (m + 1) → ℂ) (y : E (m + 1)) :
    S.reads.bulk U V y - T.reads.transposeRead.bulk V U y =
      ∑ ij : I, layerMonomial (coefficientDiff S T ij) U V ij.1 ij.2 y := by
  rw [T.reads.bulk_transpose, S.reads.bulk_eq_sum, T.reads.bulk_eq_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro ij _
  simp only [layerMonomial, coefficientDiff, Pi.sub_apply]
  ring

end TwoCollars

section WaveComparison

private theorem exists_common_normal_cutoff {K : Set (E m)} (hK : IsCompact K)
    {O : Set (E m × ℝ)} (hO : IsOpen O) (hKO : K ×ˢ {(0 : ℝ)} ⊆ O) :
    ∃ η : ContDiffBump (0 : ℝ), K ×ˢ tsupport η ⊆ O := by
  obtain ⟨U, V, hU, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hKO
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV 0 (h0V (mem_singleton _))
  let η : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨η, fun p hp => hUV ⟨hKU hp.1, hrV ?_⟩⟩
  have ht := η.tsupport_eq ▸ hp.2
  exact Metric.closedBall_subset_ball (by change r / 2 < r; linarith) ht

private theorem memLp_top_of_smooth {μ : Measure M} [IsFiniteMeasure μ] {q : M → ℂ}
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q) : MemLp q ⊤ μ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuous.continuousOn
  exact MemLp.of_bound hq.continuous.aestronglyMeasurable B
    (Eventually.of_forall fun x => hB x (mem_univ x))

private theorem bump_Icc_subset_tsupport (η : ContDiffBump (0 : ℝ)) :
    Icc (-η.rOut) η.rOut ⊆ tsupport (η : ℝ → ℝ) := by
  rw [η.tsupport_eq]
  intro t ht
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
  exact ht

private theorem tendsto_smul_residual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (r : ℕ) (F : ℕ → X)
    (hF : Tendsto (fun k => (reciprocalFrequency k ^ r)⁻¹ * ‖F k‖) atTop (𝓝 0)) :
    Tendsto (fun k => ((reciprocalFrequency k : ℂ)^r)⁻¹ • F k) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (reciprocalFrequency_pos _).le] using hF

private theorem SignedMagneticReads.bulk_integrableOn
    {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M}
    {A : Form (m + 1) M} {q : M → ℂ} {y₀ : E (m + 1)} (S : SignedMagneticReads D g A q y₀)
    {U V : E (m + 1) → ℂ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hUc : HasCompactSupport U) : IntegrableOn (S.bulk U V) G9.up := by
  have hfun : S.bulk U V = fun y => ∑ ij : I, layerMonomial (S.coefficient ij) U V ij.1 ij.2 y :=
    funext (S.bulk_eq_sum U V)
  rw [hfun]
  apply integrable_finsetSum
  intro ij _
  exact ((layerMonomial_continuous (S.coefficient_smooth ij).continuous hU hV ij.1 ij.2
    ).integrable_of_hasCompactSupport (hUc.mono' (fun y hy =>
      layerMonomial_tsupport_subset _ _ _ _ _ (subset_tsupport _ hy)))).integrableOn

set_option maxHeartbeats 900000 in
private theorem AlignedNormalCharts.fullTrial_monomial_sum_tendsto_zero
    (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {x : M} (D : AlignedNormalCharts g g' Γ ι x)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (hA : SmoothForm A) (hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ}
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q)
    (hq' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q')
    (S : SignedNormalCollar D.L g A q D.y) (T : SignedNormalCollar D.R g' A' q' D.y)
    {ξ : Fin m → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E m)} (hK : IsCompact K)
    (hKS : K ⊆ S.reads.signedFaceDomain) (hKT : K ⊆ T.reads.signedFaceDomain)
    (a : E m → ℂ) (ha : ContDiff ℝ ∞ a) (ha₀ : ∀ z ∉ K, a z = 0)
    (η : ContDiffBump (0 : ℝ))
    (hηS : K ×ˢ tsupport η ⊆ S.reads.signedLayerDomain)
    (hηT : K ×ˢ tsupport η ⊆ T.reads.signedLayerDomain) (r : ℕ) :
    let L := S.reads.stretchedTrial hξ hK hKS a ha.contDiffOn ha₀ η (r + 2)
    let R := T.reads.transposeRead.stretchedTrial (neg_ne_zero.mpr hξ) hK hKT a
      ha.contDiffOn ha₀ η (r + 2)
    Tendsto (fun k => ((reciprocalFrequency k : ℂ) / (reciprocalFrequency k : ℂ)^r) *
      ∫ y in G9.up, ∑ ij : I, layerMonomial (coefficientDiff S T ij)
        (L.wave k) (R.wave k) ij.1 ij.2 y) atTop (𝓝 0) := by
  dsimp only
  let L := S.reads.stretchedTrial hξ hK hKS a ha.contDiffOn ha₀ η (r + 2)
  have hnξ : -ξ ≠ 0 := neg_ne_zero.mpr hξ
  let R := T.reads.transposeRead.stretchedTrial hnξ hK hKT a
    ha.contDiffOn ha₀ η (r + 2)
  letI := hμ.isFiniteMeasure
  letI := hν.isFiniteMeasure
  have hηS' : euclideanCollar m '' (K ×ˢ Icc (-η.rOut) η.rOut) ⊆ Metric.ball D.y S.reads.r := by
    rintro _ ⟨p, hp, rfl⟩
    exact hηS ⟨hp.1, bump_Icc_subset_tsupport η hp.2⟩
  have hηT' : euclideanCollar m '' (K ×ˢ Icc (-η.rOut) η.rOut) ⊆ Metric.ball D.y T.reads.r := by
    rintro _ ⟨p, hp, rfl⟩
    exact hηT ⟨hp.1, bump_Icc_subset_tsupport η hp.2⟩
  have hKL := hηS'.trans S.reads.ambient_sub
  have hKR := hηT'.trans T.reads.ambient_sub
  have hc (W : ℕ → E (m + 1) → ℂ)
      (hW : ∀ k, tsupport (W k) ⊆ euclideanCollar m '' (K ×ˢ Icc (-η.rOut) η.rOut)) (k : ℕ) :
      HasCompactSupport (W k) :=
    ((hK.prod isCompact_Icc).image (euclideanCollar m).continuous).of_isClosed_subset
      (isClosed_tsupport _) (hW k)
  choose up hupS hupT hupRS hupRT using fun k => D.exists_paired_modelLifts hΓ hΔ hι
    (L.smooth k) (L.smooth k) (hc L.wave L.support k) (hc L.wave L.support k)
    ((L.support k).trans hKL) ((L.support k).trans hKR) (fun _ _ => rfl)
  choose um humS humT humRS humRT using fun k => D.exists_paired_modelLifts hΓ hΔ hι
    (R.smooth k) (R.smooth k) (hc R.wave R.support k) (hc R.wave R.support k)
    ((R.support k).trans hKL) ((R.support k).trans hKR) (fun _ _ => rfl)
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  obtain ⟨ℬ⟩ := exists_finAtlas (n := m + 1) (M := N)
  have hqB := memLp_top_of_smooth (μ := μ) hq
  have hqB' := memLp_top_of_smooth (μ := ν) hq'
  have hAneg : SmoothForm (-A') := fun p i => (hA' p i).neg
  obtain ⟨Λ, hC⟩ := 𝒜.exists_coeffs g hA hqB
  obtain ⟨Λ', hC'⟩ := ℬ.exists_coeffs g' hAneg hqB'
  obtain ⟨CpL, hpL⟩ := L.traceLiftJets_scaled_bound hK D.L 𝒜 μ hKL (fun k => (up k).1.1) hupS hupRS
  obtain ⟨CpR, hpR⟩ := L.traceLiftJets_scaled_bound hK D.R ℬ ν hKR (fun k => (up k).1.2) hupT hupRT
  obtain ⟨CmL, hmL⟩ := R.traceLiftJets_scaled_bound hK D.L 𝒜 μ hKL (fun k => (um k).1.1) humS humRS
  obtain ⟨CmR, hmR⟩ := R.traceLiftJets_scaled_bound hK D.R ℬ ν hKR (fun k => (um k).1.2) humT humRT
  have hN₁ (y) (hy : y ∈ modelChartTarget D.L) := (D.normal_left y hy).1
  have hO₁ (y) (hy : y ∈ modelChartTarget D.L) := (D.normal_left y hy).2
  have hN₂ (y) (hy : y ∈ modelChartTarget D.R) := (D.normal_right y hy).1
  have hO₂ (y) (hy : y ∈ modelChartTarget D.R) := (D.normal_right y hy).2
  have hleft := S.reads.fullWave_greenPair_residual_limit 𝒜 hμ hC hξ hK hKS a
    ha.contDiffOn ha₀ η hηS hN₁ hO₁ r (r + 2) le_rfl (fun k => (up k).1.1) hupS
    (fun k => by simpa only [L, SignedMagneticReads.stretchedTrial_wave] using hupRS k)
  have hright := T.reads.transposeRead.fullWave_greenPair_residual_limit ℬ hν hC' hnξ hK hKT a
    ha.contDiffOn ha₀ η hηT hN₂ hO₂ r (r + 2) le_rfl (fun k => (um k).1.2) humT
    (fun k => by
      rw [← T.reads.transposeRead.stretchedTrial_wave hnξ hK hKT a ha.contDiffOn ha₀ η (r + 2) k]
      exact humRT k)
  let XL := 𝒜.H μ →L[ℂ] ℂ
  let XR := ℬ.H ν →L[ℂ] ℂ
  let : NormedAddCommGroup XL := inferInstanceAs (NormedAddCommGroup (↥(𝒜.H μ) →L[ℂ] ℂ))
  let : NormedAddCommGroup XR := inferInstanceAs (NormedAddCommGroup (↥(ℬ.H ν) →L[ℂ] ℂ))
  let : NormedSpace ℂ XL := inferInstanceAs (NormedSpace ℂ (↥(𝒜.H μ) →L[ℂ] ℂ))
  let : NormedSpace ℂ XR := inferInstanceAs (NormedSpace ℂ (↥(ℬ.H ν) →L[ℂ] ℂ))
  let l (k : ℕ) : XL := (hC.Bt (traceLiftJets 𝒜 μ Γ (up k).1.1)).comp (𝒜.H μ).subtypeL
  let s (k : ℕ) : XR := (hC'.Bt (traceLiftJets ℬ ν Δ (um k).1.2)).comp (ℬ.H ν).subtypeL
  have hl := tendsto_smul_residual r l hleft
  have hs := tendsto_smul_residual r s hright
  let C := max (max CpL CpR) (max CmL CmR)
  have h0 := tendsto_higher_scaled_greenPair_difference hn hμ hν hΓ hΔ hι hA hA'
      hq hq' hqB hqB' hD 𝒜 ℬ hC hC' up um r C
      (fun k => (hpL k).trans (le_max_left .. |>.trans (le_max_left ..)))
      (fun k => (hpR k).trans (le_max_right .. |>.trans (le_max_left ..)))
      (fun k => (hmL k).trans (le_max_left .. |>.trans (le_max_right ..)))
      (fun k => (hmR k).trans (le_max_right .. |>.trans (le_max_right ..))) hl hs
  refine h0.congr (fun k => ?_)
  have hL := S.reads.greenPair_eq_bulk hμ (up k).1.1.2.1 (um k).1.1.2.1 (hupS k)
    ((L.support k).trans hηS') (hupRS k) (humRS k)
  have hR := T.reads.transposeRead.greenPair_eq_bulk hν (um k).1.2.2.1 (up k).1.2.2.1 (humT k)
    ((R.support k).trans hηT') (humRT k) (hupRT k)
  rw [hL, hR, ← integral_sub
    (S.reads.bulk_integrableOn (L.smooth k) (R.smooth k) (hc L.wave L.support k))
    (T.reads.transposeRead.bulk_integrableOn (R.smooth k) (L.smooth k) (hc R.wave R.support k))]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  exact bulk_diff_eq_sum S T _ _ y

end WaveComparison

section Localization

variable {D₁ : ProductBoundaryChart (m + 1) M} {D₂ : ProductBoundaryChart (m + 1) N}
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {A : Form (m + 1) M} {A' : Form (m + 1) N}
    {q : M → ℂ} {q' : N → ℂ} {y₀ : E (m + 1)}
    (S : SignedNormalCollar D₁ g A q y₀) (T : SignedNormalCollar D₂ g' A' q' y₀)

private def modalSum {ξ : Fin m → ℝ} (hξ : ξ ≠ 0) (r : ℕ) (z : E m) : ℂ :=
  ∑ ij : I, layerMonomialMoment ξ 1 1 (S.reads.principalLayerCoeffs hξ).kappa
    (T.reads.transposeRead.principalLayerCoeffs (neg_ne_zero.mpr hξ)).kappa
    (coefficientDiff S T ij) r ij.1 ij.2 z

set_option maxHeartbeats 800000 in
private theorem AlignedNormalCharts.modalSum_eqOn_zero
    (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {x : M} (D : AlignedNormalCharts g g' Γ ι x)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (hA : SmoothForm A) (hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ}
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q)
    (hq' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q')
    (S : SignedNormalCollar D.L g A q D.y) (T : SignedNormalCollar D.R g' A' q' D.y)
    {V : Set (E m)} (hV : IsOpen V)
    (hVT : V ⊆ S.reads.signedFaceDomain ∩ T.reads.signedFaceDomain)
    (r : ℕ) (hjets : ∀ z ∈ V, S.collar.JetsBelow T.collar r z.ofLp)
    {ξ : Fin m → ℝ} (hξ : ξ ≠ 0) : EqOn (modalSum S T hξ r) 0 V := by
  let ρ := (S.reads.principalLayerCoeffs hξ).kappa
  let σ := (T.reads.transposeRead.principalLayerCoeffs (neg_ne_zero.mpr hξ)).kappa
  have hρ : ContinuousOn ρ V :=
    (S.reads.principalLayerCoeffs hξ).kappa_smooth.continuousOn.mono (hVT.trans inter_subset_left)
  have hσ : ContinuousOn σ V :=
    (T.reads.transposeRead.principalLayerCoeffs (neg_ne_zero.mpr hξ)).kappa_smooth.continuousOn.mono
      (hVT.trans (show _ ⊆ T.reads.transposeRead.signedFaceDomain from inter_subset_right))
  have hp z (hz : z ∈ V) : 0 < ρ z + σ z := add_pos
    ((S.reads.principalLayerCoeffs hξ).kappa_pos z (hVT hz).1)
    ((T.reads.transposeRead.principalLayerCoeffs (neg_ne_zero.mpr hξ)).kappa_pos z (hVT hz).2)
  apply eqOn_zero_of_complex_squared_test_pairings hV
  · exact continuousOn_finsetSum _ fun ij _ =>
      layerMonomialMoment_continuousOn ξ continuousOn_const continuousOn_const hρ hσ hp
        (coefficientDiff_smooth S T ij) r ij.1 ij.2
  intro a ha hac haV
  let K := tsupport a
  let b (z : E m) : ℂ := a z
  have hK : IsCompact K := hac
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp ha
  have hb₀ : ∀ z ∉ K, b z = 0 := fun z hz => by
    change (a z : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero]
  have hKS := haV.trans (hVT.trans inter_subset_left)
  have hKT := haV.trans (hVT.trans inter_subset_right)
  obtain ⟨η, hη⟩ := exists_common_normal_cutoff hac
    (S.reads.isOpen_signedLayerDomain.inter T.reads.isOpen_signedLayerDomain)
    (show K ×ˢ {(0 : ℝ)} ⊆ S.reads.signedLayerDomain ∩ T.reads.signedLayerDomain from by
      rintro ⟨z,t⟩ hp
      have ht : t = 0 := hp.2
      subst t
      exact ⟨hKS hp.1, hKT hp.1⟩)
  have hηS := hη.trans (show _ ⊆ S.reads.signedLayerDomain from inter_subset_left)
  have hηT := hη.trans (show _ ⊆ T.reads.signedLayerDomain from inter_subset_right)
  let L := S.reads.stretchedTrial hξ hac hKS b hb.contDiffOn hb₀ η (r + 2)
  let R := T.reads.transposeRead.stretchedTrial (neg_ne_zero.mpr hξ) hac hKT b
    hb.contDiffOn hb₀ η (r + 2)
  have hlim := L.tendsto_scaled_monomial_sum R hac η.rOut_pos
    (fun z hz => hp z (haV hz)) r Prod.fst Prod.snd (coefficientDiff S T)
    (coefficientDiff_smooth S T)
    (fun ij z hz n hn => coefficientDiff_jet_low S T (hjets _ (haV hz)) ij hn)
  have hzero := D.fullTrial_monomial_sum_tendsto_zero hn hμ hν hΓ hΔ hι hA hA' hq hq' hD
    S T hξ hac hKS hKT b hb hb₀ η hηS hηT r
  have he := tendsto_nhds_unique hlim hzero
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hV.measurableSet haV
    (f := fun z => (a z : ℂ)^2 * modalSum S T hξ r z)
    (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz.2])]
  refine (setIntegral_congr_fun hac.measurableSet (fun z _ => ?_)).trans he
  change (b z)^2 * modalSum S T hξ r z = _
  rw [pow_two, modalSum, mul_sum]
  apply sum_congr rfl
  intro ij _
  exact (layerMonomialMoment_amplitude ξ b b ρ σ (coefficientDiff S T ij) r ij.1 ij.2 z).symm

end Localization

section Contraction

variable {D₁ : ProductBoundaryChart (m + 1) M} {D₂ : ProductBoundaryChart (m + 1) N}
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {A : Form (m + 1) M} {A' : Form (m + 1) N}
    {q : M → ℂ} {q' : N → ℂ} {y₀ : E (m + 1)}
    (S : SignedNormalCollar D₁ g A q y₀) (T : SignedNormalCollar D₂ g' A' q' y₀)

private theorem transpose_kappa {ξ : Fin m → ℝ} (hξ : ξ ≠ 0) :
    (T.reads.transposeRead.principalLayerCoeffs hξ).kappa = (T.reads.principalLayerCoeffs hξ).kappa :=
  rfl

set_option maxHeartbeats 800000 in
private theorem modalSum_eq_leading {ξ : Fin m → ℝ} (hξ : ξ ≠ 0) {r : ℕ}
    (hr : 0 < r) (z : E m) (hj : S.collar.JetsBelow T.collar r z.ofLp) :
    let ρ := Real.sqrt (ξ ⬝ᵥ ((S.collar.h z.ofLp 0)⁻¹ *ᵥ ξ))
    let J := WeightedJet.normalDensity (S.collar.h z.ofLp 0)
    modalSum S T hξ r z =
      ((J : ℂ) / (2 * (ρ : ℂ)) ^ (r - 1)) * S.collar.leadingMoment T.collar r z.ofLp ξ := by
  let x := z.ofLp
  let C := S.collar
  let D := T.collar
  let ρ := Real.sqrt (ξ ⬝ᵥ ((C.h x 0)⁻¹ *ᵥ ξ))
  let J := WeightedJet.normalDensity (C.h x 0)
  let p : ℂ := 2 * (ρ : ℂ)
  let DN (n : ℕ) := iteratedDeriv n (WeightedJet.normalDensity ∘ C.h x) 0 -
    iteratedDeriv n (WeightedJet.normalDensity ∘ D.h x) 0
  let DG (n : ℕ) := iteratedDeriv n (WeightedJet.tangentialDensity ∘ C.h x) 0 -
    iteratedDeriv n (WeightedJet.tangentialDensity ∘ D.h x) 0
  let DA (n : ℕ) (j : Fin m) := iteratedDeriv n (C.weightedMagneticSlice x j) 0 -
    iteratedDeriv n (D.weightedMagneticSlice x j) 0
  let DE (n : ℕ) := iteratedDeriv n (C.weightedElectricSlice x) 0 -
    iteratedDeriv n (D.weightedElectricSlice x) 0
  have h00 : C.h x 0 = D.h x 0 := by simpa only [iteratedDeriv_zero] using hj.1 0 hr
  have hρS := S.kappa_eq hξ z
  have hρT : (T.reads.transposeRead.principalLayerCoeffs (neg_ne_zero.mpr hξ)).kappa z = ρ := by
    rw [transpose_kappa, T.kappa_eq]
    change Real.sqrt ((-ξ) ⬝ᵥ ((D.h x 0)⁻¹ *ᵥ (-ξ))) = ρ
    rw [← h00]
    simp [ρ, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]
  let B (i j : Option (Fin (m + 1))) :=
    layerMonomialMoment ξ 1 1 (S.reads.principalLayerCoeffs hξ).kappa
      (T.reads.transposeRead.principalLayerCoeffs (neg_ne_zero.mpr hξ)).kappa
      (coefficientDiff S T (i,j)) r i j z
  have hjet (n : ℕ) (ij : I) :
      iteratedDeriv n (fun t => coefficientDiff S T ij (z,t)) 0 =
      collarCoefficient (weightedNormalBlock (DN n : ℂ)
        ((DG n).map (Complex.ofReal : ℝ → ℂ))) (normalMagneticBlock (DA n)) (DE n) ij := by
    rw [coefficientDiff_jet, S.coefficient_jet, T.coefficient_jet, collarCoefficient_sub]
    have hK : weightedNormalBlock ((iteratedDeriv n (WeightedJet.normalDensity ∘ C.h x) 0 : ℝ) : ℂ)
          ((iteratedDeriv n (WeightedJet.tangentialDensity ∘ C.h x) 0).map Complex.ofReal) -
        weightedNormalBlock ((iteratedDeriv n (WeightedJet.normalDensity ∘ D.h x) 0 : ℝ) : ℂ)
          ((iteratedDeriv n (WeightedJet.tangentialDensity ∘ D.h x) 0).map Complex.ofReal) =
        weightedNormalBlock (DN n : ℂ) ((DG n).map Complex.ofReal) := by
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun _ => ?_) j <;> simp [DN]
      · refine Fin.cases ?_ (fun j => ?_) j <;> simp [DG, Matrix.sub_apply]
    have hM : (normalMagneticBlock fun j => iteratedDeriv n (C.weightedMagneticSlice x j) 0) -
        (normalMagneticBlock fun j => iteratedDeriv n (D.weightedMagneticSlice x j) 0) =
        normalMagneticBlock (DA n) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [DA, normalMagneticBlock]
    rw [hK, hM]
  change (S.reads.principalLayerCoeffs hξ).kappa z = ρ at hρS
  have hpadd : ((ρ + ρ : ℝ) : ℂ) = p := by push_cast; dsimp [p]; ring
  have hB₀₀ : B none none = (if 2 ≤ r then DE (r - 2) else 0) / p ^ (r - 1) := by
    have hd : layerDegree r (none : Option (Fin (m + 1))) none = r - 2 := by
      simp [layerDegree, layerDerivativeOrder]
    have he : layerExcess r (none : Option (Fin (m + 1))) none = 2 - r := by
      simp [layerExcess, layerDerivativeOrder]
    by_cases hb : 2 ≤ r
    · simp only [B, layerMonomialMoment, hd, he, Nat.sub_eq_zero_of_le hb, if_true,
        if_pos hb, hjet, hρS, hρT, hpadd, normalLayerJetLimit, Option.elim, Pi.one_apply,
        mul_one, collarCoefficient]
      rw [show r - 2 + 1 = r - 1 by omega]
    · have hn : 2 - r ≠ 0 := by omega
      simp only [B, layerMonomialMoment, he, if_neg hn, if_neg hb, zero_div]
  have hB₀n : B none (some 0) = 0 := by
    have hd : layerDegree r (none : Option (Fin (m + 1))) (some 0) = r - 1 := by
      simp [layerDegree, layerDerivativeOrder]
    have he : layerExcess r (none : Option (Fin (m + 1))) (some 0) = 0 := by
      simp [layerExcess, layerDerivativeOrder] <;> omega
    simp [B, layerMonomialMoment, hd, he, hjet, collarCoefficient, normalMagneticBlock]
  have hBn₀ : B (some 0) none = 0 := by
    have hd : layerDegree r (some (0 : Fin (m + 1))) none = r - 1 := by
      simp [layerDegree, layerDerivativeOrder]
    have he : layerExcess r (some (0 : Fin (m + 1))) none = 0 := by
      simp [layerExcess, layerDerivativeOrder] <;> omega
    simp [B, layerMonomialMoment, hd, he, hjet, collarCoefficient, normalMagneticBlock]
  have hB₀s (j : Fin m) :
      B none (some j.succ) = ((ξ j : ℂ) * DA (r - 1) j) / p ^ r := by
    have hd : layerDegree r (none : Option (Fin (m + 1))) (some j.succ) = r - 1 := by
      simp [layerDegree, layerDerivativeOrder]
    have he : layerExcess r (none : Option (Fin (m + 1))) (some j.succ) = 0 := by
      simp [layerExcess, layerDerivativeOrder] <;> omega
    simp only [B, layerMonomialMoment, hd, he, if_true, hjet, hρS, hρT, hpadd,
      normalLayerJetLimit, leadingLayerDirection, Option.elim, Pi.one_apply, mul_one, collarCoefficient,
      normalMagneticBlock, Fin.cases_succ, Pi.neg_apply, Complex.ofReal_neg]
    rw [show r - 1 + 1 = r by omega]
    congr 1
    linear_combination -(ξ j : ℂ) * DA (r - 1) j * Complex.I_sq
  have hBs₀ (i : Fin m) :
      B (some i.succ) none = ((ξ i : ℂ) * DA (r - 1) i) / p ^ r := by
    have hd : layerDegree r (some i.succ) (none : Option (Fin (m + 1))) = r - 1 := by
      simp [layerDegree, layerDerivativeOrder]
    have he : layerExcess r (some i.succ) (none : Option (Fin (m + 1))) = 0 := by
      simp [layerExcess, layerDerivativeOrder] <;> omega
    simp only [B, layerMonomialMoment, hd, he, if_true, hjet, hρS, hρT, hpadd,
      normalLayerJetLimit, leadingLayerDirection, Option.elim, Pi.one_apply, mul_one, collarCoefficient,
      normalMagneticBlock, Fin.cases_succ]
    rw [show r - 1 + 1 = r by omega]
    congr 1
    linear_combination -(ξ i : ℂ) * DA (r - 1) i * Complex.I_sq
  have hBs (i j : Fin (m + 1)) :
      B (some i) (some j) =
        (weightedNormalBlock (DN r : ℂ) ((DG r).map Complex.ofReal) i j *
          leadingLayerDirection ξ ρ i * leadingLayerDirection (-ξ) ρ j) / p ^ (r + 1) := by
    have hd : layerDegree r (some i) (some j) = r := by simp [layerDegree, layerDerivativeOrder]
    have he : layerExcess r (some i) (some j) = 0 := by simp [layerExcess, layerDerivativeOrder] <;> omega
    simp only [B, layerMonomialMoment, hd, he, if_true, hjet, hρS, hρT, hpadd,
      normalLayerJetLimit, Option.elim, Pi.one_apply, mul_one, collarCoefficient]
  have hsum₁ :
      (∑ j : Fin (m + 1), B none (some j)) =
        (∑ j : Fin m, ((ξ j : ℂ) * DA (r - 1) j)) / p ^ r := by
    rw [Fin.sum_univ_succ, hB₀n, zero_add]
    simp only [hB₀s, sum_div]
  have hsum₂ :
      (∑ i : Fin (m + 1), B (some i) none) =
        (∑ i : Fin m, ((ξ i : ℂ) * DA (r - 1) i)) / p ^ r := by
    rw [Fin.sum_univ_succ, hBn₀, zero_add]
    simp only [hBs₀, sum_div]
  have hsumG :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), B (some i) (some j)) =
        ((ρ ^ 2 * DN r + ξ ⬝ᵥ (DG r *ᵥ ξ) : ℝ) : ℂ) / p ^ (r + 1) := by
    simp only [hBs, ← sum_div]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, weightedNormalBlock_zero_zero, weightedNormalBlock_zero_succ,
      weightedNormalBlock_succ_zero, weightedNormalBlock_succ_succ, zero_mul, sum_const_zero,
      add_zero, zero_add, leadingLayerDirection, Fin.cases_zero, Fin.cases_succ, Matrix.map_apply]
    have htan := Collar.tangentialDensity_contraction_jet C D x ξ r
    simp only [Collar.tangentialDensity_entry_jet, ← Complex.ofReal_sub, ← Matrix.sub_apply] at htan
    have ht : (∑ i, ∑ j, ((DG r i j : ℝ) : ℂ) * (Complex.I * (ξ i : ℂ)) *
        (Complex.I * ((-ξ) j : ℂ))) = ((ξ ⬝ᵥ (DG r *ᵥ ξ) : ℝ) : ℂ) := by
      rw [sum_comm]
      exact htan
    rw [ht]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  change (∑ ij : I, B ij.1 ij.2) = _
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp only [Fintype.sum_option, sum_add_distrib]
  rw [hB₀₀, hsum₁, hsum₂, hsumG]
  have hM : (∑ j : Fin m, (2 * (ξ j : ℂ)) * DA (r - 1) j) =
      2 * ∑ j : Fin m, (ξ j : ℂ) * DA (r - 1) j := by
    rw [mul_sum]
    simp only [mul_assoc]
  have h := Collar.leadingMoment_of_modal_contraction hr hj ξ hξ
  change ((ρ ^ 2 * DN r + ξ ⬝ᵥ (DG r *ᵥ ξ) : ℝ) : ℂ) / p ^ (r + 1) +
    (∑ j, (2 * (ξ j : ℂ)) * DA (r - 1) j) / p ^ r +
    (if 2 ≤ r then DE (r - 2) else 0) / p ^ (r - 1) =
      ((J : ℂ) / p ^ (r - 1)) * C.leadingMoment D r x ξ at h
  rw [← h, hM]
  ring

/-- The first possibly nonzero jet moment vanishes for the two normalized
collars measured through the actual partial Cauchy data. -/
theorem AlignedNormalCharts.leadingMoment_eq_zero_of_data
    (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {x : M} (D : AlignedNormalCharts g g' Γ ι x)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (hA : SmoothForm A) (hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ}
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q)
    (hq' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q')
    (S : SignedNormalCollar D.L g A q D.y) (T : SignedNormalCollar D.R g' A' q' D.y)
    {V : Set (E m)} (hV : IsOpen V)
    (hVT : V ⊆ S.reads.signedFaceDomain ∩ T.reads.signedFaceDomain)
    (r : ℕ) (hr : 0 < r) (hjets : ∀ z ∈ V, S.collar.JetsBelow T.collar r z.ofLp)
    : ∀ z ∈ V, ∀ ξ ≠ 0, S.collar.leadingMoment T.collar r z.ofLp ξ = 0 := by
  intro z hz ξ hξ
  have hz₀ := D.modalSum_eqOn_zero hn hμ hν hΓ hΔ hι hA hA' hq hq' hD S T
    hV hVT r hjets hξ hz
  have h := modalSum_eq_leading S T hξ hr z (hjets z hz)
  have hρ : 0 < Real.sqrt (ξ ⬝ᵥ ((S.collar.h z.ofLp 0)⁻¹ *ᵥ ξ)) :=
    Real.sqrt_pos.mpr (by simpa only [star_trivial] using
      ((S.collar.h_pos z.ofLp 0 le_rfl).inv.dotProduct_mulVec_pos hξ))
  have hJ : 0 < WeightedJet.normalDensity (S.collar.h z.ofLp 0) :=
    Real.sqrt_pos.mpr (S.collar.h_pos z.ofLp 0 le_rfl).det_pos
  have hnz := div_ne_zero (Complex.ofReal_ne_zero.mpr hJ.ne')
    (pow_ne_zero (r - 1) (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
      (Complex.ofReal_ne_zero.mpr hρ.ne')))
  exact (mul_eq_zero.mp (h.symm.trans hz₀)).resolve_left hnz

end Contraction
end LocalCalderon.GlobalN1
