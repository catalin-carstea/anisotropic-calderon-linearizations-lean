module

public import Proof.LocalCalderon.GlobalN1TrialLimits

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter Matrix FinAtlas
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.ElectricCap
open CalderonPatch.BoundaryLayer
open scoped ContDiff Manifold Topology ENNReal

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

@[expose] def tangentialGram (g : Metric (m + 1) M) (D : ProductBoundaryChart (m + 1) M)
    (z : E m) : Matrix (Fin m) (Fin m) ℝ :=
  (modelChartGramWithin g D (euclideanCollar m (z, 0))).submatrix Fin.succ Fin.succ

theorem principalDensity_neg (G : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    principalDensity G (-ξ) = principalDensity G ξ := by
  simp [principalDensity, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct]

theorem SignedMagneticReads.density_mul_decay_eq
    {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M} {A : Form (m + 1) M}
    {q : M → ℂ} {y₀ : E (m + 1)} (S : SignedMagneticReads D g A q y₀)
    {ξ : Fin m → ℝ} (hξ : ξ ≠ 0)
    (hN : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1)
    (hOrth : ∀ y ∈ modelChartTarget D, ∀ i : Fin (m + 1), i ≠ 0 →
      modelChartGramWithin g D y 0 i = 0)
    {z : E m} (hz : z ∈ S.signedFaceDomain) :
    S.density (euclideanCollar m (z, 0)) * (S.principalLayerCoeffs hξ).kappa z =
      principalDensity (tangentialGram g D z) ξ := by
  let y := euclideanCollar m (z, 0)
  let G := modelChartGramWithin g D y
  have hy := S.face_point_mem_modelChartTarget hz
  have hb : y ∈ Metric.ball y₀ S.r ∩ halfSpace (m + 1) :=
    ⟨hz, (modelChartTarget_eq D ▸ hy).2⟩
  have hp : G.PosDef :=
    metricGramOfDerivative_posDef g _ (modelChartInverse_mfderivWithin_injective D hy)
  have h0 : G 0 0 = 1 := hN _ hy
  have hs (i : Fin m) : G 0 i.succ = 0 := hOrth _ hy _ (Fin.succ_ne_zero i)
  have hdet : G.det = (G.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp [h0, hs]
  have hinv := (inv_normalBlock hp h0 hs).2.2
  have hT : S.splitInverse (z, 0) = (G.submatrix Fin.succ Fin.succ)⁻¹ := by
    change (S.inverse y).submatrix Fin.succ Fin.succ = _
    rw [S.inverse_eq hb, hinv]
  change S.density y * boundaryDecayRate S.splitInverse ξ z =
    Real.sqrt (G.submatrix Fin.succ Fin.succ).det *
      Real.sqrt (ξ ⬝ᵥ ((G.submatrix Fin.succ Fin.succ)⁻¹ *ᵥ ξ))
  rw [S.density_eq hb]
  change Real.sqrt G.det * boundaryDecayRate S.splitInverse ξ z = _
  rw [hdet, boundaryDecayRate, hT]

theorem SignedMagneticReads.tangentialGram_posDef
    {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M} {A : Form (m + 1) M}
    {q : M → ℂ} {y₀ : E (m + 1)} (S : SignedMagneticReads D g A q y₀)
    {z : E m} (hz : z ∈ S.signedFaceDomain) : (tangentialGram g D z).PosDef :=
  (metricGramOfDerivative_posDef g _ (modelChartInverse_mfderivWithin_injective D
    (S.face_point_mem_modelChartTarget hz))).submatrix (Fin.succ_injective m)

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

/-- The analytic bound needed for a sequence of lifted principal waves. -/
def PrincipalLiftBound (d : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) X] [IsManifold (𝓡∂ (d + 1)) ∞ X]
    [MeasurableSpace X] [BorelSpace X] : Prop :=
  ∀ {D : ProductBoundaryChart (d + 1) X} {g : Metric (d + 1) X} {A : Form (d + 1) X}
    {q : X → ℂ} {y₀ : E (d + 1)} (S : SignedMagneticReads D g A q y₀)
    (𝒜 : FinAtlas (d + 1) X) (μ : Measure X) [IsFiniteMeasure μ] {Γ : Set X}
    {ξ : Fin d → ℝ} (hξ : ξ ≠ 0) {K : Set (E d)}
    (hK : IsCompact K) (hKU : K ⊆ S.signedFaceDomain)
    (a : E d → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ z ∉ K, a z = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ tsupport η ⊆ S.signedLayerDomain)
    (u : ℕ → traceLifts (m := d) Γ)
    (huS : ∀ k, tsupport (u k : X → ℂ) ⊆ D.coord.source)
    (huR : ∀ k, EqOn (S.principalTrial hξ a η k)
      ((u k : X → ℂ) ∘ modelChartInverse D) (modelChartTarget D)),
    ∃ C : ℝ, ∀ k, reciprocalFrequency k * ‖traceLiftJets 𝒜 μ Γ (u k)‖ ≤ C

private theorem memLp_top_of_smooth {μ : Measure M} [IsFiniteMeasure μ] {q : M → ℂ}
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q) : MemLp q ⊤ μ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuous.continuousOn
  exact MemLp.of_bound hq.continuous.aestronglyMeasurable B
    (Eventually.of_forall fun x => hB x (mem_univ x))

variable [ConnectedSpace M] [ConnectedSpace N]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxHeartbeats 30000 in
theorem AlignedNormalCharts.tangentialGram_eqOn_of_lift_bound
    (hLiftM : PrincipalLiftBound m M) (hLiftN : PrincipalLiftBound m N) (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {x : M} (D : AlignedNormalCharts g g' Γ ι x)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (hA : SmoothForm A) (hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ}
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q)
    (hq' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q') :
    ∃ V : Set (E m), IsOpen V ∧ ((euclideanCollar m).symm D.y).1 ∈ V ∧
      (∀ z ∈ V, euclideanCollar m (z, 0) ∈ modelChartTarget D.L) ∧
      EqOn (tangentialGram g D.L) (tangentialGram g' D.R) V := by
  unfold PrincipalLiftBound at hLiftM hLiftN
  letI := hμ.isFiniteMeasure
  letI := hν.isFiniteMeasure
  have hAneg : SmoothForm (-A') := fun p i => (hA' p i).neg
  have hyR : D.y ∈ modelChartTarget D.R := by
    rw [modelChartTarget_eq, ← D.ambient_eq, ← modelChartTarget_eq]
    exact D.y_target
  obtain ⟨S⟩ := exists_signedMagneticReads D.L g hA hq D.y_target
  obtain ⟨T⟩ := exists_signedMagneticReads D.R g' hAneg hq' hyR
  let V := S.signedFaceDomain ∩ T.signedFaceDomain
  have hV : IsOpen V := S.isOpen_signedFaceDomain.inter T.isOpen_signedFaceDomain
  let z₀ := ((euclideanCollar m).symm D.y).1
  have hz₀ : euclideanCollar m (z₀, 0) = D.y := by
    have he : (euclideanCollar m).symm D.y = (z₀, 0) := by
      refine Prod.ext (show ((euclideanCollar m).symm D.y).1 = z₀ from rfl) ?_
      have p := congrArg (fun x : E (m + 1) => x 0) ((euclideanCollar m).apply_symm_apply D.y)
      simpa only [euclideanCollar_height, D.y_face] using p
    rw [← he, ContinuousLinearEquiv.apply_symm_apply]
  have hzV : z₀ ∈ V := by
    constructor
    · change euclideanCollar m (z₀, 0) ∈ Metric.ball D.y S.r
      rw [hz₀]
      exact Metric.mem_ball_self S.hr
    · change euclideanCollar m (z₀, 0) ∈ Metric.ball D.y T.r
      rw [hz₀]
      exact Metric.mem_ball_self T.hr
  refine ⟨V, hV, hzV, fun z hz => S.face_point_mem_modelChartTarget hz.1, ?_⟩
  have hN₁ (y) (hy : y ∈ modelChartTarget D.L) := (D.normal_left y hy).1
  have hO₁ (y) (hy : y ∈ modelChartTarget D.L) := (D.normal_left y hy).2
  have hN₂ (y) (hy : y ∈ modelChartTarget D.R) := (D.normal_right y hy).1
  have hO₂ (y) (hy : y ∈ modelChartTarget D.R) := (D.normal_right y hy).2
  refine metric_eqOn_of_principalPairings (by omega) hV
    (fun z hz => S.tangentialGram_posDef hz.1) (fun z hz => T.tangentialGram_posDef hz.2)
    ?_ ?_ ?_
  · intro ξ hξ
    have hR : Continuous (fun z => S.density (euclideanCollar m (z, 0))) :=
      S.density_smooth.continuous.comp ((euclideanCollar m).continuous.comp
        (continuous_id'.prodMk continuous_const))
    exact ((hR.continuousOn.mul (S.principalLayerCoeffs hξ).kappa_smooth.continuousOn).mono
      (show V ⊆ S.signedFaceDomain from inter_subset_left)).congr
      (fun _ hz => (S.density_mul_decay_eq hξ hN₁ hO₁ hz.1).symm)
  · intro ξ hξ
    have hR : Continuous (fun z => T.density (euclideanCollar m (z, 0))) :=
      T.density_smooth.continuous.comp ((euclideanCollar m).continuous.comp
        (continuous_id'.prodMk continuous_const))
    exact ((hR.continuousOn.mul (T.principalLayerCoeffs hξ).kappa_smooth.continuousOn).mono
      (show V ⊆ T.signedFaceDomain from inter_subset_right)).congr
      (fun _ hz => (T.density_mul_decay_eq hξ hN₂ hO₂ hz.2).symm)
  · intro ξ hξ a ha hac haV
    let K := tsupport a
    let b (z : E m) : ℂ := a z
    have hK : IsCompact K := hac
    have hKS : K ⊆ S.signedFaceDomain := haV.trans inter_subset_left
    have hKT : K ⊆ T.signedFaceDomain := haV.trans inter_subset_right
    have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp ha
    have hb₀ : ∀ z ∉ K, b z = 0 := fun z hz => by
      change (a z : ℂ) = 0
      rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero]
    obtain ⟨η, hη⟩ := exists_common_normal_cutoff hK
      (S.isOpen_signedLayerDomain.inter T.isOpen_signedLayerDomain)
      (show K ×ˢ {(0 : ℝ)} ⊆ S.signedLayerDomain ∩ T.signedLayerDomain from by
        rintro ⟨z, t⟩ hp
        have ht : t = 0 := hp.2
        subst t
        exact ⟨hKS hp.1, hKT hp.1⟩)
    have hηS := hη.trans (show S.signedLayerDomain ∩ T.signedLayerDomain ⊆
      S.signedLayerDomain from inter_subset_left)
    have hηT := hη.trans (show S.signedLayerDomain ∩ T.signedLayerDomain ⊆
      T.signedLayerDomain from inter_subset_right)
    have trial : ∀ (ζ : Fin m → ℝ) (hζ : ζ ≠ 0),
        ∃ u : ℕ → matchedLifts (m := m) Γ Δ ι,
          (∀ k, tsupport ((u k).1.1 : M → ℂ) ⊆ D.L.coord.source) ∧
          (∀ k, tsupport ((u k).1.2 : N → ℂ) ⊆ D.R.coord.source) ∧
          (∀ k, EqOn (S.principalTrial hζ b η k)
            (((u k).1.1 : M → ℂ) ∘ modelChartInverse D.L) (modelChartTarget D.L)) ∧
          (∀ k, EqOn (T.principalTrial hζ b η k)
            (((u k).1.2 : N → ℂ) ∘ modelChartInverse D.R) (modelChartTarget D.R)) := by
      intro ζ hζ
      have eS (k) := S.principalTrial_support hζ hK hKS b hb.contDiffOn hb₀ η k
      have eT (k) := T.principalTrial_support hζ hK hKT b hb.contDiffOn hb₀ η k
      have hsS (k) := (eS k).2.2.trans
        (show euclideanCollar m '' (K ×ˢ tsupport η) ⊆ splitL (m + 1) ⁻¹' D.L.ambient from
          fun _ ⟨p, hp, he⟩ => he ▸ S.ambient_sub (hηS hp))
      have hsT (k) := (eT k).2.2.trans
        (show euclideanCollar m '' (K ×ˢ tsupport η) ⊆ splitL (m + 1) ⁻¹' D.R.ambient from
          fun _ ⟨p, hp, he⟩ => he ▸ T.ambient_sub (hηT hp))
      have hf k y (hy : y 0 = 0) : S.principalTrial hζ b η k y = T.principalTrial hζ b η k y := by
        obtain ⟨⟨z, t⟩, rfl⟩ := (euclideanCollar m).surjective y
        have ht : t = 0 := by simpa using hy
        subst t
        rw [S.principalTrial_face, T.principalTrial_face]
      choose u huS huT hrS hrT using fun k => D.exists_paired_modelLifts hΓ hΔ hι
        (eS k).1 (eT k).1 (eS k).2.1 (eT k).2.1 (hsS k) (hsT k) (hf k)
      exact ⟨u, huS, huT, hrS, hrT⟩
    have hξneg : -ξ ≠ 0 := neg_ne_zero.mpr hξ
    obtain ⟨up, upS, upT, upRS, upRT⟩ := trial ξ hξ
    obtain ⟨um, umS, umT, umRS, umRT⟩ := trial (-ξ) hξneg
    obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
    obtain ⟨ℬ⟩ := exists_finAtlas (n := m + 1) (M := N)
    have hqB := memLp_top_of_smooth (μ := μ) hq
    have hqB' := memLp_top_of_smooth (μ := ν) hq'
    obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g hA hqB
    obtain ⟨Λ', hc'⟩ := ℬ.exists_coeffs g' hAneg hqB'
    obtain ⟨CpS, hpS⟩ := hLiftM S 𝒜 μ hξ hK hKS b hb.contDiffOn hb₀ η hηS (fun k => (up k).1.1) upS upRS
    obtain ⟨CpT, hpT⟩ := hLiftN T ℬ ν hξ hK hKT b hb.contDiffOn hb₀ η hηT (fun k => (up k).1.2) upT upRT
    obtain ⟨CmS, hmS⟩ := hLiftM S 𝒜 μ hξneg hK hKS b hb.contDiffOn hb₀ η hηS (fun k => (um k).1.1) umS umRS
    obtain ⟨CmT, hmT⟩ := hLiftN T ℬ ν hξneg hK hKT b hb.contDiffOn hb₀ η hηT (fun k => (um k).1.2) umT umRT
    have faceS (k z) (hz : z ∈ K) :
        ((um k).1.1 : M → ℂ) (modelChartInverse D.L (euclideanCollar m (z, 0))) =
          tangentialWave (-ξ) (reciprocalFrequency k) z * b z :=
      (umRS k (S.face_point_mem_modelChartTarget (hKS hz))).symm.trans
        (S.principalTrial_face hξneg b η k z)
    have faceT (k z) (hz : z ∈ K) :
        ((up k).1.2 : N → ℂ) (modelChartInverse D.R (euclideanCollar m (z, 0))) =
          tangentialWave (-(-ξ)) (reciprocalFrequency k) z * b z := by
      rw [neg_neg]
      exact (upRT k (T.face_point_mem_modelChartTarget (hKT hz))).symm.trans
        (T.principalTrial_face hξ b η k z)
    obtain ⟨hresS, hlimS⟩ := S.principalTrial_greenPair_limits 𝒜 hμ hc hξ hK hKS
      b hb.contDiffOn hb₀ η hηS hN₁ hO₁ (fun k => (up k).1.1) (fun k => (um k).1.1) upS upRS faceS CmS hmS
    obtain ⟨hresT, hlimT⟩ := T.principalTrial_greenPair_limits ℬ hν hc' hξneg hK hKT
      b hb.contDiffOn hb₀ η hηT hN₂ hO₂ (fun k => (um k).1.2) (fun k => (up k).1.2) umT umRT faceT CpT hpT
    let C := max (max CpS CpT) (max CmS CmT)
    have hlim0 := tendsto_scaled_greenPair_difference hn hμ hν hΓ hΔ hι hA hA'
      hq hq' hqB hqB' hD 𝒜 ℬ hc hc' up um reciprocalFrequency
      (fun k => (reciprocalFrequency_pos k).le) reciprocalFrequency_le_one C
      (fun k => (hpS k).trans (le_max_left .. |>.trans (le_max_left ..)))
      (fun k => (hpT k).trans (le_max_right .. |>.trans (le_max_left ..)))
      (fun k => (hmS k).trans (le_max_left .. |>.trans (le_max_right ..)))
      (fun k => (hmT k).trans (le_max_right .. |>.trans (le_max_right ..))) hresS hresT
    have e := tendsto_nhds_unique (hlimS.sub hlimT) (hlim0.congr (by
      intro k
      simp only [mul_sub]))
    have he := sub_eq_zero.mp e
    have hs_eq :
        (∫ z in K, (S.density (euclideanCollar m (z, 0)) : ℂ) *
          ((S.principalLayerCoeffs hξ).kappa z : ℂ) * b z ^ 2) =
          ((∫ z in V, a z ^ 2 * principalDensity (tangentialGram g D.L z) ξ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (f := fun z : E m => (↑(a z ^ 2 * principalDensity (tangentialGram g D.L z) ξ) : ℂ))
        hV.measurableSet haV
        (by intro z hz; simp [image_eq_zero_of_notMem_tsupport hz.2])]
      apply setIntegral_congr_fun hK.measurableSet
      intro z hz
      dsimp only []
      rw [← S.density_mul_decay_eq hξ hN₁ hO₁ (hKS hz)]
      push_cast
      change _ = (a z : ℂ) ^ 2 * _
      ring
    have ht_eq :
        (∫ z in K, (T.density (euclideanCollar m (z, 0)) : ℂ) *
          ((T.principalLayerCoeffs hξneg).kappa z : ℂ) * b z ^ 2) =
          ((∫ z in V, a z ^ 2 * principalDensity (tangentialGram g' D.R z) ξ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (f := fun z : E m => (↑(a z ^ 2 * principalDensity (tangentialGram g' D.R z) ξ) : ℂ))
        hV.measurableSet haV
        (by intro z hz; simp [image_eq_zero_of_notMem_tsupport hz.2])]
      apply setIntegral_congr_fun hK.measurableSet
      intro z hz
      dsimp only []
      rw [← principalDensity_neg _ ξ, ← T.density_mul_decay_eq hξneg hN₂ hO₂ (hKT hz)]
      push_cast
      change _ = (a z : ℂ) ^ 2 * _
      ring
    rw [hs_eq, ht_eq] at he
    exact Complex.ofReal_injective he

end LocalCalderon.GlobalN1
