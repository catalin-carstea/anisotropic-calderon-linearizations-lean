module

public import Proof.LocalCalderon.GlobalN1FullChartTransfer

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter FinAtlas
open LocalCalderon.Global.ElectricCap
open LocalCalderon.Global.Cap
open CalderonPatch.BoundaryLayer
open scoped ContDiff Manifold Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
  [IsManifold (𝓡∂ (m + 1)) ∞ M]

set_option maxHeartbeats 800000 in
theorem SignedMagneticReads.fullWave_greenPair_residual_limit
    {D : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M} {A : Form (m + 1) M}
    {q : M → ℂ} {y₀ : E (m + 1)} (S : SignedMagneticReads D g A q y₀)
    (𝒜 : FinAtlas (m + 1) M) {μ : Measure M} [IsFiniteMeasure μ] (hμ : MetricVolume g μ)
    {Λ Q : ℝ} (hc : 𝒜.Coeffs g μ A q Λ Q) {Γ : Set M}
    {ξ : Fin m → ℝ} (hξ : ξ ≠ 0)
    {K : Set (E m)} (hK : IsCompact K) (hKU : K ⊆ S.signedFaceDomain)
    (a : E m → ℂ) (ha : ContDiffOn ℝ ∞ a S.signedFaceDomain) (ha₀ : ∀ y ∉ K, a y = 0)
    (η : ContDiffBump (0 : ℝ)) (hrect : K ×ˢ tsupport η ⊆ S.signedLayerDomain)
    (hN : ∀ y ∈ modelChartTarget D, modelChartGramWithin g D y 0 0 = 1)
    (hOrth : ∀ y ∈ modelChartTarget D, ∀ i : Fin (m + 1), i ≠ 0 →
      modelChartGramWithin g D y 0 i = 0)
    (r order : ℕ) (ho : r + 2 ≤ order)
    (u : ℕ → traceLifts (m := m) Γ)
    (huS : ∀ k, tsupport (u k : M → ℂ) ⊆ D.coord.source)
    (huR : ∀ k, EqOn (S.fullTrial hξ hK a η order (reciprocalFrequency k))
      ((u k : M → ℂ) ∘ modelChartInverse D) (modelChartTarget D)) :
    Tendsto (fun k => (reciprocalFrequency k ^ r)⁻¹ *
      ‖(hc.Bt (traceLiftJets 𝒜 μ Γ (u k))).comp (𝒜.H μ).subtypeL‖) atTop (𝓝 0) := by
  let h := reciprocalFrequency
  let U (k : ℕ) := S.fullTrial hξ hK a η order (h k)
  let K' := euclideanCollar m '' (K ×ˢ tsupport η)
  have hK' : IsCompact K' := (hK.prod η.hasCompactSupport).image (euclideanCollar m).continuous
  have hs (k : ℕ) := S.fullTrial_support hξ hK hKU a ha ha₀ η hrect order (h k)
  have hUs (k : ℕ) : tsupport (U k) ⊆ Metric.ball y₀ S.r := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (hs k).2.2.1 hy
    exact hrect hp
  choose F hF hFS hFR hGreen using fun k => S.exists_greenPair_source hμ
    (u k).2.1 (huS k) (hs k).1 (hs k).2.1 (hUs k) (huR k)
  have hFLp (k : ℕ) : MemLp (F k) 2 μ :=
    (hF k).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨C, hC, hrate⟩ :=
    S.fullWave_residual_bound hξ hK hKU a ha ha₀ η hrect hN hOrth order (by omega)
  let R (k : ℕ) (y : E (m + 1)) := ((h k ^ r)⁻¹ : ℝ) • S.residual (U k) y
  have hp (k : ℕ) : 0 < h k := reciprocalFrequency_pos k
  have hSq : Tendsto (fun k => ∫ y in G9.up, S.density y * ‖R k y‖ ^ 2) atTop (𝓝 0) := by
    apply tendsto_weighted_residual_square_integral hK' S.density S.density_smooth.continuous
      R (fun k => (continuous_const (y := (h k ^ r)⁻¹)).smul (S.residual_smooth (hs k).1).continuous) _ hC zero_lt_one
    · intro k y _ hy
      have hb := hrate (h k) (hp k) (reciprocalFrequency_le_one k) y hy
      have hpow : h k ^ (order - 1) ≤ h k ^ (r + 1) :=
        pow_le_pow_of_le_one (hp k).le (reciprocalFrequency_le_one k) (by omega)
      change ‖((h k ^ r)⁻¹ : ℝ) • S.residual (U k) y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (hp k).le _))]
      calc
        _ ≤ (h k ^ r)⁻¹ * (C * h k ^ (r + 1)) :=
          mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hpow hC))
            (inv_nonneg.mpr (pow_nonneg (hp k).le _))
        _ = C * h k := by rw [pow_succ]; field_simp [(hp k).ne']
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hC (Real.exp_pos _).le)
    · intro k y hy
      change ((h k ^ r)⁻¹ : ℝ) • S.residual (U k) y = 0
      rw [image_eq_zero_of_notMem_tsupport
        (fun hz => hy ((hs k).2.2.1 (S.residual_tsupport_subset _ hz))), smul_zero]
  have hFLim : Tendsto (fun k => (h k ^ r)⁻¹ * ‖(hFLp k).toLp (F k)‖)
      atTop (𝓝 0) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    rw [Real.sqrt_zero] at ht
    refine ht.congr (fun k => ?_)
    change Real.sqrt (∫ y in G9.up, S.density y * ‖R k y‖ ^ 2) = _
    have he : (∫ y in G9.up, S.density y * ‖R k y‖ ^ 2) =
        ((h k ^ r)⁻¹ * ‖(hFLp k).toLp (F k)‖) ^ 2 := by
      rw [mul_pow, S.source_norm_sq hμ (hUs k) (hFLp k) (hFS k) (hFR k), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      simp only [R, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (hp k).le _)),
        mul_pow]
      ring
    rw [he, Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (pow_nonneg (hp k).le _)) (norm_nonneg _))]
  have hb := tendsto_const_nhds.mul hFLim (a := ‖KH 𝒜 μ‖)
  change Tendsto (fun k => (h k ^ r)⁻¹ * ‖(hc.Bt (traceLiftJets 𝒜 μ Γ (u k))).comp (𝒜.H μ).subtypeL‖) atTop (𝓝 0)
  refine squeeze_zero (fun k => mul_nonneg (inv_nonneg.mpr (pow_nonneg (hp k).le r)) (ContinuousLinearMap.opNorm_nonneg _))
    ?_ (by simpa only [mul_zero] using hb)
  intro k
  have hbound : ‖(hc.Bt (traceLiftJets 𝒜 μ Γ (u k))).comp (𝒜.H μ).subtypeL‖ ≤
      ‖KH 𝒜 μ‖ * ‖(hFLp k).toLp (F k)‖ := by
    apply traceLift_residual_norm_le 𝒜 hc (u k) (hFLp k)
    intro φ
    rw [hGreen k φ φ.2.1, sub_eq_self]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    change _ = (0 : ℂ)
    let y := euclideanCollar m (z, 0)
    by_cases hy : y ∈ tsupport (U k)
    · have hyb := hUs k hy
      have hz : z ∈ S.signedFaceDomain := hyb
      have hT := S.face_point_mem_modelChartTarget hz
      have hbd : modelChartInverse D y ∈ (𝓡∂ (m + 1)).boundary M := by
        have hzT : splitL (m + 1) y ∈ D.coord.target := hT
        apply ((𝓡∂ (m + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).2
        intro hi
        have he := (D.interior_iff _ (D.coord.map_target hzT)).1 hi
        rw [D.coord.right_inv hzT, splitL_apply_snd] at he
        simp [y] at he
      rw [show (φ : M → ℂ) (modelChartInverse D y) = 0 from φ.2.2 hbd, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (S.flux_tsupport_subset _ _ h)), zero_mul]
  calc
    _ ≤ (h k ^ r)⁻¹ * (‖KH 𝒜 μ‖ * ‖(hFLp k).toLp (F k)‖) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (pow_nonneg (hp k).le _))
    _ = _ := by ring

end LocalCalderon.GlobalN1
