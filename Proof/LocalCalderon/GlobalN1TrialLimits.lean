module

public import Proof.LocalCalderon.GlobalN1PrincipalTrace
public import Proof.LocalCalderon.GlobalN1PrincipalPair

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

private theorem integral_source_mul_lift_le
    (𝒜 : FinAtlas (m + 1) M) {μ : Measure M} [IsFiniteMeasure μ]
    {Γ : Set M} (v : traceLifts (m := m) Γ) {F : M → ℂ} (hF : MemLp F 2 μ) :
    ‖∫ x, F x * (v : M → ℂ) x ∂μ‖ ≤
      ‖hF.toLp F‖ * ‖valLp (m := m) μ‖ * ‖traceLiftJets 𝒜 μ Γ v‖ := by
  let J := traceLiftJets 𝒜 μ Γ v
  let V := valLp (m := m) μ J
  let W := hF.toLp F
  have hj : (J : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet v (dform v) :=
    MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) v.2.1)
  have hv : (V : M → ℂ) =ᵐ[μ] v :=
    (coeFn_valLp J).trans (hj.mono fun x hx => congrArg (fun j : Jet (m + 1) => j none) hx)
  have hw : (W : M → ℂ) =ᵐ[μ] F := hF.coeFn_toLp
  calc
    ‖∫ x, F x * (v : M → ℂ) x ∂μ‖ = ‖∫ x, W x * V x ∂μ‖ := by
      congr 1
      exact integral_congr_ae ((hw.and hv).mono fun _ hx => congrArg₂ (· * ·) hx.1.symm hx.2.symm)
    _ ≤ ∫ x, ‖W x‖ * ‖V x‖ ∂μ := by
      simpa only [norm_mul] using norm_integral_le_integral_norm (fun x => W x * V x)
    _ ≤ ‖W‖ * ‖V‖ := integral_norm_mul_le W V
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((valLp (m := m) μ).le_opNorm J) (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem SignedMagneticReads.principalTrial_greenPair_limits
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
    (u v : ℕ → traceLifts (m := m) Γ)
    (huS : ∀ k, tsupport (u k : M → ℂ) ⊆ D.coord.source)
    (huR : ∀ k, EqOn (S.principalTrial hξ a η k)
      ((u k : M → ℂ) ∘ modelChartInverse D) (modelChartTarget D))
    (hv : ∀ k z, z ∈ K → (v k : M → ℂ) (modelChartInverse D (euclideanCollar m (z, 0))) =
      tangentialWave (-ξ) (reciprocalFrequency k) z * a z)
    (C : ℝ) (hC : ∀ k, reciprocalFrequency k * ‖traceLiftJets 𝒜 μ Γ (v k)‖ ≤ C) :
    (Tendsto (fun k => (hc.Bt (traceLiftJets 𝒜 μ Γ (u k))).comp (𝒜.H μ).subtypeL)
        atTop (𝓝 0)) ∧
      Tendsto (fun k => (reciprocalFrequency k : ℂ) *
        greenPair g μ A q (u k) (dform (u k : M → ℂ)) (v k)) atTop
        (𝓝 (∫ z in K, (S.density (euclideanCollar m (z, 0)) : ℂ) *
          ((S.principalLayerCoeffs hξ).kappa z : ℂ) * a z ^ 2)) := by
  let U := S.principalTrial hξ a η
  have hs (k : ℕ) := S.principalTrial_support hξ hK hKU a ha ha₀ η k
  have hUs (k : ℕ) : tsupport (U k) ⊆ Metric.ball y₀ S.r := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := (hs k).2.2 hy
    exact hrect hp
  choose F hF hFS hFR hGreen using fun k => S.exists_greenPair_source hμ
    (u k).2.1 (huS k) (hs k).1 (hs k).2.1 (hUs k) (huR k)
  have hFLp (k : ℕ) : MemLp (F k) 2 μ :=
    (hF k).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFLim : Tendsto (fun k => ‖(hFLp k).toLp (F k)‖) atTop (𝓝 0) := by
    have hSq := S.principalTrial_residual_integral_tendsto hξ hK hKU a ha ha₀ η hrect hN hOrth
    have he (k : ℕ) := S.source_norm_sq hμ (hUs k) (hFLp k) (hFS k) (hFR k)
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr (fun k => ?_)
    change Real.sqrt (∫ y in G9.up, S.density y * ‖S.residual (U k) y‖ ^ 2) = ‖(hFLp k).toLp (F k)‖
    rw [← he k, Real.sqrt_sq (norm_nonneg _)]
  constructor
  · let W := 𝒜.H μ →L[ℂ] ℂ
    let : NormedAddCommGroup W := inferInstanceAs (NormedAddCommGroup (↥(𝒜.H μ) →L[ℂ] ℂ))
    let w (k : ℕ) : W := (hc.Bt (traceLiftJets 𝒜 μ Γ (u k))).comp (𝒜.H μ).subtypeL
    change Tendsto w atTop (𝓝 (0 : W))
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbound := tendsto_const_nhds.mul hFLim (a := ‖KH 𝒜 μ‖)
    apply squeeze_zero (fun _ => ContinuousLinearMap.opNorm_nonneg _) _ (by simpa only [mul_zero] using hbound)
    intro k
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
        simpa [y] using he
      rw [show (φ : M → ℂ) (modelChartInverse D y) = 0 from φ.2.2 hbd, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (S.flux_tsupport_subset _ _ h)), zero_mul]
  · have hSource : Tendsto (fun k => (reciprocalFrequency k : ℂ) *
        ∫ x, F k x * (v k : M → ℂ) x ∂μ) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hb : Tendsto (fun k => ‖(hFLp k).toLp (F k)‖ * (‖valLp (m := m) μ‖ * C))
          atTop (𝓝 0) := by simpa using hFLim.mul tendsto_const_nhds
      apply squeeze_zero (fun _ => norm_nonneg _) _ hb
      intro k
      have hh := (reciprocalFrequency_pos k).le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
      calc
        _ ≤ reciprocalFrequency k * (‖(hFLp k).toLp (F k)‖ *
            ‖valLp (m := m) μ‖ * ‖traceLiftJets 𝒜 μ Γ (v k)‖) :=
          mul_le_mul_of_nonneg_left (integral_source_mul_lift_le 𝒜 (v k) (hFLp k)) hh
        _ = ‖(hFLp k).toLp (F k)‖ * (‖valLp (m := m) μ‖ *
            (reciprocalFrequency k * ‖traceLiftJets 𝒜 μ Γ (v k)‖)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC k)
          (ContinuousLinearMap.opNorm_nonneg _)) (norm_nonneg _)
    have hcon := S.tendsto_principalTrial_conormal hξ hK hKU a ha ha₀ η hN hOrth
      (fun k => v k) hv
    convert hSource.add hcon using 1
    · funext k
      rw [hGreen k (v k) (v k).2.1]
      ring
    · simp

end LocalCalderon.GlobalN1
