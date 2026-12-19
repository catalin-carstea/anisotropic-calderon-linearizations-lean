module

public import Proof.LocalCalderon.GlobalN1Bulk

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter FinAtlas
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.ElectricCap
open scoped ContDiff Manifold Topology ENNReal

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

theorem traceLift_greenPair_eq_Bt (𝒜 : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} [IsFiniteMeasure μ]
    {A : Form (m + 1) M} {q : M → ℂ} {Λ Q : ℝ}
    (hc : 𝒜.Coeffs g μ A q Λ Q) {Γ : Set M} (u v : traceLifts (m := m) Γ) :
    greenPair g μ A q u (dform (u : M → ℂ)) v =
      hc.Bt (traceLiftJets 𝒜 μ Γ u) (traceLiftJets 𝒜 μ Γ v) := by
  rw [𝒜.greenPair_eq g, hc.Bt_apply]
  exact integral_congr_ae (((MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) u.2.1)).and
    (MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) v.2.1))).mono fun x hx =>
    congrArg₂ (𝒜.Epw g A q x) hx.1.symm hx.2.symm)

private theorem scaled_traceLiftJets_norm (𝒜 : FinAtlas (m + 1) M)
    (μ : Measure M) [IsFiniteMeasure μ] {Γ : Set M} (u : traceLifts (m := m) Γ)
    {h : ℝ} (hh : 0 < h) (r : ℕ) :
    h ^ (r + 1) * ‖traceLiftJets 𝒜 μ Γ (((h : ℂ) ^ r)⁻¹ • u)‖ =
      h * ‖traceLiftJets 𝒜 μ Γ u‖ := by
  rw [map_smul, norm_smul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem tendsto_higher_scaled_greenPair_difference
    (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {μ : Measure M} {ν : Measure N} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (hA : SmoothForm A) (hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ}
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q)
    (hq' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q')
    (hqBound : MemLp q ⊤ μ) (hqBound' : MemLp q' ⊤ ν)
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q')
    (𝒜 : FinAtlas (m + 1) M) (ℬ : FinAtlas (m + 1) N) {Λ Λ' : ℝ}
    (hc : 𝒜.Coeffs g μ A q Λ (eLpNorm q ⊤ μ).toReal)
    (hc' : ℬ.Coeffs g' ν (-A') q' Λ' (eLpNorm q' ⊤ ν).toReal)
    (vp vm : ℕ → matchedLifts (m := m) Γ Δ ι) (r : ℕ) (C : ℝ)
    (hpL : ∀ k, reciprocalFrequency k * ‖traceLiftJets 𝒜 μ Γ (vp k).1.1‖ ≤ C)
    (hpR : ∀ k, reciprocalFrequency k * ‖traceLiftJets ℬ ν Δ (vp k).1.2‖ ≤ C)
    (hmL : ∀ k, reciprocalFrequency k * ‖traceLiftJets 𝒜 μ Γ (vm k).1.1‖ ≤ C)
    (hmR : ∀ k, reciprocalFrequency k * ‖traceLiftJets ℬ ν Δ (vm k).1.2‖ ≤ C)
    (hrp : Tendsto (fun k => ((reciprocalFrequency k : ℂ) ^ r)⁻¹ • (hc.Bt (traceLiftJets 𝒜 μ Γ (vp k).1.1)).comp
      (𝒜.H μ).subtypeL) atTop (𝓝 0))
    (hrm : Tendsto (fun k => ((reciprocalFrequency k : ℂ) ^ r)⁻¹ • (hc'.Bt (traceLiftJets ℬ ν Δ (vm k).1.2)).comp
      (ℬ.H ν).subtypeL) atTop (𝓝 0)) :
    Tendsto (fun k => ((reciprocalFrequency k : ℂ) / (reciprocalFrequency k : ℂ) ^ r) *
      (greenPair g μ A q (vp k).1.1 (dform ((vp k).1.1 : M → ℂ)) (vm k).1.1 -
       greenPair g' ν (-A') q' (vm k).1.2 (dform ((vm k).1.2 : N → ℂ)) (vp k).1.2))
      atTop (𝓝 0) := by
  let a (k : ℕ) := ((reciprocalFrequency k : ℂ) ^ r)⁻¹
  let p (k : ℕ) := a k • vp k
  let s (k : ℕ) := a k • vm k
  let h (k : ℕ) := reciprocalFrequency k ^ (r + 1)
  have hp (k) : (p k).1.1 = a k • (vp k).1.1 := rfl
  have hp' (k) : (p k).1.2 = a k • (vp k).1.2 := rfl
  have hs (k) : (s k).1.1 = a k • (vm k).1.1 := rfl
  have hs' (k) : (s k).1.2 = a k • (vm k).1.2 := rfl
  have hres (k) :
      (hc.Bt (traceLiftJets 𝒜 μ Γ (p k).1.1)).comp (𝒜.H μ).subtypeL =
      a k • (hc.Bt (traceLiftJets 𝒜 μ Γ (vp k).1.1)).comp (𝒜.H μ).subtypeL := by
    rw [hp, map_smul, map_smul, ContinuousLinearMap.smul_comp]
  have hres' (k) :
      (hc'.Bt (traceLiftJets ℬ ν Δ (s k).1.2)).comp (ℬ.H ν).subtypeL =
      a k • (hc'.Bt (traceLiftJets ℬ ν Δ (vm k).1.2)).comp (ℬ.H ν).subtypeL := by
    rw [hs', map_smul, map_smul, ContinuousLinearMap.smul_comp]
  have hl := tendsto_scaled_greenPair_difference hn hμ hν hΓ hΔ hι hA hA'
    hq hq' hqBound hqBound' hD 𝒜 ℬ hc hc' p s h
    (fun k => pow_nonneg (reciprocalFrequency_pos k).le _)
    (fun k => pow_le_one₀ (reciprocalFrequency_pos k).le (reciprocalFrequency_le_one k)) C
    (fun k => by simpa only [hp, h, a, scaled_traceLiftJets_norm _ _ _ (reciprocalFrequency_pos k)] using hpL k)
    (fun k => by simpa only [hp', h, a, scaled_traceLiftJets_norm _ _ _ (reciprocalFrequency_pos k)] using hpR k)
    (fun k => by simpa only [hs, h, a, scaled_traceLiftJets_norm _ _ _ (reciprocalFrequency_pos k)] using hmL k)
    (fun k => by simpa only [hs', h, a, scaled_traceLiftJets_norm _ _ _ (reciprocalFrequency_pos k)] using hmR k)
    (hrp.congr (fun k => (hres k).symm)) (hrm.congr (fun k => (hres' k).symm))
  refine hl.congr (fun k => ?_)
  simp only [traceLift_greenPair_eq_Bt 𝒜 hc, traceLift_greenPair_eq_Bt ℬ hc', hp, hp', hs, hs',
    map_smul, _root_.smul_apply, smul_eq_mul]
  have hne : (reciprocalFrequency k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (reciprocalFrequency_pos k).ne'
  simp only [h, a, pow_succ]
  field_simp
  push_cast
  ring

end LocalCalderon.GlobalN1
