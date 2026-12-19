module

public import Proof.LocalCalderon.GlobalN1Principal
public import Proof.LocalCalderon.GlobalN1HighFrequency
public import Proof.LocalCalderon.GlobalN1E1

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter FinAtlas
open LocalCalderon.Global.ElectricCap
open LocalCalderon.Global.Cap
open scoped ContDiff Manifold Topology ENNReal

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]

theorem AlignedNormalCharts.exists_paired_modelLifts
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {Γ : Set M} {Δ : Set N} {ι : M → N} {x : M}
    (D : AlignedNormalCharts g g' Γ ι x)
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {f₁ f₂ : E (m + 1) → ℂ} (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂)
    (hc₁ : HasCompactSupport f₁) (hc₂ : HasCompactSupport f₂)
    (hs₁ : tsupport f₁ ⊆ splitL (m + 1) ⁻¹' D.L.ambient)
    (hs₂ : tsupport f₂ ⊆ splitL (m + 1) ⁻¹' D.R.ambient)
    (hface : ∀ y : E (m + 1), y 0 = 0 → f₁ y = f₂ y) :
    ∃ v : matchedLifts (m := m) Γ Δ ι,
      tsupport (v.1.1 : M → ℂ) ⊆ D.L.coord.source ∧
      tsupport (v.1.2 : N → ℂ) ⊆ D.R.coord.source ∧
      EqOn f₁ ((v.1.1 : M → ℂ) ∘ modelChartInverse D.L) (modelChartTarget D.L) ∧
      EqOn f₂ ((v.1.2 : N → ℂ) ∘ modelChartInverse D.R) (modelChartTarget D.R) := by
  let e := splitL (m + 1)
  have ht : D.L.coord.target = D.R.coord.target := by
    rw [D.L.target_eq, D.R.target_eq, D.ambient_eq]
  have hs {X : Set (Zt (m + 1) × ℝ)} {f : E (m + 1) → ℂ}
      (h : tsupport f ⊆ e ⁻¹' X) : tsupport (f ∘ e.symm) ⊆ X := by
    intro p hp
    have hp' := h (tsupport_comp_subset_preimage f e.symm.continuous hp)
    change e (e.symm p) ∈ X at hp'
    rwa [e.apply_symm_apply] at hp'
  obtain ⟨u, v, hu, hv, huS, hvS, hur, hvr, huv⟩ :=
    exists_paired_testTraces_of_productCharts D.L D.R hΓ hΔ hι ht D.footprint D.face_eq
      (hf₁.comp e.symm.contDiff) (hf₂.comp e.symm.contDiff)
      (hc₁.comp_homeomorph e.symm.toHomeomorph) (hc₂.comp_homeomorph e.symm.toHomeomorph)
      (hs hs₁) (hs hs₂) (fun z _ => hface (e.symm (z, 0)) (by
        have hz := congrArg Prod.snd (e.apply_symm_apply (z, 0))
        exact hz))
  refine ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩, huS, hvS, ?_, ?_⟩
  · intro y hy
    have h := hur (show e y ∈ D.L.coord.target from hy)
    change u (modelChartInverse D.L y) = f₁ (e.symm (e y)) at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply] using h.symm
  · intro y hy
    have h := hvr (show e y ∈ D.R.coord.target from hy)
    change v (modelChartInverse D.R y) = f₂ (e.symm (e y)) at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_apply] using h.symm

section Comparison

open LocalCalderon.Global

variable [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The corrected solutions impose equality of the limiting scaled Green
pairings of the original matched lifts. Only the forward equation on the
left and the transpose equation on the right need small residuals. -/
theorem tendsto_scaled_greenPair_difference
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
    (vp vm : ℕ → matchedLifts (m := m) Γ Δ ι) (h : ℕ → ℝ)
    (hh : ∀ k, 0 ≤ h k) (hh₁ : ∀ k, h k ≤ 1) (C : ℝ)
    (hpL : ∀ k, h k * ‖traceLiftJets 𝒜 μ Γ (vp k).1.1‖ ≤ C)
    (hpR : ∀ k, h k * ‖traceLiftJets ℬ ν Δ (vp k).1.2‖ ≤ C)
    (hmL : ∀ k, h k * ‖traceLiftJets 𝒜 μ Γ (vm k).1.1‖ ≤ C)
    (hmR : ∀ k, h k * ‖traceLiftJets ℬ ν Δ (vm k).1.2‖ ≤ C)
    (hrp : Tendsto (fun k => (hc.Bt (traceLiftJets 𝒜 μ Γ (vp k).1.1)).comp
      (𝒜.H μ).subtypeL) atTop (𝓝 0))
    (hrm : Tendsto (fun k => (hc'.Bt (traceLiftJets ℬ ν Δ (vm k).1.2)).comp
      (ℬ.H ν).subtypeL) atTop (𝓝 0)) :
    Tendsto (fun k => (h k : ℂ) *
      (greenPair g μ A q (vp k).1.1 (dform ((vp k).1.1 : M → ℂ)) (vm k).1.1 -
       greenPair g' ν (-A') q' (vm k).1.2 (dform ((vm k).1.2 : N → ℂ)) (vp k).1.2))
      atTop (𝓝 0) := by
  let X := Lp (Jet (m + 1)) 2 μ
  let Y := Lp (Jet (m + 1)) 2 ν
  let J₁ := traceLiftJets 𝒜 μ Γ
  let J₂ := traceLiftJets ℬ ν Δ
  let FL := 𝒜.H μ →L[ℂ] ℂ
  let FR := ℬ.H ν →L[ℂ] ℂ
  let : NormedAddCommGroup FL := inferInstanceAs (NormedAddCommGroup (↥(𝒜.H μ) →L[ℂ] ℂ))
  let : NormedAddCommGroup FR := inferInstanceAs (NormedAddCommGroup (↥(ℬ.H ν) →L[ℂ] ℂ))
  let BL : X →L[ℂ] FL := hc.Bt.bilinearComp (ContinuousLinearMap.id ℂ X) (𝒜.H μ).subtypeL
  let BR : Y →L[ℂ] FR := hc'.Bt.bilinearComp (ContinuousLinearMap.id ℂ Y) (ℬ.H ν).subtypeL
  change Tendsto (fun k => BL (J₁ (vp k).1.1)) atTop (𝓝 0) at hrp
  change Tendsto (fun k => BR (J₂ (vm k).1.2)) atTop (𝓝 0) at hrm
  obtain ⟨r₁, P₁, C₁, hC₁, hs₁⟩ :=
    exists_solutionWithTrace_of_compatible_lift 𝒜 hμ hA hqBound hc Γ
  obtain ⟨r₂, P₂, C₂, hC₂, hs₂⟩ :=
    exists_solutionWithTrace_of_compatible_lift ℬ hν (fun p i => (hA' p i).neg) hqBound' hc' Δ
  have hp₀ : Tendsto (fun k => (P₁.comp BL) (J₁ (vp k).1.1)) atTop (𝓝 0) := by
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_def, map_zero] using
      P₁.continuous.continuousAt.tendsto.comp hrp
  have hm₀ : Tendsto (fun k => (P₂.comp BR) (J₂ (vm k).1.2)) atTop (𝓝 0) := by
    simpa only [ContinuousLinearMap.comp_apply, Function.comp_def, map_zero] using
      P₂.continuous.continuousAt.tendsto.comp hrm
  obtain ⟨wp, hwp, hp₁, hp₂⟩ := exists_paired_compatible_sequence (matchedLifts Γ Δ ι)
    J₁ J₂ (P₁.comp BL) (0 : Y →L[ℂ] (Fin 0 → ℂ)) vp hp₀ (by simp)
  obtain ⟨wm, hwm, hm₁, hm₂⟩ := exists_paired_compatible_sequence (matchedLifts Γ Δ ι)
    J₁ J₂ (0 : X →L[ℂ] (Fin 0 → ℂ)) (P₂.comp BR) vm (by simp) hm₀
  choose cL hLc hLj hLs using fun k => hs₁ (wp k).1.1 (hwp k).1
  choose cR hRc hRj hRs using fun k => hs₂ (wm k).1.2 (hwm k).2
  have hwp₀ : Tendsto (fun k => BL (J₁ (wp k).1.1)) atTop (𝓝 0) := by
    have hd : Tendsto (fun k => BL (J₁ (wp k).1.1 - J₁ (vp k).1.1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using BL.continuous.continuousAt.tendsto.comp hp₁
    simpa only [map_sub, sub_add_cancel, add_zero] using hd.add hrp
  have hwm₀ : Tendsto (fun k => BR (J₂ (wm k).1.2)) atTop (𝓝 0) := by
    have hd : Tendsto (fun k => BR (J₂ (wm k).1.2 - J₂ (vm k).1.2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using BR.continuous.continuousAt.tendsto.comp hm₂
    simpa only [map_sub, sub_add_cancel, add_zero] using hd.add hrm
  have hcL : Tendsto (fun k => (cL k : X)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hLc
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hwp₀.norm
  have hcR : Tendsto (fun k => (cR k : Y)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hRc
    simpa only [norm_zero, mul_zero] using tendsto_const_nhds.mul hwm₀.norm
  let zL k := J₁ (wp k).1.1 + (cL k : X)
  let zR k := J₂ (wm k).1.2 + (cR k : Y)
  have hzL : Tendsto (fun k => zL k - J₁ (vp k).1.1) atTop (𝓝 0) := by
    convert hp₁.add hcL using 1
    · funext k
      dsimp [zL]
      abel
    · simp
  have hzR : Tendsto (fun k => zR k - J₂ (vm k).1.2) atTop (𝓝 0) := by
    convert hm₂.add hcR using 1
    · funext k
      dsimp [zR]
      abel
    · simp
  have jet₁ (v : traceLifts (m := m) Γ) : ⇑(J₁ v) =ᵐ[μ] 𝒜.jet v (dform v) :=
    MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) v.2.1)
  have jet₂ (v : traceLifts (m := m) Δ) : ⇑(J₂ v) =ᵐ[ν] ℬ.jet v (dform v) :=
    MemLp.coeFn_toLp (ℬ.memLp_jet (μ := ν) v.2.1)
  have hpair (k : ℕ) : hc.Bt (zL k) (J₁ (wm k).1.1) =
      hc'.Bt (zR k) (J₂ (wp k).1.2) := by
    have e := E1.pair_boundary (m + 1) M N hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A'
      hA hA' q q' hq hq' hD _ _ _ (hLs k) _ _ _ (hRs k) _ _
      (wm k).1.1.2 (wp k).1.2.2 (wm k).2 (wp k).2
    rw [𝒜.greenPair_eq g, ℬ.greenPair_eq g'] at e
    rw [hc.Bt_apply, hc'.Bt_apply]
    exact (integral_congr_ae (((hLj k).and (jet₁ (wm k).1.1)).mono fun x hx =>
      congrArg₂ (𝒜.Epw g A q x) hx.1.symm hx.2)).trans
      (e.trans (integral_congr_ae (((hRj k).and (jet₂ (wp k).1.2)).mono fun x hx =>
        congrArg₂ (ℬ.Epw g' (-A') q' x) hx.1 hx.2.symm)))
  have hEL := tendsto_scaled_bilinear_error hc.Bt (fun k => J₁ (vp k).1.1)
    (fun k => J₁ (vm k).1.1) zL (fun k => J₁ (wm k).1.1) h C hh hh₁ hpL hmL hzL hm₁
  have hER := tendsto_scaled_bilinear_error hc'.Bt (fun k => J₂ (vm k).1.2)
    (fun k => J₂ (vp k).1.2) zR (fun k => J₂ (wp k).1.2) h C hh hh₁ hmR hpR hzR hp₂
  have hgreen {v w : traceLifts (m := m) Γ} :
      greenPair g μ A q v (dform (v : M → ℂ)) w = hc.Bt (J₁ v) (J₁ w) := by
    rw [𝒜.greenPair_eq g, hc.Bt_apply]
    exact integral_congr_ae (((jet₁ v).and (jet₁ w)).mono fun x hx =>
      congrArg₂ (𝒜.Epw g A q x) hx.1.symm hx.2.symm)
  have hgreen' {v w : traceLifts (m := m) Δ} :
      greenPair g' ν (-A') q' v (dform (v : N → ℂ)) w = hc'.Bt (J₂ v) (J₂ w) := by
    rw [ℬ.greenPair_eq g', hc'.Bt_apply]
    exact integral_congr_ae (((jet₂ v).and (jet₂ w)).mono fun x hx =>
      congrArg₂ (ℬ.Epw g' (-A') q' x) hx.1.symm hx.2.symm)
  convert hER.sub hEL using 1
  · funext k
    rw [hgreen, hgreen', hpair k]
    ring
  · simp

end Comparison

end LocalCalderon.GlobalN1
