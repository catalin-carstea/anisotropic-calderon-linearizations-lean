module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN10RestrictedMatch
import Proof.LocalCalderon.GlobalN10MeasuredGauge
import Proof.LocalCalderon.GlobalN10GaugePatch
import Proof.LocalCalderon.GlobalN0Gauge
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalN2Caller
import Mathlib

/-! # N10: remove the cap and return to the original coefficients -/

public section
namespace LocalCalderon.Global

open Set MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]

theorem gauges_of_match : gauges_of_matchStmt n M N := by
  unfold gauges_of_matchStmt
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q'
    hq hq' hD S Φ a b hm Φ' a' b' hΦ' ha' hb' hs h0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨μ₀, hμ₀⟩ := exists_metricVolume (m + 1) M S.g₀
  obtain ⟨ν₀, hν₀⟩ := exists_metricVolume (m + 1) N S.g₀'
  have hD₀ := dataInclusion_gauge_congr hn hμ hν hΓ hΔ hι hA S.smooth₀.1 hA'
    S.smooth₀.2.1 hq S.smooth₀.2.2.1 hq' S.smooth₀.2.2.2 S.gauge S.gauge' hD hμ₀ hν₀
  obtain ⟨F, c, κ, hc, hκ, hp, hF, hc₀, hκ₀, hN, hG⟩ :=
    N10.restricted_match_gauge hn S hm Φ' hΦ' ha' hb' hs.1 hs.2 h0
  have hGauge := N10.measured_gauge hn hμ₀ hν₀ S.smooth₀.1 S.smooth₀.2.2.1
    S.c₁.patch_Γstar (S.c₁.Γstar_sub.trans S.c₁.Γ₀_sub) hΓ hΔ hι
    F hc hκ hp hG hF hc₀ hκ₀ hN hD₀
  have hLeft : Gauges g S.g₀' Γ ι A S.A₀' q S.q₀' := by
    have hΓ' : Patch (m + 1) (id '' Γ) := by simpa using hΓ
    have hGauge' : Gauges S.g₀ S.g₀' (id '' Γ) ι S.A₀ S.A₀' S.q₀ S.q₀' := by
      simpa using hGauge
    simpa using N10.gauges_compose hn hΓ hΓ' S.gauge hGauge'
  have hInv := N10.gauges_inverse_id hn hΔ S.gauge'
  have hΔ' : Patch (m + 1) (ι '' Γ) := hι.1.image_eq.symm ▸ hΔ
  have hInv' : Gauges S.g₀' g' (ι '' Γ) id S.A₀' A' S.q₀' q' := hι.1.image_eq.symm ▸ hInv
  simpa using N10.gauges_compose hn hΓ hΔ' hLeft hInv'

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [IsManifold (𝓡∂ n) ∞ N] [MeasurableSpace N] [BorelSpace N]

/-- The nonlinear proof through the analytically normalized matching and cap removal. -/
theorem nonlinear_of_global_match
    (hI : Thm21.Thm21I n) (hN1 : boundary_determinationStmt n M N)
    (hN6 : contact_balanced_dataStmt n M N) (hN7 : match_boundary_smoothStmt n M N) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
      (_hμ : MetricVolume g μ) (_hν : MetricVolume g' ν)
      (Γ : Set M) (Δ : Set N) (_hΓ : Patch n Γ) (_hΔ : Patch n Δ)
      (ι : M → N) (_hι : PatchMap n Γ Δ ι)
      (A : Form n M) (A' : Form n N) (_hA : SmoothForm A) (_hA' : SmoothForm A')
      (q : M → ℂ) (q' : N → ℂ)
      (_hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (_hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q'),
      DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q' :=
  nonlinear_of_common_cap hI hN1 hN6 hN7 gauges_of_match

end LocalCalderon.Global
