module

public import Proof.LocalCalderon.GaugeSufficiency
public import Proof.LocalCalderon.Transport

/-! Integrator file. The sufficiency direction of Theorem 1.1 without premises:
`dataInclusion_of_gauges` (gauge-sufficiency) discharged by `h2traceTransport`
(h2trace-transport). -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

/-- Theorem 1.1, direction (gauges ⇒ inclusion of the Neumann data). -/
theorem dataInclusion_of_gauges' (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q') :
    Gauges g g' Γ ι A A' q q' → DataInclusion g g' μ ν Γ Δ ι A A' q q' :=
  dataInclusion_of_gauges hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq'
    (fun Φ => h2traceTransport Φ)

end LocalCalderon
