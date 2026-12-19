module

public import MathlibOnly.Statements
import MathlibOnly.Equivalence
import Solution

public section
namespace LocalCalderon.MathlibOnly

open MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

/-- Theorem 1.1 with a Mathlib-only statement. -/
theorem nonlinear : nonlinearStatement (n := n) (M := M) (N := N) := by
  intro hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq'
  rw [dataInclusion_iff]
  exact LocalCalderon.nonlinear hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq'

/-- Theorem 1.3 with a Mathlib-only statement. -/
theorem metricKernel : metricKernelStatement (n := n) (M := M) := by
  intro hn g μ hμ Γ hΓ k hk
  rw [weakGauge_iff]
  exact LocalCalderon.metricKernel hn g μ hμ Γ hΓ k hk

/-- Theorem 1.5 with a Mathlib-only statement. -/
theorem productDensity : productDensityStatement (n := n) (M := M) := by
  intro hn g μ hμ Γ hΓ A₁ A₂ h₁ h₂ q₁ q₂ hq₁ hq₂ f hf h
  exact LocalCalderon.productDensity hn g μ hμ Γ hΓ A₁ A₂ h₁ h₂ q₁ q₂ hq₁ hq₂ f hf
    (productAnnihilator_iff.mp h)

end LocalCalderon.MathlibOnly
