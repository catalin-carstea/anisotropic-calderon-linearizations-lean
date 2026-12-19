module

public import Proof.LocalCalderon.GlobalT11Contact
import Proof.LocalCalderon.GlobalT12MetricCaller

public section
namespace LocalCalderon.Global
open Set MeasureTheory
open scoped Manifold ContDiff

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The metric kernel identification with the harmonic contact extension discharged. -/
theorem metricKernel_of_harmonic_contact
    (hn : 3 ≤ n) (g : Metric n M) (μ : Measure M) (hμ : MetricVolume g μ)
    (Γ : Set M) (hΓ : Patch n Γ) (k : Tensor n M) (hk : SymmetricL2 k) :
    Invisible g μ Γ k ↔ WeakGauge g Γ k :=
  metricKernel_of_contact contact_harmonic_data hn g μ hμ Γ hΓ k hk

end LocalCalderon.Global

#print axioms LocalCalderon.Global.metricKernel_of_harmonic_contact
