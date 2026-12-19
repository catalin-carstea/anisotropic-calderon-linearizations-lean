module

public import Proof.LocalCalderon.GlobalT14Caller
import Proof.LocalCalderon.GlobalT12FieldRegularity

public section
namespace LocalCalderon.Global

open Set MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The metric kernel identification from the harmonic contact extension. -/
theorem metricKernel_of_contact (hT11 : contact_harmonic_dataStmt n M) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
      (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
      (k : Tensor n M) (_hk : SymmetricL2 k), Invisible g μ Γ k ↔ WeakGauge g Γ k :=
  metricKernel_of_observed_trace hT11 field_H1_tangent

end LocalCalderon.Global
