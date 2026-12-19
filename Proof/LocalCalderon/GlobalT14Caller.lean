module

public import Proof.LocalCalderon.GlobalT14ObservedTrace
public import Proof.LocalCalderon.GlobalMetricCapPullback
import Proof.LocalCalderon.GlobalT10Field

public section
namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Kernel identification from the harmonic contact and tangent regularity inputs,
using the proved upgrade to the full observation patch. -/
theorem metricKernel_of_observed_trace
    (hT11 : contact_harmonic_dataStmt n M) (hT12 : field_H1_tangentStmt n M) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
      (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
      (k : Tensor n M) (_hk : SymmetricL2 k), Invisible g μ Γ k ↔ WeakGauge g Γ k :=
  metricKernel_of_fullExterior_cap (fun hn => maximal_field hn) hT11 hT12 (field_vanish_patch n M)

end LocalCalderon.Global
