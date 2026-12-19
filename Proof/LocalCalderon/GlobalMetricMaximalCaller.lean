module

public import Proof.LocalCalderon.GlobalCases
public import Proof.LocalCalderon.GlobalT10Field
public import Proof.LocalCalderon.ENodeCaseIIWeak

public section
noncomputable section
namespace LocalCalderon.Global
open MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- Integrate the checked local tensor theorem at the maximal field contact. -/
theorem metricKernel_of_maximal_field
    (hEnergy : Thm21.Geom.Trace.WeakProductEnergy n)
    (hT11 : contact_harmonic_dataStmt n M)
    (hT12 : field_H1_tangentStmt n M) (hT13 : field_pullbackStmt n M)
    (hT14 : field_vanish_patchStmt n M) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
      (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
      (k : Tensor n M) (_hk : SymmetricL2 k),
      Invisible g μ Γ k ↔ WeakGauge g Γ k :=
  metricKernel_of_local_case (Thm21.Geom.local_caseII_of_weak_product_energy hEnergy)
    maximal_field hT11 hT12 hT13 hT14

end LocalCalderon.Global

#print axioms LocalCalderon.Global.metricKernel_of_maximal_field
