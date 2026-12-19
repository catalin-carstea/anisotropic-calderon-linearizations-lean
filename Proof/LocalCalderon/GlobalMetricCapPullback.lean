module

public import Proof.LocalCalderon.GlobalAssembly
public import Proof.LocalCalderon.GlobalT13Trace
import Proof.LocalCalderon.CollarF1PrincipalProof
import Proof.LocalCalderon.CollarF1ConjugateCaller
import Proof.LocalCalderon.ENodeCaseIIWeak
import Proof.LocalCalderon.GlobalG11Green
import Proof.LocalCalderon.GlobalCapMetric
import Proof.LocalCalderon.GlobalCapTensorMain
import Proof.LocalCalderon.GlobalG10a
import Proof.LocalCalderon.GlobalT1Final
import Proof.LocalCalderon.GlobalG2

public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The metric caller uses a full cap so the proved trace and field pullback supply T13. -/
theorem metricKernel_of_fullExterior_cap
    (hT10 : maximal_fieldStmt n M) (hT11 : contact_harmonic_dataStmt n M)
    (hT12 : field_H1_tangentStmt n M) (hT14 : field_vanish_patchStmt n M) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
      (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
      (k : Tensor n M) (_hk : SymmetricL2 k), Invisible g μ Γ k ↔ WeakGauge g Γ k :=
  Assembly.metricKernel_of_nodes_with_cap
    (fun {_} c => c.CoversExterior)
    (Thm21.Geom.local_caseII_of_weak_product_energy
      (Thm21.Geom.Energy.weak_product_energy_of_principal Thm21.Geom.Energy.principal_product_energy))
    pullMetric_smoothElliptic (exists_metricVolume n M)
    (dirichletInjective_laplace n M) G11.exists_isGreen patchOp_zero
    Cap.exists_fullExterior (exists_capMetric n M) (invisible_of_weakGauge n M)
    (exists_capTensor n M) hT10 hT11 hT12 Cap.field_pullback_fullExterior hT14

end LocalCalderon.Global
