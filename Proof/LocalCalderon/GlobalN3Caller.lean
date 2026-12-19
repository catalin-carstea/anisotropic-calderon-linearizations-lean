module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN3CapAgreement
import Proof.LocalCalderon.GlobalCases

public section

namespace LocalCalderon.Global
open MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

/-- The nonlinear §7 caller with the common-cap Green agreement supplied by N3. -/
theorem nonlinear_of_cap_agreement
    (hI : Thm21.Thm21I n)
    (hN1 : boundary_determinationStmt n M N) (hN2 : exists_preEnlargedStmt n M N)
    (hN4 : exists_maximalMatchStmt n M N) (hN6 : contact_balanced_dataStmt n M N)
    (hN7 : match_boundary_smoothStmt n M N) (hN10 : gauges_of_matchStmt n M N) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
      (_hμ : MetricVolume g μ) (_hν : MetricVolume g' ν)
      (Γ : Set M) (Δ : Set N) (_hΓ : Patch n Γ) (_hΔ : Patch n Δ)
      (ι : M → N) (_hι : PatchMap n Γ Δ ι)
      (A : Form n M) (A' : Form n N) (_hA : SmoothForm A) (_hA' : SmoothForm A')
      (q : M → ℂ) (q' : N → ℂ)
      (_hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (_hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q'),
      DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q' :=
  nonlinear_of_local_case hI hN1 hN2 capGreenAgreement hN4 hN6 hN7 hN10

end LocalCalderon.Global

#print axioms LocalCalderon.Global.nonlinear_of_cap_agreement
