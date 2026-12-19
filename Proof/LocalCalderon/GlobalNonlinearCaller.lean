module

public import Proof.LocalCalderon.GlobalN2Subpatch
import Proof.LocalCalderon.GlobalN2SubpatchCaller
import Proof.LocalCalderon.GlobalN6Contact
import Proof.LocalCalderon.GlobalN7MatchBoundary
import Proof.LocalCalderon.ENodeCaseIWeak
import Proof.LocalCalderon.CollarF1ConjugateCaller
import Proof.LocalCalderon.CollarF1PrincipalProof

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

/-- The nonlinear theorem follows from boundary determination on the cap attachment patch. -/
theorem nonlinear_of_local_boundary
    (hN1 : subpatch_boundary_determinationStmt n M N) (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q') :
    DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q' :=
  nonlinear_of_subpatch_boundary
    (Thm21.Geom.local_caseI_of_weak_product_energy
      (Thm21.Geom.Energy.weak_product_energy_of_principal
        Thm21.Geom.Energy.principal_product_energy))
    hN1 contact_balanced_data match_boundary_smooth hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q'
    hq hq'

end LocalCalderon.Global
