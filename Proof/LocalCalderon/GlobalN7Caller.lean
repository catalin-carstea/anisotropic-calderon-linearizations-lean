module

public import Proof.LocalCalderon.GlobalN7MatchBoundary
import Proof.LocalCalderon.GlobalN4Caller
import Proof.LocalCalderon.GlobalG10

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

variable [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N]

/-- Nonlinear §7 with the boundary extension supplied by the mixed boundary jet theorem. -/
theorem nonlinear_of_smooth_match_boundary
    (hI : Thm21.Thm21I n)
    (hN1 : boundary_determinationStmt n M N) (hN2 : exists_preEnlargedStmt n M N)
    (hN6 : contact_balanced_dataStmt n M N) (hN10 : gauges_of_matchStmt n M N) :
    ∀ (_hn : 3 ≤ n) (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
      (_hμ : MetricVolume g μ) (_hν : MetricVolume g' ν)
      (Γ : Set M) (Δ : Set N) (_hΓ : Patch n Γ) (_hΔ : Patch n Δ)
      (ι : M → N) (_hι : PatchMap n Γ Δ ι)
      (A : Form n M) (A' : Form n N) (_hA : SmoothForm A) (_hA' : SmoothForm A')
      (q : M → ℂ) (q' : N → ℂ)
      (_hq : ContMDiff J Cc ∞ q) (_hq' : ContMDiff J Cc ∞ q'),
      DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q' :=
  nonlinear_of_maximal_match hI hN1 hN2 hN6 match_boundary_smooth hN10

end LocalCalderon.Global

#print axioms LocalCalderon.Global.mixedDividedResponseJets
#print axioms LocalCalderon.Global.match_boundary_smooth
#print axioms LocalCalderon.Global.nonlinear_of_smooth_match_boundary
