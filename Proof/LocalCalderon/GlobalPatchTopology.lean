module

public import Proof.LocalCalderon.GlobalDefs
import TauCeti.Geometry.Manifold.Boundary.Interior
import Mathlib

/-! # G4 : the interior of a connected manifold with boundary is connected -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

theorem isConnected_interior : isConnected_interiorStmt n M := by
  intro _ _ _ _ _ _
  exact ⟨(𝓡∂ n).dense_interior_of_finiteDimensional.nonempty,
    (𝓡∂ n).isPreconnected_interior_of_finiteDimensional⟩

end LocalCalderon.Global
