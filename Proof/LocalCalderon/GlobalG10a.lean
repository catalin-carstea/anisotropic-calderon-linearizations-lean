module

public import Proof.LocalCalderon.GlobalG10aEnergy
import Mathlib

/-! # G10a: the Dirichlet Laplacian is injective (for nonempty boundary) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

theorem dirichletInjective_laplace : dirichletInjective_laplaceStmt n M := by
  intro _ _ _ _ _ _ g μ hμ hb u Du hw
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have hD := G10a.Du_zero hμ (SmoothDens.smoothDensity g hμ) hw
  exact G10a.ae_zero_of_Du_zero hμ hb hw.1 hD

end LocalCalderon.Global
