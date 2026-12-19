module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalCapTensor
public import Proof.LocalCalderon.GlobalCapTensorL2
import Mathlib

/-! # T4: `exists_capTensor` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open scoped ContDiff Manifold

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- T4. Extension of `k` by zero (pushforward along `emb`). -/
theorem exists_capTensor : exists_capTensorStmt n M := by
  intro _ _ _ _ _ _ Γ c k hk
  exact Cap.exists_capTensor_aux c hk

end LocalCalderon.Global
