module

public import Proof.LocalCalderon.GlobalElectricCapPair

public section

namespace LocalCalderon.Global.ElectricCap

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- The frozen E3 caller. -/
theorem cap_pairing : capPairStmt n M := capPair n M

#print axioms cap_pairing

end LocalCalderon.Global.ElectricCap
