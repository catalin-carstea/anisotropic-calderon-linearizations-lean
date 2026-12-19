module

public import Proof.LocalCalderon.GlobalT1Invisible
public import Proof.LocalCalderon.GlobalT1Split
public import Proof.LocalCalderon.GlobalT1Orth
import Mathlib

/-! # T3 `invisible_of_weakGauge` (integration)

Combines T1 `variation_split` (GlobalT1Split, t1-form) and T2 `harmonic_orth` (GlobalT1Orth)
through `invisible_of_weakGauge_of` (GlobalT1Invisible). -/

@[expose] public section

namespace LocalCalderon.Global

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

theorem invisible_of_weakGauge : invisible_of_weakGaugeStmt n M :=
  invisible_of_weakGauge_of n M (variation_split n M) (harmonic_orth n M)

end LocalCalderon.Global
