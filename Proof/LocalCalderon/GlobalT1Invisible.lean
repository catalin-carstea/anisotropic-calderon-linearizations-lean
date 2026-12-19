module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! # T3 `invisible_of_weakGauge`: sufficiency in Theorem 1.3 (TeX 2159–2170)

`invisible_of_weakGauge_of` derives sufficiency from the variation split T1
(`variation_splitStmt`) and the orthogonality T2 (`harmonic_orthStmt`, proved in
`GlobalT1Orth.lean`). Once T1 is proved, `invisible_of_weakGauge := invisible_of_weakGauge_of
variation_split harmonic_orth`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

section Stmt

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- T3 from T1 and T2: a weak gauge field makes `k` invisible. -/
theorem invisible_of_weakGauge_of (h1 : variation_splitStmt n M) (h2 : harmonic_orthStmt n M) :
    invisible_of_weakGaugeStmt n M := by
  intro _ _ _ _ _ _ hn g μ hμ Γ hΓ k hk h
  obtain ⟨X, hX⟩ := h
  intro u v hu hv
  obtain ⟨w, w', Dw, Dw', hw, hw', hsplit⟩ :=
    h1 hn hμ hΓ hk hX hu.1 hv.1 hu.2.1 hv.2.1
  have e1 : ∫ x, dPair g Dw v x ∂μ = 0 := h2 hμ hv hw
  have e2 : ∫ x, dPair g Dw' u x ∂μ = 0 := h2 hμ hu hw'
  rw [e1, e2] at hsplit
  simpa using hsplit

end Stmt

end LocalCalderon.Global
