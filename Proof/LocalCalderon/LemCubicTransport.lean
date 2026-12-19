module

public import Proof.LocalCalderon.LemCubicSymbol
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom

variable {n : ℕ}

/-- Transform one vector index by A and three derivative indices by B. -/
def cubicTransport (A B : Fin n → Fin n → ℂ)
    (T : Fin n → Fin n → Fin n → Fin n → ℂ) :
    Fin n → Fin n → Fin n → Fin n → ℂ :=
  fun k i a b => ∑ p, ∑ q, ∑ r, ∑ s, A k p * B q i * B r a * B s b * T p q r s

/-- Tensor transport preserves symmetry in all derivative indices. -/
theorem cubicTransport_symmetric (A B : Fin n → Fin n → ℂ)
    (T : cubicSymmetric n) : cubicTransport A B T ∈ cubicSymmetric n := by
  intro k i a b
  constructor
  · simp only [cubicTransport]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    rw [(T.property p r q s).1]
    ring
  · simp only [cubicTransport]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro s hs
    rw [(T.property p q s r).2]
    ring

end LocalCalderon.Thm21.Geom
