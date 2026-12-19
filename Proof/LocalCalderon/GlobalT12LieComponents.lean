module

public import Proof.LocalCalderon.Geometry
import Mathlib

/-! # T12: mixed and tangential components of the Lie equation -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Matrix Set
open scoped ContDiff Matrix

variable {n : ℕ} [NeZero n]

/-- The mixed components solve for all normal derivatives from the known derivatives of
the normal component. The same equation retains the already known normal-normal entry. -/
theorem normal_derivative_from_lie
    {G K : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ} {y : E n}
    (hdet : (G y).det ≠ 0)
    (horth : ∀ a ≠ 0, G y 0 a = 0 ∧ G y a 0 = 0)
    (horthD : ∀ i ≠ 0, ∀ a, partialD a (fun x => G x 0 i) y = 0)
    (hLie : ∀ i, K y 0 i = ∑ a,
      (V a y * partialD a (fun z => G z 0 i) y + G y a i * D 0 a y + G y 0 a * D i a y))
    (hSym : ∀ i j, G y i j = G y j i) :
    (fun a => D 0 a y) = (G y)⁻¹ *ᵥ
      (fun i => if i = 0 then G y 0 0 * D 0 0 y else K y 0 i - G y 0 0 * D i 0 y) := by
  let f : Fin n → ℝ := fun a => D 0 a y
  let rhs : Fin n → ℝ := fun i =>
    if i = 0 then G y 0 0 * D 0 0 y else K y 0 i - G y 0 0 * D i 0 y
  change f = (G y)⁻¹ *ᵥ rhs
  have hGf : G y *ᵥ f = rhs := by
    funext i
    by_cases hi : i = 0
    · subst i
      change (∑ a, G y 0 a * D 0 a y) = G y 0 0 * D 0 0 y
      exact Finset.sum_eq_single 0 (fun a _ ha => by rw [(horth a ha).1, zero_mul])
        (fun h => False.elim (h (Finset.mem_univ _)))
    · have hz : (∑ a, G y 0 a * D i a y) = G y 0 0 * D i 0 y :=
        Finset.sum_eq_single 0 (fun a _ ha => by rw [(horth a ha).1, zero_mul])
          (fun h => False.elim (h (Finset.mem_univ _)))
      have hLi := hLie i
      simp only [horthD i hi, mul_zero, zero_add, Finset.sum_add_distrib, hz] at hLi
      change (∑ a, G y i a * D 0 a y) = rhs i
      simp only [rhs, ite_eq_right hi]
      rw [hLi, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun a _ => by rw [hSym i a]
  rw [← hGf, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_ne_zero).2 hdet),
    Matrix.one_mulVec]

omit [NeZero n] in
/-- In the tangential directions the symmetric derivative of the covariant components equals
the tensor variation plus the first-order metric terms. -/
theorem symmetric_covariant_derivative_from_lie
    {G K : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ} {y : E n}
    {i j : Fin n}
    (hLie : K y i j = ∑ a,
      (V a y * partialD a (fun z => G z i j) y + G y a j * D i a y + G y i a * D j a y))
    (hSym : ∀ a b, G y a b = G y b a) :
    (∑ a, (partialD i (fun z => G z j a) y * V a y + G y j a * D i a y)) +
      (∑ a, (partialD j (fun z => G z i a) y * V a y + G y i a * D j a y)) =
        K y i j + ∑ a, (partialD i (fun z => G z j a) y +
          partialD j (fun z => G z i a) y - partialD a (fun z => G z i j) y) * V a y := by
  rw [hLie]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hSym a j]
  ring

end LocalCalderon.Global.T12
