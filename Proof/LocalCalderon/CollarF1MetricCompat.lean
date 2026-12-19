module

public import Proof.LocalCalderon.CollarF1CovDiv
import Proof.LocalCalderon.CollarCurvCalc
import Proof.LocalCalderon.CollarCurvInv
import Mathlib

/-! Metric compatibility for the contravariant metric in the energy identities. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

private theorem metric_compat_entries {g : MetricField n} {x : E n}
    (hdet : (g x).det ≠ 0) (hsym : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (a p q : Fin n) :
    d1 (fun z => g z p q) a x =
      ∑ l, (christoffel g x l a p * g x l q + g x p l * christoffel g x l a q) := by
  have h := D1.cc_metric_compat g x hdet hsym (axis a) (axis p) (axis q)
  rw [Finset.sum_add_distrib]
  simpa [D1.ccDG, gIn, gInner, D1.cc_axis_apply, D1.cc_chr_apply, ite_mul, mul_ite,
    Finset.sum_ite_eq', Finset.sum_ite_eq, mul_comm] using h

theorem covD2_inv_zero {g : MetricField n} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : (g x).det ≠ 0)
    (hsym : ∀ᶠ y in nhds x, (g y).transpose = g y) (a i j : Fin n) :
    covD2 g (fun z => (g z)⁻¹) x a i j = 0 := by
  let U := (g x)⁻¹
  let G := g x
  let c := fun l p => christoffel g x l a p
  have hGU (l j : Fin n) : (∑ q, G l q * U q j) = if l = j then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hdet)) l) j
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  have hUG (i l : Fin n) : (∑ p, U i p * G p l) = if i = l then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hdet)) i) l
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h
  have first : (∑ p, ∑ q, U i p * (∑ l, c l p * G l q) * U q j) =
      ∑ p, c j p * U i p := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hGU, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact mul_comm _ _
  have second : (∑ p, ∑ q, U i p * (∑ l, G p l * c l q) * U q j) =
      ∑ q, c i q * U q j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hUG, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold covD2
  rw [D1.d1_inv_entry hg hdet]
  simp only [metric_compat_entries hdet hsym a, Finset.sum_add_distrib, mul_add, add_mul]
  change -((∑ p, ∑ q, U i p * (∑ l, c l p * G l q) * U q j) +
    (∑ p, ∑ q, U i p * (∑ l, G p l * c l q) * U q j)) +
      ((∑ l, c i l * U l j) + ∑ l, c j l * U i l) = 0
  rw [first, second]
  ring

theorem covDiv_gradVec {g : MetricField n} {u : E n → ℝ} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : 0 < (g x).det)
    (hsym : ∀ᶠ y in nhds x, (g y).transpose = g y) (hu : ContDiffAt ℝ 2 u x) :
    covDiv g (gradVec g u) x = lap g u x := by
  have hdiff : ∀ i, DifferentiableAt ℝ (fun z => gradVec g u z i) x :=
    energyFlux_diff (fun i j => D1.differentiableAt_inv_entry hg hdet.ne' i j) hu
  have hV :
      (fun y i => Jg g y * gradVec g u y i) = energyFlux (Dg g) u := by
    funext y i
    exact (energyFlux_Jg_mul (g := g) (A := fun z => (g z)⁻¹) (u := u) y i).symm
  have h := (coordDiv_Jg_mul hg hdet hsym hdiff).symm
  rw [hV, coordDiv_Dg_grad hg hdet hsym.self_of_nhds hu] at h
  exact mul_left_cancel₀ (Real.sqrt_pos.mpr hdet).ne' h

end LocalCalderon.Thm21.Geom.Energy
