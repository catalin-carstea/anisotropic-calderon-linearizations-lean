module

public import Proof.LocalCalderon.CarlemanComplex
import Mathlib

/-! Pointwise algebra for the cutoff commutator in the local unique continuation step. -/

@[expose] public section

noncomputable section
open Finset

namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- Coefficient of `∂ₖ u` in the commutator of `div(a∇·)` with a cutoff. -/
def alphaC (a : Fin d → Fin d → ℝ) (χ1 : Fin d → ℝ) (k : Fin d) : ℝ :=
  ∑ i, (a i k + a k i) * χ1 i

/-- Coefficient of `u` in the commutator of the nondivergence operator with a cutoff. -/
def gammaC (a : Fin d → Fin d → ℝ) (b : Fin d → ℂ) (χ1 : Fin d → ℝ)
    (χ2 : Fin d → Fin d → ℝ) : ℂ :=
  ∑ i, ∑ k, (a i k : ℂ) * (χ2 i k : ℂ) - ∑ k, b k * (χ1 k : ℂ)

theorem algebra_P (a : Fin d → Fin d → ℝ) (β : Fin d → ℝ) (b : Fin d → ℂ) (c u : ℂ)
    (χ : ℝ) (χ1 : Fin d → ℝ) (χ2 : Fin d → Fin d → ℝ) (h : Fin d → ℂ)
    (g : Fin d → Fin d → ℂ)
    (hE : -(∑ i, ∑ k, (a i k : ℂ) * g i k) + ∑ i, b i * h i + c * u = 0) :
    (∑ i, ∑ k, (a i k : ℂ) * (((χ : ℂ) * g i k + (χ1 i : ℂ) * h k) +
        ((χ1 k : ℂ) * h i + (χ2 i k : ℂ) * u)) +
      ∑ k, (β k : ℂ) * ((χ : ℂ) * h k + (χ1 k : ℂ) * u)) =
    (∑ k, (b k + (β k : ℂ)) * ((χ : ℂ) * h k + (χ1 k : ℂ) * u) + c * ((χ : ℂ) * u)) +
      ((∑ k, (alphaC a χ1 k : ℂ) * h k) + gammaC a b χ1 χ2 * u) := by
  have e1 : ∑ i, ∑ k, (a i k : ℂ) * ((χ1 i : ℂ) * h k + (χ1 k : ℂ) * h i) =
      ∑ k, (alphaC a χ1 k : ℂ) * h k := by
    simp only [mul_add, sum_add_distrib]
    rw [sum_comm (f := fun i k => (a i k : ℂ) * ((χ1 i : ℂ) * h k))]
    simp only [alphaC, push_cast, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    ring
  have e2 : ∑ i, ∑ k, (a i k : ℂ) * ((χ : ℂ) * g i k + (χ1 i : ℂ) * h k + ((χ1 k : ℂ) * h i + (χ2 i k : ℂ) * u))
      = (χ : ℂ) * ∑ i, ∑ k, (a i k : ℂ) * g i k +
        ((∑ i, ∑ k, (a i k : ℂ) * ((χ1 i : ℂ) * h k + (χ1 k : ℂ) * h i)) +
         (∑ i, ∑ k, (a i k : ℂ) * (χ2 i k : ℂ)) * u) := by
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring
  have e3 : ∑ k, (b k + (β k : ℂ)) * ((χ : ℂ) * h k + (χ1 k : ℂ) * u) =
      (χ : ℂ) * ∑ k, b k * h k + (∑ k, b k * (χ1 k : ℂ)) * u +
        ∑ k, (β k : ℂ) * ((χ : ℂ) * h k + (χ1 k : ℂ) * u) := by
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [e2, e1, e3]
  simp only [gammaC]
  have hS : ∑ i, ∑ k, (a i k : ℂ) * g i k = ∑ i, b i * h i + c * u := by
    linear_combination (-1 : ℂ) * hE
  rw [hS]
  ring

end LocalCalderon.Carleman
