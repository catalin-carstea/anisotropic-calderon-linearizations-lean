module

public import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.ENodeE6Alg
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # N10: recover the coefficients of a density operator from its action -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Matrix LocalCalderon.Thm21
open scoped ContDiff

variable {n : ℕ}

/-- Left and right multiplication of a differential operator by scalar functions. -/
def weightedOp (L : Op n) (a b : E n → ℂ) : Op n where
  a x i j := b x * a x * L.a x i j
  b x j := b x * (a x * L.b x j - ∑ i, (L.a x i j + L.a x j i) * d1 a i x)
  c x := b x * L.app a x

/-- When the principal coefficients are symmetric, polynomial tests determine all three
coefficients from the value of the differential operator at a point. -/
theorem coefficients_eq_of_app_eq {L₁ L₂ : Op n} {x : E n}
    (hs₁ : ∀ i j, L₁.a x i j = L₁.a x j i) (hs₂ : ∀ i j, L₂.a x i j = L₂.a x j i)
    (h : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → L₁.app u x = L₂.app u x) :
    L₁.a x = L₂.a x ∧ L₁.b x = L₂.b x ∧ L₁.c x = L₂.c x := by
  have hp₀ := h (fun _ => 1) contDiff_const
  rw [Geom.ENodeE6.app_one, Geom.ENodeE6.app_one] at hp₀
  have hp₁ (i : Fin n) : L₁.b x i = L₂.b x i := by
    have hh := h (Geom.ENodeE6.lin i) (Geom.ENodeE6.contDiff_lin i)
    rw [Geom.ENodeE6.app_lin, Geom.ENodeE6.app_lin, hp₀] at hh
    exact add_right_cancel hh
  refine ⟨?_, funext hp₁, hp₀⟩
  ext i j
  have hh := h (Geom.ENodeE6.quad i j) (Geom.ENodeE6.contDiff_quad i j)
  rw [Geom.ENodeE6.app_quad, Geom.ENodeE6.app_quad, hp₀, hp₁ i, hp₁ j, hs₁ j i, hs₂ j i] at hh
  linear_combination (-1 / 2 : ℂ) * hh

/-- Multiplication by a smooth input factor uses the ordinary first and second product rules. -/
theorem weightedOp_app (L : Op n) {a b u : E n → ℂ} {x : E n}
    (ha : ContDiffAt ℝ 2 a x) (hu : ContDiffAt ℝ 2 u x) :
    (weightedOp L a b).app u x = b x * L.app (fun y => a y * u y) x := by
  rw [PU.Op.app_eq_d _ hu, PU.Op.app_eq_d _ (ha.mul hu)]
  simp only [weightedOp]
  rw [PU.Op.app_eq_d _ ha]
  simp_rw [PU.d2_mul ha hu, Geom.ENodeE6.d1_mul (ha.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_mul, mul_add, mul_neg, neg_mul]
  have hswap :
      (∑ i, ∑ j, b x * L.a x i j * d1 a j x * d1 u i x) =
        ∑ i, ∑ j, b x * L.a x j i * d1 a i x * d1 u j x := Finset.sum_comm
  simp_rw [mul_assoc] at hswap ⊢
  rw [hswap]
  ring_nf
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  have h₁ : (∑ i, ∑ j, b x * d1 a j x * d1 u i x * L.a x j i) =
      ∑ i, ∑ j, b x * d1 a i x * d1 u j x * L.a x i j := Finset.sum_comm
  have h₂ : (∑ i, ∑ j, b x * d1 a j x * d1 u i x * L.a x i j) =
      ∑ i, ∑ j, b x * d1 a i x * d1 u j x * L.a x j i := Finset.sum_comm
  simp only [mul_assoc] at h₁ h₂
  rw [h₁, h₂]
  ring

theorem weighted_coefficients {L₁ L₂ : Op n} {a b : E n → ℂ} {x : E n}
    (ha : ContDiffAt ℝ 2 a x)
    (hs₁ : ∀ i j, L₁.a x i j = L₁.a x j i) (hs₂ : ∀ i j, L₂.a x i j = L₂.a x j i)
    (h : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → L₂.app u x = b x * L₁.app (fun y => a y * u y) x) :
    L₂.a x = (weightedOp L₁ a b).a x ∧ L₂.b x = (weightedOp L₁ a b).b x ∧
      L₂.c x = (weightedOp L₁ a b).c x := by
  refine coefficients_eq_of_app_eq hs₂ (fun i j => ?_) fun u hu => ?_
  · simp only [weightedOp, hs₁ i j]
  · exact (h u hu).trans (weightedOp_app L₁ ha (hu.contDiffAt.of_le (by simp))).symm

end LocalCalderon.Global.N10
