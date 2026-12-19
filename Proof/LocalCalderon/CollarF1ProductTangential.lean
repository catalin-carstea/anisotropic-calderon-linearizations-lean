module

public import Proof.LocalCalderon.CollarF1ProductMetric
public import Proof.LocalCalderon.CollarF1RadialIdentity
import Mathlib

/-! The product coefficient whose flux of the distance is exactly tangent. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

def dxGrad (g : MetricField n) (F : P n → ℝ) (p : P n) : Fin n → ℝ :=
  gradVec g (fun x => F (x, p.2)) p.1

def dyGrad (g : MetricField n) (F : P n → ℝ) (p : P n) : Fin n → ℝ :=
  gradVec g (fun y => F (p.1, y)) p.2

def tangentialAlpha (g₂ : MetricField n) (l : P n → ℝ) (p : P n) : ℝ :=
  gInner g₂ p.2 (dyGrad g₂ l p) (dyGrad g₂ l p)

def tangentialA (g₁ g₂ : MetricField n) (l : P n → ℝ)
    (z : E (n + n)) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  let p := (PU.pe n).symm z
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (tangentialAlpha g₂ l p • (g₁ p.1)⁻¹) 0 0 (-(g₂ p.2)⁻¹))

theorem d1_comp_pe_symm_real_slice {F : P n → ℝ} {p : P n}
    (hf : DifferentiableAt ℝ F p) (a : Fin n ⊕ Fin n) :
    d1 (F ∘ (PU.pe n).symm) (finSumFinEquiv a) (PU.pe n p) =
      match a with
      | Sum.inl i => d1 (fun x => F (x,p.2)) i p.1
      | Sum.inr i => d1 (fun y => F (p.1,y)) i p.2 := by
  rw [d1_comp_pe_symm_real hf]
  rcases p with ⟨x, y⟩
  cases a
  · have h := (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)).fderiv
    change fderiv ℝ F (x, y) (axis _, 0) = d1 (fun w => F (w,y)) _ x
    unfold d1
    rw [show (fun w => F (w,y)) = F ∘ (fun w => (w,y)) from rfl, h]
    rfl
  · have h := (hf.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv
    change fderiv ℝ F (x, y) (0, axis _) = d1 (fun w => F (x,w)) _ y
    unfold d1
    rw [show (fun w => F (x,w)) = F ∘ (fun w => (x,w)) from rfl, h]
    rfl

theorem tangentialA_entries (g₁ g₂ : MetricField n) (l : P n → ℝ) (p : P n)
    (i j : Fin n ⊕ Fin n) :
    tangentialA g₁ g₂ l (PU.pe n p) (finSumFinEquiv i) (finSumFinEquiv j) =
      Matrix.fromBlocks (tangentialAlpha g₂ l p • (g₁ p.1)⁻¹) 0 0 (-(g₂ p.2)⁻¹) i j := by
  simp only [tangentialA, ContinuousLinearEquiv.symm_apply_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]

theorem tangentialA_energyFlux (g₁ g₂ : MetricField n) (l : P n → ℝ) {F : P n → ℝ}
    {p : P n} (hf : DifferentiableAt ℝ F p) (a : Fin n ⊕ Fin n) :
    energyFlux (tangentialA g₁ g₂ l) (F ∘ (PU.pe n).symm) (PU.pe n p) (finSumFinEquiv a) =
      match a with
      | Sum.inl i => tangentialAlpha g₂ l p * dxGrad g₁ F p i
      | Sum.inr i => -dyGrad g₂ F p i := by
  unfold energyFlux
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases a <;> simp only [tangentialA_entries, d1_comp_pe_symm_real_slice hf,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.neg_apply,
    Matrix.zero_apply, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    dxGrad, dyGrad, gradVec, mul_assoc, ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]

theorem tangentialA_exact (g₁ g₂ : MetricField n) {l : P n → ℝ} {p : P n}
    (hl : DifferentiableAt ℝ l p) (hg₁ : (g₁ p.1).PosDef) (hg₂ : (g₂ p.2).PosDef)
    (heik : gInner g₁ p.1 (dxGrad g₁ l p) (dxGrad g₁ l p) = 1) :
    coordDot (fun i => d1 (l ∘ (PU.pe n).symm) i (PU.pe n p))
      (energyFlux (tangentialA g₁ g₂ l) (l ∘ (PU.pe n).symm) (PU.pe n p)) = 0 := by
  unfold coordDot
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [tangentialA_energyFlux g₁ g₂ l hl, d1_comp_pe_symm_real_slice hl,
    mul_left_comm (d1 _ _ _) (tangentialAlpha g₂ l p), ← Finset.mul_sum,
    mul_neg, Finset.sum_neg_distrib]
  change tangentialAlpha g₂ l p *
      coordDot (fun i => d1 (fun x => l (x,p.2)) i p.1) (dxGrad g₁ l p) -
      coordDot (fun i => d1 (fun y => l (p.1,y)) i p.2) (dyGrad g₂ l p) = 0
  change tangentialAlpha g₂ l p *
      coordDot (fun i => d1 (fun x => l (x,p.2)) i p.1) (gradVec g₁ (fun x => l (x,p.2)) p.1) -
      coordDot (fun i => d1 (fun y => l (p.1,y)) i p.2) (gradVec g₂ (fun y => l (p.1,y)) p.2) = 0
  rw [cotangent_grad_eq_inner hg₁, cotangent_grad_eq_inner hg₂]
  change tangentialAlpha g₂ l p * gInner g₁ p.1 (dxGrad g₁ l p) (dxGrad g₁ l p) -
    tangentialAlpha g₂ l p = 0
  rw [heik, mul_one, sub_self]

end LocalCalderon.Thm21.Geom.Energy
