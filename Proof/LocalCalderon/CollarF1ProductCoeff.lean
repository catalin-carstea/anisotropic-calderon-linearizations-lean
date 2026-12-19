module

public import Proof.LocalCalderon.CollarF1ProductTangential
import Proof.LocalCalderon.CollarF1MetricCompat
import Proof.LocalCalderon.CollarF1BoundaryFlux
import Proof.LocalCalderon.CollarCurvInv
import Proof.LocalCalderon.CollarCurvCalc
import Mathlib

/-! Covariant derivatives of the tangential coefficient on the product. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

private theorem derivative_first_field {f : E n → ℝ} {p : P n}
    (hf : DifferentiableAt ℝ f p.1) (a : Fin n ⊕ Fin n) :
    d1 ((fun q : P n => f q.1) ∘ (PU.pe n).symm) (finSumFinEquiv a) (PU.pe n p) =
      match a with | Sum.inl i => d1 f i p.1 | Sum.inr _ => 0 := by
  have hp : DifferentiableAt ℝ (fun q : P n => f q.1) p := hf.comp p differentiableAt_fst
  rw [d1_comp_pe_symm_real_slice hp]
  cases a <;> simp [d1]

private theorem derivative_second_field {f : E n → ℝ} {p : P n}
    (hf : DifferentiableAt ℝ f p.2) (a : Fin n ⊕ Fin n) :
    d1 ((fun q : P n => f q.2) ∘ (PU.pe n).symm) (finSumFinEquiv a) (PU.pe n p) =
      match a with | Sum.inr i => d1 f i p.2 | Sum.inl _ => 0 := by
  have hp : DifferentiableAt ℝ (fun q : P n => f q.2) p := hf.comp p differentiableAt_snd
  rw [d1_comp_pe_symm_real_slice hp]
  cases a <;> simp [d1]

private theorem differentiableAt_flatten {f : P n → ℝ} {p : P n}
    (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (f ∘ (PU.pe n).symm) (PU.pe n p) := by
  have hf' : DifferentiableAt ℝ f ((PU.pe n).symm (PU.pe n p)) := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  exact hf'.comp _ (PU.pe n).symm.differentiable.differentiableAt

theorem d1_tangentialA (g₁ g₂ : MetricField n) (l : P n → ℝ) (p : P n)
    (h₁ : (g₁ p.1).det ≠ 0) (h₂ : (g₂ p.2).det ≠ 0)
    (hd₁ : ∀ i j, DifferentiableAt ℝ (fun x => g₁ x i j) p.1)
    (hd₂ : ∀ i j, DifferentiableAt ℝ (fun x => g₂ x i j) p.2)
    (ha : DifferentiableAt ℝ (tangentialAlpha g₂ l) p) (a i j : Fin n ⊕ Fin n) :
    d1 (fun z => tangentialA g₁ g₂ l z (finSumFinEquiv i) (finSumFinEquiv j))
      (finSumFinEquiv a) (PU.pe n p) =
      match i, j with
      | Sum.inl i, Sum.inl j =>
        d1 (tangentialAlpha g₂ l ∘ (PU.pe n).symm) (finSumFinEquiv a) (PU.pe n p) * (g₁ p.1)⁻¹ i j +
          tangentialAlpha g₂ l p *
            (match a with
              | Sum.inl k => d1 (fun x => (g₁ x)⁻¹ i j) k p.1
              | Sum.inr _ => 0)
      | Sum.inr i, Sum.inr j =>
        -(match a with
          | Sum.inr k => d1 (fun x => (g₂ x)⁻¹ i j) k p.2
          | Sum.inl _ => 0)
      | _, _ => 0 := by
  have hfun : (fun z => tangentialA g₁ g₂ l z (finSumFinEquiv i) (finSumFinEquiv j)) =
      (fun q : P n => Matrix.fromBlocks (tangentialAlpha g₂ l q • (g₁ q.1)⁻¹)
        0 0 (-(g₂ q.2)⁻¹) i j) ∘ (PU.pe n).symm := by
    funext z
    obtain ⟨q, rfl⟩ := (PU.pe n).surjective z
    rw [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, tangentialA_entries]
  rw [hfun]
  cases i <;> cases j
  · rename_i i j
    let f : E n → ℝ := fun y => (g₁ y)⁻¹ i j
    let sf : E (n + n) → ℝ := (fun q : P n => f q.1) ∘ (PU.pe n).symm
    let α : E (n + n) → ℝ := tangentialAlpha g₂ l ∘ (PU.pe n).symm
    have hf : DifferentiableAt ℝ f p.1 := D1.differentiableAt_inv_entry hd₁ h₁ i j
    have hs : DifferentiableAt ℝ sf (PU.pe n p) :=
      differentiableAt_flatten (f := fun q => f q.1) (hf.comp p differentiableAt_fst)
    change d1 (fun z => α z * sf z) _ _ = _
    rw [d1_mul_real (differentiableAt_flatten ha) hs]
    have hsf := derivative_first_field hf a
    change d1 sf (finSumFinEquiv a) (PU.pe n p) = _ at hsf
    rw [hsf]
    simp only [sf, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, f]
    cases a <;> rfl
  · simp [Matrix.fromBlocks_apply₁₂, Function.comp_def, d1]
  · simp [Matrix.fromBlocks_apply₂₁, Function.comp_def, d1]
  · rename_i i j
    let f : E n → ℝ := fun y => (g₂ y)⁻¹ i j
    let sf : E (n + n) → ℝ := (fun q : P n => f q.2) ∘ (PU.pe n).symm
    have hf : DifferentiableAt ℝ f p.2 := D1.differentiableAt_inv_entry hd₂ h₂ i j
    change d1 (fun z => -sf z) _ _ = _
    have hsf := derivative_second_field hf a
    change d1 sf (finSumFinEquiv a) (PU.pe n p) = _ at hsf
    rw [show d1 (fun z => -sf z) (finSumFinEquiv a) (PU.pe n p) =
      -d1 sf (finSumFinEquiv a) (PU.pe n p) by simp [d1, fderiv_fun_neg], hsf]
    cases a <;> rfl

theorem covD2_tangentialA (g₁ g₂ : MetricField n) (l : P n → ℝ) (p : P n)
    (h₁ : (g₁ p.1).det ≠ 0) (h₂ : (g₂ p.2).det ≠ 0)
    (hs₁ : ∀ᶠ y in nhds p.1, (g₁ y).transpose = g₁ y)
    (hs₂ : ∀ᶠ y in nhds p.2, (g₂ y).transpose = g₂ y)
    (hd₁ : ∀ i j, DifferentiableAt ℝ (fun x => g₁ x i j) p.1)
    (hd₂ : ∀ i j, DifferentiableAt ℝ (fun x => g₂ x i j) p.2)
    (ha : DifferentiableAt ℝ (tangentialAlpha g₂ l) p) (a i j : Fin n ⊕ Fin n) :
    covD2 (blockMetric g₁ g₂) (tangentialA g₁ g₂ l) (PU.pe n p)
      (finSumFinEquiv a) (finSumFinEquiv i) (finSumFinEquiv j) =
      match i, j with
      | Sum.inl i, Sum.inl j =>
        d1 (tangentialAlpha g₂ l ∘ (PU.pe n).symm) (finSumFinEquiv a) (PU.pe n p) * (g₁ p.1)⁻¹ i j
      | _, _ => 0 := by
  unfold covD2
  rw [d1_tangentialA g₁ g₂ l p h₁ h₂ hd₁ hd₂ ha]
  conv_lhs =>
    arg 2
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  cases a <;> cases i <;> cases j <;>
    simp only [christoffel_blockMetric g₁ g₂ p h₁ h₂ hd₁ hd₂, tangentialA_entries,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul, zero_mul, mul_zero, add_zero, zero_add, neg_zero, Finset.sum_const_zero]
  · rename_i a i j
    have hh := covD2_inv_zero hd₁ h₁ hs₁ a i j
    unfold covD2 at hh
    simp only [mul_left_comm (christoffel _ _ _ _ _) (tangentialAlpha _ _ _),
      ← Finset.mul_sum, ← mul_add]
    dsimp only at hh
    rw [add_assoc, ← mul_add, hh, mul_zero, add_zero]
  · rename_i a i j
    have hh := covD2_inv_zero hd₂ h₂ hs₂ a i j
    unfold covD2 at hh
    simp only [mul_neg, ← neg_add, Finset.sum_neg_distrib]
    dsimp only at hh
    rw [hh, neg_zero]

end LocalCalderon.Thm21.Geom.Energy
