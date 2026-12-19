module

public import Proof.LocalCalderon.CollarDefs
import Mathlib

/-! # D4 support: differentiability and derivative of the inverse metric (coordinates) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace D1

theorem differentiableAt_prod {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ} {x : E n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun z => ∏ i ∈ s, f i z) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem differentiableAt_det {M : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hM : ∀ i k, DifferentiableAt ℝ (fun z => M z i k) x) :
    DifferentiableAt ℝ (fun z => (M z).det) x := by
  simp_rw [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_smul ?_ _
  exact differentiableAt_prod _ fun i _ => hM _ _

theorem differentiableAt_adjugate {M : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hM : ∀ i k, DifferentiableAt ℝ (fun z => M z i k) x) (i j : Fin n) :
    DifferentiableAt ℝ (fun z => (M z).adjugate i j) x := by
  simp_rw [Matrix.adjugate_apply]
  refine differentiableAt_det fun a b => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : a = j
  · simp [h]
  · simpa [h] using hM a b

theorem differentiableAt_inv_entry {M : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hM : ∀ i k, DifferentiableAt ℝ (fun z => M z i k) x) (hdet : (M x).det ≠ 0)
    (l m : Fin n) : DifferentiableAt ℝ (fun z => (M z)⁻¹ l m) x := by
  have h1 : (fun z => (M z)⁻¹ l m) = fun z => (M z).det⁻¹ * (M z).adjugate l m := by
    funext z
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv']
  rw [h1]
  exact ((differentiableAt_det hM).inv hdet).mul (differentiableAt_adjugate hM l m)

theorem d1_inv_entry {M : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hM : ∀ i k, DifferentiableAt ℝ (fun z => M z i k) x) (hdet : (M x).det ≠ 0)
    (a l m : Fin n) :
    d1 (fun z => (M z)⁻¹ l m) a x =
      -∑ p, ∑ q, (M x)⁻¹ l p * d1 (fun z => M z p q) a x * (M x)⁻¹ q m := by
  have hI := fun l' p => differentiableAt_inv_entry hM hdet l' p
  have hev : ∀ᶠ z in 𝓝 x, (M z).det ≠ 0 :=
    (differentiableAt_det hM).continuousAt.eventually_ne hdet
  have key : ∀ l b : Fin n, ∑ p, (d1 (fun z => (M z)⁻¹ l p) a x * M x p b +
      (M x)⁻¹ l p * d1 (fun z => M z p b) a x) = 0 := by
    intro l b
    have h1 : (fun z => ∑ p, (M z)⁻¹ l p * M z p b) =ᶠ[𝓝 x] fun z => (if l = b then (1 : ℝ) else 0) := by
      filter_upwards [hev] with z hz
      have := congrFun (congrFun (Matrix.nonsing_inv_mul (M z) (isUnit_iff_ne_zero.mpr hz)) l) b
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have h2 : HasFDerivAt (fun z => ∑ p, (M z)⁻¹ l p * M z p b)
        (∑ p, ((M x)⁻¹ l p • fderiv ℝ (fun z => M z p b) x +
          M x p b • fderiv ℝ (fun z => (M z)⁻¹ l p) x)) x := by
      refine HasFDerivAt.fun_sum fun p _ => ?_
      exact ((hI l p).hasFDerivAt.mul (hM p b).hasFDerivAt).congr_fderiv (by
        simp [add_comm])
    have h3 := h2.fderiv
    rw [h1.fderiv_eq] at h3
    have h4 := congrArg (fun L => L (axis a)) h3
    simp at h4
    simp only [d1]
    rw [h4]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hMM : ∀ p m : Fin n, ∑ b, M x p b * (M x)⁻¹ b m = if p = m then 1 else 0 := by
    intro p m
    have := congrFun (congrFun (Matrix.mul_nonsing_inv (M x) (isUnit_iff_ne_zero.mpr hdet)) p) m
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have e1 : ∑ b, (∑ p, (d1 (fun z => (M z)⁻¹ l p) a x * M x p b +
      (M x)⁻¹ l p * d1 (fun z => M z p b) a x)) * (M x)⁻¹ b m = 0 := by
    simp [key]
  have eA : ∑ b, (∑ p, d1 (fun z => (M z)⁻¹ l p) a x * M x p b) * (M x)⁻¹ b m =
      d1 (fun z => (M z)⁻¹ l m) a x := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hMM]
    simp
  have eB : ∑ b, (∑ p, (M x)⁻¹ l p * d1 (fun z => M z p b) a x) * (M x)⁻¹ b m =
      ∑ p, ∑ q, (M x)⁻¹ l p * d1 (fun z => M z p q) a x * (M x)⁻¹ q m := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, add_mul] at e1
  rw [eA, eB] at e1
  linarith

end D1
end LocalCalderon.Thm21.Geom
