module

public import Proof.LocalCalderon.Geometry
public import Mathlib
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Matrix

/-! # B4, analysis: smoothness and derivative of `Φ = √det G · Gⁱʲ uᵢ vⱼ`

Abstract statements about a matrix-valued function `Gf` on `E n`, with the entries of
the derivative expressed by `fderiv`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
namespace LocalCalderon.Global.T1Form
open Finset Matrix
open scoped ContDiff

variable {n : ℕ}

/-- `Φ = √det G · Σ Gⁱʲ uᵢ vⱼ`. -/
def PhiF (Gf : E n → Matrix (Fin n) (Fin n) ℝ) (uf vf : Fin n → E n → ℝ) (z : E n) : ℝ :=
  Real.sqrt (Gf z).det * ∑ i, ∑ j, (Gf z)⁻¹ i j * uf i z * vf j z

theorem inv_apply_eq (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A⁻¹ i j = (A.det)⁻¹ * A.adjugate i j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

theorem contDiffAt_inv_entry {k : WithTop ℕ∞} {Gf : E n → Matrix (Fin n) (Fin n) ℝ} {y : E n}
    (hG : ∀ i j, ContDiffAt ℝ k (fun z => Gf z i j) y) (hdet : 0 < (Gf y).det) (i j : Fin n) :
    ContDiffAt ℝ k (fun z => (Gf z)⁻¹ i j) y := by
  have h1 : ContDiffAt ℝ k (fun z => (Gf z).det) y := ContDiffAt.matrix_det hG
  have h2 := ContDiffAt.matrix_adjugate hG i j
  have h3 : ContDiffAt ℝ k (fun z => ((Gf z).det)⁻¹) y := h1.inv hdet.ne'
  have := h3.mul h2
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  exact inv_apply_eq _ _ _

theorem contDiffAt_PhiF {k : WithTop ℕ∞} {Gf : E n → Matrix (Fin n) (Fin n) ℝ} {y : E n}
    (hG : ∀ i j, ContDiffAt ℝ k (fun z => Gf z i j) y) (hdet : 0 < (Gf y).det)
    {uf vf : Fin n → E n → ℝ} (hu : ∀ i, ContDiffAt ℝ k (uf i) y)
    (hv : ∀ i, ContDiffAt ℝ k (vf i) y) : ContDiffAt ℝ k (PhiF Gf uf vf) y := by
  have h1 : ContDiffAt ℝ k (fun z => Real.sqrt (Gf z).det) y :=
    (ContDiffAt.matrix_det hG).sqrt hdet.ne'
  refine h1.mul ?_
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact ((contDiffAt_inv_entry hG hdet i j).mul (hu i)).mul (hv j)

theorem hasDerivAt_line (y : E n) (a : Fin n) :
    HasDerivAt (fun t : ℝ => y + t • (axis a : E n)) (axis a : E n) 0 := by
  have := ((hasDerivAt_id (0 : ℝ)).smul_const (axis a : E n)).const_add y
  simpa using this

/-- Derivative of `Φ` in the direction `axis a`. -/
theorem fderiv_PhiF {Gf : E n → Matrix (Fin n) (Fin n) ℝ} {y : E n}
    (hsym : ∀ z i j, Gf z i j = Gf z j i)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun z => Gf z i j) y) (hdet : 0 < (Gf y).det)
    {uf vf : Fin n → E n → ℝ} (hu : ∀ i, ContDiffAt ℝ 1 (uf i) y)
    (hv : ∀ i, ContDiffAt ℝ 1 (vf i) y) (a : Fin n) :
    fderiv ℝ (PhiF Gf uf vf) y (axis a) =
      (Real.sqrt (Gf y).det / 2 * ∑ i, ∑ j, (Gf y)⁻¹ i j *
          fderiv ℝ (fun z => Gf z i j) y (axis a)) *
        (∑ i, ∑ j, (Gf y)⁻¹ i j * uf i y * vf j y)
      + Real.sqrt (Gf y).det * ∑ i, ∑ j, (-(∑ k, ∑ l, (Gf y)⁻¹ i k *
          fderiv ℝ (fun z => Gf z k l) y (axis a) * (Gf y)⁻¹ l j)) * uf i y * vf j y
      + Real.sqrt (Gf y).det * ∑ i, ∑ j, (Gf y)⁻¹ i j *
          (fderiv ℝ (uf i) y (axis a) * vf j y + uf i y * fderiv ℝ (vf j) y (axis a)) := by
  set γ : ℝ → E n := fun t => y + t • (axis a : E n) with hγdef
  have hγ : HasDerivAt γ (axis a : E n) 0 := hasDerivAt_line y a
  have hγ0 : γ 0 = y := by simp [γ]
  have hΦ := (contDiffAt_PhiF (k := 1) hG hdet hu hv).differentiableAt (by simp)
  have h1 : HasDerivAt (PhiF Gf uf vf ∘ γ) (fderiv ℝ (PhiF Gf uf vf) y (axis a)) 0 := by
    have hΦ' : HasFDerivAt (PhiF Gf uf vf) (fderiv ℝ (PhiF Gf uf vf) y) (γ 0) := by
      rw [hγ0]; exact hΦ.hasFDerivAt
    exact hΦ'.comp_hasDerivAt 0 hγ
  -- derivatives of the pieces along the curve
  have hE : ∀ (f : E n → ℝ), ContDiffAt ℝ 1 f y → HasDerivAt (fun t => f (γ t))
      (fderiv ℝ f y (axis a)) 0 := fun f hf => by
    have h : HasFDerivAt f (fderiv ℝ f y) (γ 0) := by
      rw [hγ0]; exact (hf.differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt 0 hγ
  set A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Gf (γ t) with hA
  set dG : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => fderiv ℝ (fun z => Gf z i j) y (axis a)
    with hdG
  have hA0 : A 0 = Gf y := by simp [hA, hγ0]
  have hAe : ∀ i j, HasDerivAt (fun t => A t i j) (dG i j) 0 := fun i j => hE _ (hG i j)
  have hdetU : IsUnit (A 0).det := by rw [hA0]; exact (isUnit_iff_ne_zero.2 hdet.ne')
  have hDet := hasDerivAt_det_of_entries hAe hdetU
  have hdet0 : (A 0).det ≠ 0 := by rw [hA0]; exact hdet.ne'
  have hS := hDet.sqrt hdet0
  have hInv : ∀ i j, HasDerivAt (fun t => (A t)⁻¹ i j) ((-((A 0)⁻¹ * dG * (A 0)⁻¹)) i j) 0 :=
    fun i j => hasDerivWithinAt_univ.1 <| hasDerivWithinAt_inv_of_entries
      (fun i j => (hAe i j).hasDerivWithinAt) hdetU i j
  have hUe : ∀ i, HasDerivAt (fun t => uf i (γ t)) (fderiv ℝ (uf i) y (axis a)) 0 :=
    fun i => hE _ (hu i)
  have hVe : ∀ i, HasDerivAt (fun t => vf i (γ t)) (fderiv ℝ (vf i) y (axis a)) 0 :=
    fun i => hE _ (hv i)
  have hSum : HasDerivAt (fun t => ∑ i, ∑ j, (A t)⁻¹ i j * uf i (γ t) * vf j (γ t))
      (∑ i, ∑ j, ((-((A 0)⁻¹ * dG * (A 0)⁻¹)) i j * uf i (γ 0) * vf j (γ 0) +
        (A 0)⁻¹ i j * fderiv ℝ (uf i) y (axis a) * vf j (γ 0) +
        (A 0)⁻¹ i j * uf i (γ 0) * fderiv ℝ (vf j) y (axis a))) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine (((hInv i j).mul (hUe i)).mul (hVe j)).congr_deriv ?_
    simp only [Pi.mul_apply]; ring
  have h2 := hS.mul hSum
  have h3 : HasDerivAt (PhiF Gf uf vf ∘ γ) _ 0 := h2
  have h4 := h1.unique h3
  rw [h4, hA0, hγ0]
  have hsy : ∀ k l, fderiv ℝ (fun z => Gf z k l) y = fderiv ℝ (fun z => Gf z l k) y := fun k l => by
    congr 1; funext z; exact hsym z k l
  have htr : ((Gf y)⁻¹ * dG).trace =
      ∑ i, ∑ j, (Gf y)⁻¹ i j * fderiv ℝ (fun z => Gf z i j) y (axis a) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hdG, Matrix.of_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hsy j i]
  have hneg : ∀ i j, (-((Gf y)⁻¹ * dG * (Gf y)⁻¹)) i j =
      -(∑ k, ∑ l, (Gf y)⁻¹ i k * fderiv ℝ (fun z => Gf z k l) y (axis a) * (Gf y)⁻¹ l j) := by
    intro i j
    simp only [Matrix.neg_apply, Matrix.mul_apply, hdG, Matrix.of_apply, sum_mul]
    rw [sum_comm]
  set sq := Real.sqrt (Gf y).det with hsq
  have hsqpos : 0 < sq := Real.sqrt_pos.2 hdet
  have hsq2 : (Gf y).det = sq ^ 2 := (Real.sq_sqrt hdet.le).symm
  simp_rw [hneg]
  have e1 : ∀ (a b c : Fin n → Fin n → ℝ),
      ∑ i, ∑ j, (a i j + b i j + c i j) = ∑ i, ∑ j, a i j + ∑ i, ∑ j, (b i j + c i j) := by
    intro a b c
    simp_rw [add_assoc, sum_add_distrib]
  rw [e1, htr]
  have e2 : ∑ i, ∑ j, ((Gf y)⁻¹ i j * (fderiv ℝ (uf i) y (axis a)) * vf j y +
      (Gf y)⁻¹ i j * uf i y * (fderiv ℝ (vf j) y) (axis a)) =
      ∑ i, ∑ j, (Gf y)⁻¹ i j * ((fderiv ℝ (uf i) y (axis a)) * vf j y +
        uf i y * (fderiv ℝ (vf j) y) (axis a)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e2, hsq2]
  field_simp
  ring

end LocalCalderon.Global.T1Form
