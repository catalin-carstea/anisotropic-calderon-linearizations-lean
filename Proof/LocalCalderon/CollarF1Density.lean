module

public import Proof.LocalCalderon.CollarDefs
public import Proof.LocalCalderon.CollarF1Rellich
import Proof.LocalCalderon.CollarCurvInv
import TauCeti.Analysis.Calculus.Deriv.Matrix
import Mathlib

/-! Riemannian volume in the coordinate divergence used by the Rellich identity. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

theorem differentiableAt_Jg {g : MetricField n} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : 0 < (g x).det) :
    DifferentiableAt ℝ (Jg g) x :=
  (D1.differentiableAt_det hg).sqrt hdet.ne'

theorem d1_Jg {g : MetricField n} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : 0 < (g x).det)
    (a : Fin n) :
    d1 (Jg g) a x =
      (Jg g x / 2) * ∑ i, ∑ j, (g x)⁻¹ i j * d1 (fun z => g z j i) a x := by
  let line := fun t : ℝ => x + t • axis a
  have hline : HasDerivAt line (axis a) 0 := by
    simpa [line, add_comm] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (axis a)).add_const x)
  have h0 : line 0 = x := by simp [line]
  have hcurve (i j : Fin n) :
      HasDerivAt (fun t => g (line t) i j) (d1 (fun z => g z i j) a x) 0 := by
    have hf : HasFDerivAt (fun z => g z i j) (fderiv ℝ (fun z => g z i j) x) (line 0) := by
      rw [h0]
      exact (hg i j).hasFDerivAt
    exact hf.comp_hasDerivAt _ hline
  have hdet' : IsUnit (g (line 0)).det := isUnit_iff_ne_zero.mpr (by simpa only [h0] using hdet.ne')
  have hh := Matrix.hasDerivAt_det_of_entries hcurve hdet'
  have hf : HasFDerivAt (fun z => (g z).det) (fderiv ℝ (fun z => (g z).det) x) (line 0) := by
    rw [h0]
    exact (D1.differentiableAt_det hg).hasFDerivAt
  have hcomp := hf.comp_hasDerivAt _ hline
  have hJac : d1 (fun z => (g z).det) a x =
      (g x).det * ∑ i, ∑ j, (g x)⁻¹ i j * d1 (fun z => g z j i) a x :=
    hcomp.unique <| hh.congr_deriv <| by
      rw [h0]
      congr 1
  have hsq := Real.sq_sqrt hdet.le
  have hs := Real.sqrt_pos.2 hdet
  change fderiv ℝ (fun z => Real.sqrt (g z).det) x (axis a) = _
  rw [fderiv_sqrt (D1.differentiableAt_det hg) hdet.ne']
  change (1 / (2 * Real.sqrt (g x).det)) * d1 (fun z => (g z).det) a x =
    Real.sqrt (g x).det / 2 * _
  rw [hJac]
  field_simp
  rw [hsq]

theorem differentiableAt_Dg {g : MetricField n} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : 0 < (g x).det)
    (i j : Fin n) :
    DifferentiableAt ℝ (fun z => Dg g z i j) x :=
  (differentiableAt_Jg hg hdet).mul (D1.differentiableAt_inv_entry hg hdet.ne' i j)

private theorem christoffel_contraction {g : MetricField n} {x : E n}
    (hsym : ∀ i j, (g x)⁻¹ i j = (g x)⁻¹ j i) (j : Fin n) :
    (∑ i, ∑ p, (g x)⁻¹ i p * christoffel g x j i p) =
      (∑ i, ∑ p, ∑ q, (g x)⁻¹ i p * d1 (fun z => g z p q) i x * (g x)⁻¹ q j) -
      (1 / 2) * (∑ i, ∑ p, ∑ q, (g x)⁻¹ p q * d1 (fun z => g z q p) i x * (g x)⁻¹ i j) := by
  have swap₁ :
      (∑ i, ∑ p, ∑ q, (g x)⁻¹ i p * (g x)⁻¹ j q * d1 (fun z => g z i q) p x) =
      ∑ i, ∑ p, ∑ q, (g x)⁻¹ i p * d1 (fun z => g z p q) i x * (g x)⁻¹ q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => ?_
    rw [hsym p i, hsym j q]
    ring
  have swap₂ :
      (∑ i, ∑ p, ∑ q, (g x)⁻¹ i p * (g x)⁻¹ j q * d1 (fun z => g z i p) q x) =
      ∑ i, ∑ p, ∑ q, (g x)⁻¹ p q * d1 (fun z => g z q p) i x * (g x)⁻¹ i j := by
    conv_lhs =>
      enter [2, i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hsym q p, hsym j i]
    ring
  have hfirst :
      (∑ i, ∑ p, ∑ q, (g x)⁻¹ i p * (g x)⁻¹ j q * d1 (fun z => g z p q) i x) =
      ∑ i, ∑ p, ∑ q, (g x)⁻¹ i p * d1 (fun z => g z p q) i x * (g x)⁻¹ q j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => ?_
    rw [hsym j q]
    ring
  have step (i p : Fin n) :
      (g x)⁻¹ i p * christoffel g x j i p = (1 / 2) *
        ∑ q, ((g x)⁻¹ i p * (g x)⁻¹ j q * d1 (fun z => g z p q) i x +
          (g x)⁻¹ i p * (g x)⁻¹ j q * d1 (fun z => g z i q) p x -
          (g x)⁻¹ i p * (g x)⁻¹ j q * d1 (fun z => g z i p) q x) := by
    unfold christoffel
    rw [mul_left_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp only [step, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hfirst, swap₁, swap₂]
  ring

theorem sum_d1_Dg {g : MetricField n} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : 0 < (g x).det)
    (hsym : (g x).transpose = g x) (j : Fin n) :
    (∑ i, d1 (fun z => Dg g z i j) i x) =
      -(Jg g x * ∑ i, ∑ p, (g x)⁻¹ i p * christoffel g x j i p) := by
  have hIsymm (i j : Fin n) : (g x)⁻¹ i j = (g x)⁻¹ j i := by
    have hi : ((g x)⁻¹).transpose = (g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
    exact (congrFun (congrFun hi i) j).symm
  have hd (i : Fin n) :
      d1 (fun z => Dg g z i j) i x =
        d1 (Jg g) i x * (g x)⁻¹ i j + Jg g x * d1 (fun z => (g z)⁻¹ i j) i x :=
    d1_mul_real (differentiableAt_Jg hg hdet)
      (D1.differentiableAt_inv_entry hg hdet.ne' i j) i
  simp_rw [hd, d1_Jg hg hdet, D1.d1_inv_entry hg hdet.ne',
    christoffel_contraction hIsymm j]
  simp_rw [Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
    mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  ring

private theorem covHess_basis (g : MetricField n) (u : E n → ℝ) (x : E n) (i j : Fin n) :
    covHess g u x (Pi.single i 1) (Pi.single j 1) =
      d2 u i j x - ∑ k, christoffel g x k i j * d1 u k x := by
  classical
  simp [covHess, Pi.single_apply, mul_ite, Finset.sum_ite_eq']

theorem coordDiv_Dg_grad {g : MetricField n} {u : E n → ℝ} {x : E n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x) (hdet : 0 < (g x).det)
    (hsym : (g x).transpose = g x) (hu : ContDiffAt ℝ 2 u x) :
    coordDiv (energyFlux (Dg g) u) x = Jg g x * lap g u x := by
  have hmass :
      (∑ i, ∑ j, d1 (fun z => Dg g z i j) i x * d1 u j x) =
      - (Jg g x * ∑ i, ∑ p, (g x)⁻¹ i p * ∑ j, christoffel g x j i p * d1 u j x) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_d1_Dg hg hdet hsym, neg_mul, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => by simp [Finset.mul_sum, mul_assoc]
  simp only [coordDiv, d1_energyFlux (differentiableAt_Dg hg hdet) hu,
    Finset.sum_add_distrib]
  rw [hmass]
  simp only [Dg, Matrix.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, lap, covHess_basis, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, add_comm]

end LocalCalderon.Thm21.Geom.Energy
