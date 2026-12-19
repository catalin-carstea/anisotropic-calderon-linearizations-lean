module

public import Proof.LocalCalderon.CollarDefs
public import Proof.LocalCalderon.CollarCurvCalc
import Proof.LocalCalderon.CollarD4XTrace
import Mathlib

/-! Conformal Laplacian formula for the complex normalized factor operators. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

def christoffelTrace (g : MetricField n) (x : E n) (k : Fin n) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * christoffel g x k i j

def lapComplex (g : MetricField n) (u : E n → ℂ) (x : E n) : ℂ :=
  (∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * d2 u i j x) -
    ∑ k, (christoffelTrace g x k : ℂ) * d1 u k x

def gradPairComplex (g : MetricField n) (b : E n → ℝ) (u : E n → ℂ) (x : E n) : ℂ :=
  ∑ k, (gradVec g b x k : ℂ) * d1 u k x

theorem christoffelTrace_conformal {g : MetricField n} {b : E n → ℝ} {x : E n}
    (hG : (g x).PosDef) (hsym : (g x).transpose = g x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hb : DifferentiableAt ℝ b x) (k : Fin n) :
    christoffelTrace (D1.ccConf g b) x k =
      Real.exp (2 * b x) * (christoffelTrace g x k + ((n : ℝ) - 2) * gradVec g b x k) := by
  have hi : ((g x)⁻¹).transpose = (g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hIs (i j : Fin n) : (g x)⁻¹ i j = (g x)⁻¹ j i :=
    (congrFun (congrFun hi i) j).symm
  have h₁ : (∑ i, ∑ j, (g x)⁻¹ i j * (if k = j then d1 b i x else 0)) = gradVec g b x k := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, gradVec]
    exact Finset.sum_congr rfl fun i _ => by rw [hIs i k]
  have h₂ : (∑ i, ∑ j, (g x)⁻¹ i j * (if k = i then d1 b j x else 0)) = gradVec g b x k := by
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, gradVec]
  have h₃ : (∑ i, ∑ j, (g x)⁻¹ i j * (g x i j * gradVec g b x k)) =
      (n : ℝ) * gradVec g b x k := by
    simp only [← mul_assoc, ← Finset.sum_mul, D4X.trace_self _ hG]
  unfold christoffelTrace
  simp only [D1.cc_conf_inv g b x hG.det_pos.ne', Matrix.smul_apply, smul_eq_mul,
    D1.cc_christoffel_conf hG.det_pos.ne' hsym hg hb, mul_assoc, ← Finset.mul_sum]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [gradVec] at h₃
  rw [h₁, h₂, h₃]
  simp only [gradVec]
  ring

theorem lapComplex_conformal {g : MetricField n} {b : E n → ℝ} {u : E n → ℂ} {x : E n}
    (hG : (g x).PosDef) (hsym : (g x).transpose = g x)
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x) (hb : DifferentiableAt ℝ b x) :
    lapComplex (D1.ccConf g b) u x =
      (Real.exp (2 * b x) : ℂ) * (lapComplex g u x + (2 - (n : ℂ)) * gradPairComplex g b u x) := by
  simp only [lapComplex, gradPairComplex, D1.cc_conf_inv g b x hG.det_pos.ne',
    Matrix.smul_apply, smul_eq_mul, christoffelTrace_conformal hG hsym hg hb,
    Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, mul_assoc, ← Finset.mul_sum]
  simp only [add_mul, mul_assoc, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end LocalCalderon.Thm21.Geom.Energy
