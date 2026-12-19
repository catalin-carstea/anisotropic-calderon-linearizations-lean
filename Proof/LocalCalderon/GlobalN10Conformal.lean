module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! # N10: a positive multiple of the principal density determines the conformal metric -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Matrix LocalCalderon.Thm21

variable {n : ℕ}

def principalDensity (G : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Real.sqrt G.det • G⁻¹

/-- Recover the metric scale from the principal density. In dimension at least three
the positive real root is uniquely determined. -/
theorem metric_eq_rpow_of_density_scale (hn : 3 ≤ n)
    {G H : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {t : ℝ} (ht : 0 < t) (h : principalDensity H = t • principalDensity G) :
    H = (Real.sqrt t ^ (4 / ((n : ℝ) - 2))) • G := by
  let J := Real.sqrt G.det
  let K := Real.sqrt H.det
  have hJ : 0 < J := Real.sqrt_pos.2 hG.det_pos
  have hK : 0 < K := Real.sqrt_pos.2 hH.det_pos
  have hJJ : J ^ 2 = G.det := Real.sq_sqrt hG.det_pos.le
  have hKK : K ^ 2 = H.det := Real.sq_sqrt hH.det_pos.le
  have huG : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have huH : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hInv : K • H⁻¹ = (t * J) • G⁻¹ := by
    simpa only [principalDensity, smul_smul] using h
  have hScale : K • G = (t * J) • H := by
    have hh := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => H * B * G) hInv
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ huH,
      Matrix.nonsing_inv_mul _ huG, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_one] using hh
  let lam := K / (t * J)
  have hlam : 0 < lam := div_pos hK (mul_pos ht hJ)
  have hlamK : lam * (t * J) = K := div_mul_cancel₀ _ (mul_ne_zero ht.ne' hJ.ne')
  have hH' : H = lam • G := by
    have hh := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => (t * J)⁻¹ • B) hScale
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero ht.ne' hJ.ne'), one_smul] at hh
    simpa only [lam, div_eq_mul_inv, mul_comm] using hh.symm
  have hdet : K ^ 2 = lam ^ n * J ^ 2 := by
    rw [hKK, hH', Matrix.det_smul, Fintype.card_fin, hJJ]
  have hnum : n = n - 2 + 2 := by omega
  have hP : lam ^ (n - 2) = t ^ 2 := by
    have hdet' : (lam * (t * J)) ^ 2 = (lam ^ (n - 2) * lam ^ 2) * J ^ 2 := by
      calc _ = K ^ 2 := by rw [hlamK]
           _ = (lam ^ (n - 2) * lam ^ 2) * J ^ 2 := by rw [← pow_add, ← hnum, hdet]
    have hh : lam ^ (n - 2) * (lam ^ 2 * J ^ 2) = t ^ 2 * (lam ^ 2 * J ^ 2) := by
      linear_combination -hdet'
    exact mul_right_cancel₀ (by positivity) hh
  have hden : (0 : ℝ) < (n : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
  have hCast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  have hPow : lam ^ ((n : ℝ) - 2) = Real.sqrt t ^ (4 : ℝ) := by
    rw [← hCast, Real.rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hP, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht.le]
  have hlam' : lam = Real.sqrt t ^ (4 / ((n : ℝ) - 2)) := by
    have hh := congrArg (fun z : ℝ => z ^ (((n : ℝ) - 2)⁻¹)) hPow
    rw [← Real.rpow_mul hlam.le, mul_inv_cancel₀ hden.ne', Real.rpow_one,
      ← Real.rpow_mul (Real.sqrt_nonneg t), ← div_eq_mul_inv] at hh
    exact hh
  rwa [hlam'] at hH'

end LocalCalderon.Global.N10
