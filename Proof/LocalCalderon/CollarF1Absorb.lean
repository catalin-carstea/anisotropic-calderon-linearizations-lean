module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Closing the two multiplier inequalities and the weighted Hardy estimate
in the product energy bound. -/

public section
namespace LocalCalderon.Thm21.Geom.Energy

/-- The tangential estimate bounds both the sum of the endpoint gradients
and the transverse component. The radial estimate bounds the first gradient
by that transverse component. Here `C` is the coefficient multiplying
`N * F` after adding both inequalities. -/
theorem two_multiplier_absorption {N F tangential transverse radial A B C ε η : ℝ}
    (hN : 0 ≤ N) (hF : 0 ≤ F) (ht : 0 ≤ tangential) (hx : 0 ≤ transverse)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (htan : tangential + transverse ≤ A * (N * F) + ε * N ^ 2)
    (hrad : radial ≤ B * (η * (N * F) + transverse))
    (hsum : N ^ 2 ≤ C * (tangential + radial))
    (hε : C * (1 + B) * ε ≤ 1 / 2) :
    N ≤ 2 * C * ((1 + B) * A + B * η) * F := by
  have hbase : tangential + radial ≤
      (1 + B) * (tangential + transverse) + B * η * (N * F) := by
    nlinarith only [hrad, ht, hx, mul_nonneg hB ht]
  have hscaled := mul_le_mul_of_nonneg_left hbase hC
  have hsmall := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left htan (by linarith : 0 ≤ 1 + B)) hC
  have hε' := mul_le_mul_of_nonneg_right hε (sq_nonneg N)
  have hmain : N ^ 2 ≤ (2 * C * ((1 + B) * A + B * η) * F) * N := by
    linarith only [hsum, hscaled, hsmall, hε']
  by_cases hzero : N = 0
  · rw [hzero]
    positivity
  exact le_of_mul_le_mul_right
    (show N * N ≤ (2 * C * ((1 + B) * A + B * η) * F) * N by simpa [pow_two] using hmain)
    (lt_of_le_of_ne hN (Ne.symm hzero))

/-- Square the weighted Hardy inequality and cancel the nonzero scalar
without dividing by a possibly vanishing energy. -/
theorem hardy_absorption {H P D : ℝ} (hH : 0 ≤ H) (hP : 0 ≤ P) (_hD : 0 ≤ D)
    (h : H ≤ D * Real.sqrt H * Real.sqrt P) : H ≤ D ^ 2 * P := by
  by_cases hz : H = 0
  · rw [hz]
    positivity
  have hsp : 0 < Real.sqrt H := Real.sqrt_pos.2 (lt_of_le_of_ne hH (Ne.symm hz))
  have hs : Real.sqrt H ≤ D * Real.sqrt P := by
    apply le_of_mul_le_mul_right _ hsp
    rw [← pow_two, Real.sq_sqrt hH, mul_right_comm]
    exact h
  calc H = Real.sqrt H ^ 2 := (Real.sq_sqrt hH).symm
    _ ≤ (D * Real.sqrt P) ^ 2 := pow_le_pow_left₀ hsp.le hs 2
    _ = D ^ 2 * P := by rw [mul_pow, Real.sq_sqrt hP]

end LocalCalderon.Thm21.Geom.Energy
