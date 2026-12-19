module
public import Proof.LocalCalderon.GreenBdScale
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

/-- The two Sobolev restrictions and the inverse give the small-ball operator power.
The analytic restriction and inverse bounds must be supplied separately. -/
theorem smallBall_factorization_bound
    {A B C D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (left : C →L[ℂ] D) (inverse : B →L[ℂ] C) (right : A →L[ℂ] B)
    {a b c r α : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hl : ‖left‖ ≤ a * r ^ α) (hi : ‖inverse‖ ≤ b) (hri : ‖right‖ ≤ c * r ^ α) :
    ‖left.comp (inverse.comp right)‖ ≤ (a * b * c) * r ^ (2 * α) := by
  have hp : 0 ≤ r ^ α := Real.rpow_nonneg hr.le _
  calc
    _ ≤ ‖left‖ * ‖inverse.comp right‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖left‖ * (‖inverse‖ * ‖right‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ (a * r ^ α) * (b * (c * r ^ α)) := by
      exact mul_le_mul hl (mul_le_mul hi hri (norm_nonneg _) hb)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg ha hp)
    _ = _ := by
      rw [show 2 * α = α + α by ring, Real.rpow_add hr]
      ring

end LocalCalderon.Thm21.GB
