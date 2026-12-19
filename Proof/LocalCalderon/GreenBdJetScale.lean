module

public import Proof.LocalCalderon.GreenBdScale
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ}

/-- Rescaling the domain by (r) multiplies the first derivative norm at the
center by (r). -/
theorem norm_fderiv_affine_at_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {x : E n} (hf : DifferentiableAt ℝ f x) {r : ℝ} (hr : 0 < r) :
    ‖fderiv ℝ (fun z => f (x + r • z)) 0‖ = r * ‖fderiv ℝ f x‖ := by
  have ha : HasFDerivAt (fun z : E n => x + r • z)
      (r • ContinuousLinearMap.id ℝ (E n)) 0 :=
    ((hasFDerivAt_id (0 : E n)).const_smul r).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) ((fun z : E n => x + r • z) 0) := by
    simpa only [smul_zero, add_zero] using hf.hasFDerivAt
  have hh := hf'.comp (0 : E n) ha
  change HasFDerivAt (fun z => f (x + r • z))
    ((fderiv ℝ f x).comp (r • ContinuousLinearMap.id ℝ (E n))) 0 at hh
  rw [hh.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr]

/-- The rescaled (L^2)-to-(C^1) estimate in physical coordinates. -/
theorem first_order_of_unit_ball_estimate {f : E n → ℂ} {x : E n}
    (hf : DifferentiableAt ℝ f x) {r D : ℝ} (hr : 0 < r)
    (hunit : ‖f x‖ + ‖fderiv ℝ (fun z => f (x + r • z)) 0‖ ≤
      D * Real.sqrt (∫ z in ball (0 : E n) 1, ‖f (x + r • z)‖ ^ 2)) :
    ‖f x‖ + r * ‖fderiv ℝ f x‖ ≤
      D * r ^ (-(n : ℝ) / 2) * Real.sqrt (∫ z in ball x r, ‖f z‖ ^ 2) := by
  rw [norm_fderiv_affine_at_zero hf hr,
    setIntegral_comp_affine_ball (fun z => ‖f z‖ ^ 2) x hr,
    mul_one, Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hr.le n))] at hunit
  have hpow : Real.sqrt ((r ^ n)⁻¹) = r ^ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rwa [hpow, ← mul_assoc] at hunit

end LocalCalderon.Thm21.GB
