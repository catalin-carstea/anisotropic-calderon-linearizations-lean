module

public import Mathlib

/-! Hölder step of `crossExtension` (TeX 2526–2530): integrating a fibrewise interpolation
inequality `a ≤ K s^σ t^(1-σ)` over the other variable. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α]

/-- `∫ f^σ g^(1-σ) ≤ (∫ f)^σ (∫ g)^(1-σ)`. -/
theorem lintegral_rpow_mul_rpow_le (μ : Measure α) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ y, f y ^ σ * g y ^ (1 - σ) ∂μ ≤ (∫⁻ y, f y ∂μ) ^ σ * (∫⁻ y, g y ∂μ) ^ (1 - σ) := by
  have hpq : (σ⁻¹).HolderConjugate ((1 - σ)⁻¹) :=
    Real.HolderConjugate.inv_inv (by positivity) (by linarith) (by field_simp; ring)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun y => f y ^ σ)
    (g := fun y => g y ^ (1 - σ)) (hf.pow_const _) (hg.pow_const _)
  have e1 : ∀ y, (f y ^ σ) ^ σ⁻¹ = f y := fun y => by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hσ0.ne', ENNReal.rpow_one]
  have e2 : ∀ y, (g y ^ (1 - σ)) ^ (1 - σ)⁻¹ = g y := fun y => by
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by linarith : (1 - σ) ≠ 0), ENNReal.rpow_one]
  simp only [e1, e2, one_div, inv_inv, Pi.mul_apply] at h
  exact h

/-- Integrating an interpolation inequality. -/
theorem lintegral_interp_le (μ : Measure α) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {a s t : α → ℝ≥0∞} {K : ℝ≥0∞} (hs : AEMeasurable s μ) (ht : AEMeasurable t μ)
    (h : ∀ᵐ y ∂μ, a y ≤ K * (s y ^ σ * t y ^ (1 - σ))) :
    ∫⁻ y, a y ∂μ ≤ K * ((∫⁻ y, s y ∂μ) ^ σ * (∫⁻ y, t y ∂μ) ^ (1 - σ)) := by
  calc ∫⁻ y, a y ∂μ ≤ ∫⁻ y, K * (s y ^ σ * t y ^ (1 - σ)) ∂μ := lintegral_mono_ae h
    _ = K * ∫⁻ y, s y ^ σ * t y ^ (1 - σ) ∂μ := by
        exact lintegral_const_mul'' K (f := fun y => s y ^ σ * t y ^ (1 - σ))
          ((hs.pow_const σ).mul (ht.pow_const (1 - σ)))
    _ ≤ _ := mul_le_mul' (le_refl K) (lintegral_rpow_mul_rpow_le μ hσ0 hσ1 hs ht)

end LocalCalderon.Thm21.Cross
