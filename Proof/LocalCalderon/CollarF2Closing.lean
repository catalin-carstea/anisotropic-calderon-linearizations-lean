module

public import Proof.LocalCalderon.ENodeDefs
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open ENNReal MeasureTheory Set

/-- The power of the trace radius gained by the intermediate-annulus bound. -/
theorem transition_radius {r : ℝ} (hr : 0 < r) (n : ℕ) :
    let k : ℝ := n - 1 / 2
    r ^ ((n : ℝ) - k) * (r ^ (1 / 18 : ℝ)) ^ (k - n - 4) = r ^ (1 / 4 : ℝ) := by
  dsimp only
  rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  congr 1
  ring

/-- Absorb an extended-real error when the left side is known to be finite. -/
theorem half_absorb {X B : ℝ≥0∞} (hX : X ≠ ∞)
    (h : X ≤ B + (2 : ℝ≥0∞)⁻¹ * X) : X ≤ 2 * B := by
  by_cases hB : B = ∞
  · simp [hB]
  have hhalf : (2 : ℝ≥0∞)⁻¹ * X ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by norm_num)) hX
  have ha := (ENNReal.toReal_le_toReal hX (ENNReal.add_ne_top.2 ⟨hB, hhalf⟩)).2 h
  rw [ENNReal.toReal_add hB hhalf, ENNReal.toReal_mul, ENNReal.toReal_inv] at ha
  norm_num at ha
  apply (ENNReal.toReal_le_toReal hX (ENNReal.mul_ne_top (by norm_num) hB)).1
  rw [ENNReal.toReal_mul]
  norm_num
  linarith


/-- For fixed dilation, absorb on the small-radius set. The remaining
integral is supplied by a uniform compact-set estimate. -/
theorem absorb_on_small_radius {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {small : Set E} (hsmall : MeasurableSet small) {f q : E → ℝ≥0∞} {B T : ℝ≥0∞}
    (hfinite : (∫⁻ y, f y ∂μ) ≠ ∞)
    (houter : (∫⁻ y, f y ∂μ) ≤ B + ∫⁻ y, q y * f y ∂μ)
    (hsmallError : ∀ᵐ y ∂(μ.restrict small), q y ≤ (2 : ℝ≥0∞)⁻¹)
    (hlargeError : (∫⁻ y in smallᶜ, q y * f y ∂μ) ≤ T) :
    (∫⁻ y, f y ∂μ) ≤ 2 * (B + T) := by
  apply half_absorb hfinite
  have hlocal : (∫⁻ y in small, q y * f y ∂μ) ≤
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ y, f y ∂μ := by
    calc
      _ ≤ ∫⁻ y in small, (2 : ℝ≥0∞)⁻¹ * f y ∂μ :=
        lintegral_mono_ae (hsmallError.mono fun y hy => mul_le_mul hy le_rfl bot_le bot_le)
      _ ≤ ∫⁻ y, (2 : ℝ≥0∞)⁻¹ * f y ∂μ :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := lintegral_const_mul' _ _ (by simp)
  rw [← lintegral_add_compl (fun y => q y * f y) hsmall] at houter
  calc
    _ ≤ B + ((∫⁻ y in small, q y * f y ∂μ) + ∫⁻ y in smallᶜ, q y * f y ∂μ) := houter
    _ ≤ B + ((2 : ℝ≥0∞)⁻¹ * (∫⁻ y, f y ∂μ) + T) :=
      add_le_add le_rfl (add_le_add hlocal hlargeError)
    _ = _ := by ac_rfl

/-- Uniform absorption when the radius is small on the whole trace domain. -/
theorem absorb_uniformly {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f q : E → ℝ≥0∞} {B : ℝ≥0∞}
    (hfinite : (∫⁻ y, f y ∂μ) ≠ ∞)
    (houter : (∫⁻ y, f y ∂μ) ≤ B + ∫⁻ y, q y * f y ∂μ)
    (hsmall : ∀ᵐ y ∂μ, q y ≤ (2 : ℝ≥0∞)⁻¹) :
    (∫⁻ y, f y ∂μ) ≤ 2 * B := by
  apply half_absorb hfinite
  refine houter.trans (add_le_add le_rfl ?_)
  rw [← lintegral_const_mul' _ f (by simp)]
  exact lintegral_mono_ae (hsmall.mono fun y hy => mul_le_mul hy le_rfl bot_le bot_le)

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.transition_radius
#print axioms LocalCalderon.Thm21.Geom.Trace.half_absorb

#print axioms LocalCalderon.Thm21.Geom.Trace.absorb_on_small_radius
#print axioms LocalCalderon.Thm21.Geom.Trace.absorb_uniformly
