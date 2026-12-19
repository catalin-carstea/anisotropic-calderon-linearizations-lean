module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib

/-! Passing a quadratic operator estimate through strong L² convergence.
The two operator fields may be merely pointwise bounded. -/

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open MeasureTheory ENNReal Filter
open scoped ENNReal NNReal Topology

variable {X F G H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {μ : Measure X}

private theorem enorm_sq_apply_le {L : F →L[ℝ] G} {M : ℝ}
    (hM : 0 ≤ M) (hL : ‖L‖ ≤ M) (u v : F) :
    ‖L u‖ₑ ^ 2 ≤ 2 * ‖L v‖ₑ ^ 2 + (2 * ENNReal.ofReal M ^ 2) * ‖u - v‖ₑ ^ 2 := by
  have hL' := (L.le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hn : ‖L u‖ ≤ ‖L v‖ + M * ‖u - v‖ := by
    calc
      ‖L u‖ = ‖L v + L (u - v)‖ := by rw [← map_add]; congr 2; abel
      _ ≤ ‖L v‖ + ‖L (u - v)‖ := norm_add_le _ _
      _ ≤ ‖L v‖ + M * ‖u - v‖ := add_le_add_right hL' _
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hb : ‖L u‖ ^ 2 ≤ 2 * ‖L v‖ ^ 2 + (2 * M ^ 2) * ‖u - v‖ ^ 2 := by
    nlinarith only [hs, sq_nonneg (‖L v‖ - M * ‖u - v‖)]
  have h := ENNReal.ofReal_le_ofReal hb
  simp only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * ‖L v‖ ^ 2)
    (by positivity : 0 ≤ (2 * M ^ 2) * ‖u - v‖ ^ 2),
    ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * M ^ 2),
    ENNReal.ofReal_pow hM, ENNReal.ofReal_pow (norm_nonneg _), 
    ENNReal.ofReal_ofNat] at h
  simpa only [ofReal_norm] using h

omit [NormedSpace ℝ F] in
private theorem integral_enorm_sq_eq_norm_pow {u : X → F} (hu : AEStronglyMeasurable u μ) :
    (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ) = eLpNorm u 2 μ ^ 2 := by
  simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hu).symm

theorem lintegral_operator_sq_le {A : X → F →L[ℝ] G} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ᵐ x ∂μ, ‖A x‖ ≤ M) {u v : X → F}
    (huv : AEStronglyMeasurable (u - v) μ) :
    (∫⁻ x, ‖A x (u x)‖ₑ ^ 2 ∂μ) ≤
      2 * (∫⁻ x, ‖A x (v x)‖ₑ ^ 2 ∂μ) + (2 * ENNReal.ofReal M ^ 2) * eLpNorm (u - v) 2 μ ^ 2 := by
  have hmeas : AEMeasurable (fun x => (2 * ENNReal.ofReal M ^ 2) * ‖(u - v) x‖ₑ ^ 2) μ :=
    aemeasurable_const.mul (huv.eNorm.pow_const 2)
  refine (lintegral_mono_ae (hA.mono fun x hx => enorm_sq_apply_le hM hx (u x) (v x))).trans_eq ?_
  change (∫⁻ x, 2 * ‖A x (v x)‖ₑ ^ 2 + (2 * ENNReal.ofReal M ^ 2) * ‖(u - v) x‖ₑ ^ 2 ∂μ) = _
  rw [lintegral_add_right' _ hmeas, lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by finiteness)]
  rw [integral_enorm_sq_eq_norm_pow huv]

theorem bounded_operator_energy_limit {A : X → F →L[ℝ] G} {B : X → F →L[ℝ] H}
    {M₁ M₂ : ℝ} {C : ℝ≥0∞} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hC : C ≠ ∞)
    (hA : ∀ᵐ x ∂μ, ‖A x‖ ≤ M₁) (hB : ∀ᵐ x ∂μ, ‖B x‖ ≤ M₂)
    {u : X → F} {v : ℕ → X → F}
    (hDiff : ∀ j, AEStronglyMeasurable (v j - u) μ)
    (hLim : Tendsto (fun j => eLpNorm (v j - u) 2 μ) atTop (𝓝 0))
    (hE : ∀ j, (∫⁻ x, ‖A x (v j x)‖ₑ ^ 2 ∂μ) ≤ C * (∫⁻ x, ‖B x (v j x)‖ₑ ^ 2 ∂μ)) :
    (∫⁻ x, ‖A x (u x)‖ₑ ^ 2 ∂μ) ≤ (4 * C) * (∫⁻ x, ‖B x (u x)‖ₑ ^ 2 ∂μ) := by
  let T := fun j => eLpNorm (v j - u) 2 μ ^ 2
  let a := 2 * ENNReal.ofReal M₁ ^ 2
  let b := 2 * ENNReal.ofReal M₂ ^ 2
  let R := ∫⁻ x, ‖B x (u x)‖ₑ ^ 2 ∂μ
  have hT : Tendsto T atTop (𝓝 0) := by
    simpa [T, Function.comp_def] using (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hLim
  have hF : 2 * C * b + a ≠ ∞ := by
    dsimp only [a, b]
    finiteness
  have hlim := (ENNReal.Tendsto.const_mul hT (Or.inr hF) : Tendsto
    (fun j => (2 * C * b + a) * T j) atTop (𝓝 ((2 * C * b + a) * 0)))
  have hfin : Tendsto (fun j => (4 * C) * R + (2 * C * b + a) * T j) atTop (𝓝 ((4 * C) * R)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add hlim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hfin
  apply Eventually.of_forall
  intro j
  have he : u - v j = -(v j - u) := by abel
  have hL := lintegral_operator_sq_le hM₁ hA (u := u) (v := v j) (he.symm ▸ (hDiff j).neg)
  have hR := lintegral_operator_sq_le hM₂ hB (hDiff j)
  rw [he, eLpNorm_neg] at hL
  change _ ≤ 2 * _ + a * T j at hL
  change _ ≤ 2 * R + b * T j at hR
  calc
    _ ≤ _ := hL
    _ ≤ 2 * (C * (2 * R + b * T j)) + a * T j :=
      by gcongr; exact (hE j).trans (by gcongr)
    _ = _ := by ring

end LocalCalderon.Thm21.Geom.Energy
