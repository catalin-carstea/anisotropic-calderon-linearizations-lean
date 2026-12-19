module

public import Proof.LocalCalderon.CollarF2FromOuter
public import Proof.LocalCalderon.CollarF2Transition
import Proof.LocalCalderon.ENodeGlueDistance
import Proof.LocalCalderon.CollarD4Jets
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set MeasureTheory ENNReal
open LocalCalderon.Thm21

variable {n : ℕ}

/-- The transition integral left by the product-energy and Caccioppoli steps. -/
noncomputable def transitionIntegral (C : Collar n) (m : ℕ) (s : ℝ) (H : P n → ℂ) : ℝ≥0∞ :=
  ∫⁻ p in C.midP m s, ENNReal.ofReal (C.χ p.2 ^ 2) *
    ENNReal.ofReal ((C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
      C.z m s p.2 ^ (-4 : ℝ)) * ‖H p‖ₑ ^ 2

/-- Reduce the trace proof to (outer) with constants explicit in the
intermediate-annulus and energy bounds. -/
theorem outer_after_transition {K : ℕ → ℝ} {CH : ℝ} :
    ∃ Dt : ℝ, 0 ≤ Dt ∧ ∀ (C : Collar n), C.Bounded K →
    ∀ (m : ℕ) (s θ B D : ℝ), s ∈ Ioc (0 : ℝ) 1 → θ ≤ 1 / 4 → 0 ≤ B → 0 ≤ D →
    ∀ (H : P n → ℂ) (Adom : Set (E n)), tsupport C.χ ⊆ Adom →
    ∀ (J a : E n → ℂ), AEMeasurable a (volume.restrict C.Y) → C.TraceC m s CH H a →
    ((∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
      ENNReal.ofReal B * C.As2 m s θ Adom J a + ENNReal.ofReal D * transitionIntegral C m s H) →
    OuterAfterTransition C m s θ (B + D * Dt) (D * Dt) H Adom J a := by
  obtain ⟨Dt, hDt, htrans⟩ := transition_of_traceC (n := n) K CH
  refine ⟨Dt, hDt, fun C hC m s θ B D hs hθ hB hD H Adom hAdom J a ha hc houter => ?_⟩
  let χ2 := fun y => ENNReal.ofReal (C.χ y ^ 2)
  let R := fun (t : ℝ) (y : E n) => ENNReal.ofReal (C.r m s y ^ t)
  let fa := fun y => χ2 y * (R (1 / 4 - n) y * ‖a y‖ₑ ^ 2)
  let fm := fun y => χ2 y * (R (1 / 4) y * C.M2 m s H y)
  let A := C.As2 m s θ Adom J a
  have hfa : AEMeasurable fa (volume.restrict C.Y) := by
    have hχ : Measurable χ2 := (ENNReal.continuous_ofReal.comp (C.χ_smooth.continuous.pow _)).measurable
    have hr := (C.enode_r_continuousOn m s).aemeasurable (μ := volume) C.Y_compact.measurableSet
    exact hχ.aemeasurable.mul (((hr.pow_const (1 / 4 - n : ℝ)).ennreal_ofReal).mul
      (ha.eNorm.pow_const _))
  have hY₁ (y : E n) (hy : y ∈ C.Y) : C.r m s y ≤ 1 := by
    rw [BG.Collar_r_eq C hs.1]
    exact pow_le_one₀ (RadiusAux.wS_pos s _ hs.1).le
      ((BG.wS_le_W0 hs.1 hs.2 (D4Local.t_le_of_mem_Y C hy)).trans BG.W0_lt_one.le)
  have hfaA : (∫⁻ y in C.Y, fa y) ≤ A := by
    let S := tsupport C.χ
    have hS : MeasurableSet S := (isClosed_tsupport _).measurableSet
    have hSY : S ⊆ C.Y := C.χ_supp.trans interior_subset
    have hcut : (∫⁻ y in C.Y, fa y) = ∫⁻ y in S, fa y := by
      rw [← lintegral_indicator C.Y_compact.measurableSet, ← lintegral_indicator hS]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ S
      · simp [hy, hSY hy]
      · by_cases hy' : y ∈ C.Y
        · simp [hy, hy', fa, χ2, image_eq_zero_of_notMem_tsupport hy]
        · simp [hy, hy']
    rw [hcut]
    refine le_trans ?_ (le_add_self)
    refine le_trans ?_ (lintegral_mono_set hAdom)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with y hy
    have hχ := C.χ_range y
    have hχ1 : χ2 y ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hχ.1, hχ.2])
    have hr : R (1 / 4 - n) y ≤ R (θ - n) y :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge (BG.Collar_r_pos C hs.1 y)
        (hY₁ y (hSY hy)) (by linarith))
    exact (mul_le_mul hχ1 (mul_le_mul hr le_add_self bot_le bot_le) bot_le bot_le).trans_eq
      (one_mul _)
  have hmid : transitionIntegral C m s H ≤ ENNReal.ofReal Dt *
      ((∫⁻ y in C.Y, fa y) + ∫⁻ y in C.Y, fm y) := by
    refine (htrans C hC m s hs.1 H a hc).trans_eq ?_
    simp only [χ2, R, fa, fm, mul_add]
    rw [← mul_add]
    congr 1
    exact lintegral_add_left' hfa fm
  let X := fun y => χ2 y * C.M2 m s H y
  have hmove : ENNReal.ofReal (D * Dt) * (∫⁻ y in C.Y, fm y) =
      ∫⁻ y in C.Y, ENNReal.ofReal ((D * Dt) * C.r m s y ^ (1 / 4 : ℝ)) * X y := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (mul_nonneg hD hDt)]
    dsimp [X, fm, R]
    ac_rfl
  unfold OuterAfterTransition
  have hscaled : ENNReal.ofReal D * transitionIntegral C m s H ≤ ENNReal.ofReal (D * Dt) *
      (A + ∫⁻ y in C.Y, fm y) := by
    rw [ENNReal.ofReal_mul hD, mul_assoc]
    exact mul_le_mul le_rfl (hmid.trans
      (mul_le_mul le_rfl (add_le_add hfaA le_rfl) bot_le bot_le)) bot_le bot_le
  calc
    _ ≤ ENNReal.ofReal B * A + ENNReal.ofReal D * transitionIntegral C m s H := houter
    _ ≤ ENNReal.ofReal B * A + ENNReal.ofReal (D * Dt) * (A + ∫⁻ y in C.Y, fm y) :=
      add_le_add le_rfl hscaled
    _ = _ := by rw [mul_add, ← add_assoc, ← add_mul, ← ENNReal.ofReal_add hB (mul_nonneg hD hDt), hmove]

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.outer_after_transition
