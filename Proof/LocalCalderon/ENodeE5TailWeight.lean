module
public import Proof.LocalCalderon.ENodeE5Meas
import Proof.LocalCalderon.CutRegRadius
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem tail_weight (C : Collar n) {m : ℕ} {s ρ θ e p : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hp : 0 ≤ p) (he : p ≤ e - (θ - n) / 2)
    {Adom : Set (E n)} (hAdom : tsupport C.χ ⊆ Adom) (J a : E n → ℂ) :
    ∫⁻ y in D2 C m s ρ, ENNReal.ofReal (C.r m s y ^ e) * ‖J y‖ₑ ≤
      ENNReal.ofReal ((2 * ρ) ^ p) *
        (volume (D2 C m s ρ) ^ (1 / 2 : ℝ) *
          C.As2 m s θ Adom J a ^ (1 / 2 : ℝ)) := by
  let D := D2 C m s ρ
  let f := fun y => ENNReal.ofReal (C.r m s y ^ ((θ - n) / 2)) * ‖J y‖ₑ
  have hDm : MeasurableSet D := D2_meas _ _ _ _
  have hpt (y : E n) (hy : y ∈ D) :
      ENNReal.ofReal (C.r m s y ^ e) * ‖J y‖ₑ ≤ ENNReal.ofReal ((2 * ρ) ^ p) * f y := by
    let r := C.r m s y
    have hr : 0 < r := BG.Collar_r_pos C hs.1 y
    have hr1 : r ≤ 1 := (r_le_W0pow C hs hy.1).trans
      (pow_le_one₀ BG.W0_pos.le BG.W0_lt_one.le)
    have hr2 : r ≤ 2 * ρ := hy.2.2
    have hh : r ^ (e - (θ - n) / 2) ≤ (2 * ρ) ^ p :=
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 he).trans (Real.rpow_le_rpow hr.le hr2 hp)
    have heq : r ^ e = r ^ (e - (θ - n) / 2) * r ^ ((θ - n) / 2) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    have hmul := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh
      (Real.rpow_nonneg hr.le ((θ - n) / 2)))
    rw [← heq, ENNReal.ofReal_mul (Real.rpow_nonneg (show 0 ≤ 2 * ρ from hr.le.trans hr2) _)] at hmul
    simpa only [f, ← mul_assoc] using mul_le_mul' hmul (le_refl ‖J y‖ₑ)
  have hf2 (y : E n) :
      f y ^ 2 ≤ ENNReal.ofReal (C.r m s y ^ (θ - n)) * (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2) := by
    have hr := BG.Collar_r_pos C (m := m) hs.1 y
    have hpow : (C.r m s y ^ ((θ - n) / 2)) ^ 2 = C.r m s y ^ (θ - n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    simp only [f, mul_pow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ C.r m s y ^ ((θ - n) / 2)), hpow]
    gcongr
    exact self_le_add_right _ _
  calc
    _ ≤ ∫⁻ y in D, ENNReal.ofReal ((2 * ρ) ^ p) * f y := setLIntegral_mono' hDm hpt
    _ = ENNReal.ofReal ((2 * ρ) ^ p) * ∫⁻ y in D, f y := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
      gcongr
      refine (lintegral_le_sqrt_mul volume D hDm f).trans ?_
      gcongr
      calc
        ∫⁻ y in D, f y ^ 2 ≤ ∫⁻ y in Adom,
            ENNReal.ofReal (C.r m s y ^ (θ - n)) * (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2) :=
          (lintegral_mono hf2).trans (lintegral_mono_set ((D2_sub_tsupport _ _ _ _).trans hAdom))
        _ ≤ C.As2 m s θ Adom J a := by unfold Collar.As2; exact self_le_add_left _ _

end LocalCalderon.Thm21.Geom.E5
