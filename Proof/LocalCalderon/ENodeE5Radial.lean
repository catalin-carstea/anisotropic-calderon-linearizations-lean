module
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.ENodeE3Green
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem radial_scaling {r β : ℝ} (hr : 0 < r) :
    ∫⁻ x in ball (0 : E n) r, ENNReal.ofReal (‖x‖ ^ β) =
      ENNReal.ofReal (r ^ (β + n)) *
      ∫⁻ x in ball (0 : E n) 1, ENNReal.ofReal (‖x‖ ^ β) := by
  let f := (ball (0 : E n) 1).indicator (fun x => ENNReal.ofReal (‖x‖ ^ β))
  have hf : Measurable f :=
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const β)).indicator isOpen_ball.measurableSet
  have hm : Measurable (fun x : E n => r⁻¹ • x) := by fun_prop
  have h := lintegral_map (μ := (volume : Measure (E n))) hf hm
  rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne'), lintegral_smul_measure] at h
  simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos hr _), smul_eq_mul] at h
  have hpt (x : E n) : (ball (0 : E n) r).indicator (fun z => ENNReal.ofReal (‖z‖ ^ β)) x =
      ENNReal.ofReal (r ^ β) * f (r⁻¹ • x) := by
    have hn : ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hb : r⁻¹ • x ∈ ball (0 : E n) 1 ↔ x ∈ ball (0 : E n) r := by
      simp only [mem_ball, dist_zero_right, hn]
      rw [inv_mul_lt_iff₀ hr, mul_one]
    by_cases hx : x ∈ ball (0 : E n) r
    · simp only [f, indicator_of_mem hx, indicator_of_mem (hb.2 hx), hn]
      rw [Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg _), Real.inv_rpow hr.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
      congr 1
      field_simp [Real.rpow_pos_of_pos hr β |>.ne']
    · simp [f, hx, mt hb.1 hx]
  rw [← lintegral_indicator isOpen_ball.measurableSet, lintegral_congr hpt,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← Real.rpow_natCast, ← Real.rpow_add hr, lintegral_indicator isOpen_ball.measurableSet]

theorem alphaN_pos (n : ℕ) : 0 < alphaN n := by
  unfold alphaN
  split <;> norm_num

theorem green_column_ball (hn : 2 ≤ n) (C : Collar n) {CG : ℝ} {G : P n → ℂ}
    (hG : C.GreenBd CG G) {y : E n} (hy : y ∈ C.Ω) {r : ℝ} (hr : 0 < r)
    (hsub : ball y r ⊆ C.Ω) :
    ∫⁻ x in ball y r, ‖G (x,y)‖ₑ ≤
      ENNReal.ofReal CG * ENNReal.ofReal (r ^ (2 * alphaN n)) *
      ∫⁻ x in ball (0 : E n) 1, ENNReal.ofReal (‖x‖ ^ (2 * alphaN n - n)) := by
  have hn' : 1 ≤ n := by omega
  let := e3_nontrivial hn'
  let β := 2 * alphaN n - n
  have hne : ∀ᵐ x ∂(volume.restrict (ball y r)), x ≠ y :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y))
  calc
    _ ≤ ∫⁻ x in ball y r, ENNReal.ofReal CG * ENNReal.ofReal (‖x - y‖ ^ β) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hne, ae_restrict_mem isOpen_ball.measurableSet] with x hxy hx
      obtain ⟨_, h⟩ := hG.1 x (hsub hx) y hy hxy
      rw [← ofReal_norm, ← ENNReal.ofReal_mul' (Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (h.trans' (le_add_of_nonneg_right (by positivity)))
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        e3_lintegral_ball_translate (fun z => ENNReal.ofReal (‖z‖ ^ β)) y r, radial_scaling hr, ← mul_assoc]
      have hex : β + (n : ℝ) = 2 * alphaN n := by dsimp [β]; ring
      rw [hex]

end LocalCalderon.Thm21.Geom.E5
