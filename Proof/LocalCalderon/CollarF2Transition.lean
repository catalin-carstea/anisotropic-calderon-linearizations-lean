module

public import Proof.LocalCalderon.CollarF2Closing
import Mathlib.Tactic
import Proof.LocalCalderon.CollarF2b
import Proof.LocalCalderon.CollarF2bGeom
import Proof.LocalCalderon.ENodeE5Meas
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarBG

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set Filter MeasureTheory ENNReal

/-- The scalar weight of the zeroth-order kernel norm after the transition
volume and the pointwise intermediate-annulus bound are inserted. -/
theorem transition_weight (n : ℕ) {r : ℝ} (hr : 0 < r) :
    let z := r ^ (1 / 18 : ℝ)
    let k : ℝ := n - 1 / 2
    (z / r) ^ k * z ^ (-4 : ℝ) * z ^ (n : ℝ) * (z ^ (-(n : ℝ))) ^ 2 =
      r ^ (1 / 4 - n : ℝ) := by
  dsimp only
  set z := r ^ (1 / 18 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hr _
  set k : ℝ := n - 1 / 2
  rw [Real.div_rpow hz.le hr.le, div_eq_mul_inv, ← Real.rpow_neg hr.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hz.le]
  calc
    _ = r ^ (-k) * (((z ^ k * z ^ (-4 : ℝ)) * z ^ (n : ℝ)) *
        z ^ (-(n : ℝ) * (2 : ℕ))) := by ring
    _ = r ^ (-k) * z ^ (k - n - 4) := by
      rw [← Real.rpow_add hz, ← Real.rpow_add hz, ← Real.rpow_add hz]
      congr 2
      ring
    _ = _ := by
      rw [show z = r ^ (1 / 18 : ℝ) from rfl, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1
      dsimp [k]
      ring

/-- Squaring a sum with a universal constant, including infinite values. -/
theorem square_add_le (u v : ℝ≥0∞) : (u + v) ^ 2 ≤ 4 * (u ^ 2 + v ^ 2) := by
  let q := max u v
  have hq : u + v ≤ 2 * q := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc
    _ ≤ (2 * q) ^ 2 := pow_le_pow_left hq 2
    _ = 4 * q ^ 2 := by rw [mul_pow]; norm_num
    _ ≤ _ := by
      have heq : q ^ 2 = max (u ^ 2) (v ^ 2) :=
        (show Monotone (fun z : ℝ≥0∞ => z ^ 2) from fun _ _ h => pow_le_pow_left h 2).map_max
      rw [heq]
      exact mul_le_mul le_rfl (max_le (le_self_add) (le_add_self)) bot_le bot_le


/-- In one center slice, the intermediate-annulus kernel estimate contributes
only a lower-order trace term and a weighted one-value term. -/
theorem transition_slice {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (n : ℕ) {r CH V : ℝ} (hr : 0 < r) (hCH : 0 ≤ CH) (hV : 0 ≤ V)
    (F : X → ℝ≥0∞) (a M2 : ℝ≥0∞)
    (hvol : μ univ ≤ ENNReal.ofReal (V * (r ^ (1 / 18 : ℝ)) ^ (n : ℝ)))
    (hF : ∀ᵐ x ∂μ, F x ≤ ENNReal.ofReal (CH * (r ^ (1 / 18 : ℝ)) ^ (-(n : ℝ))) *
      (a + ENNReal.ofReal (r ^ ((n : ℝ) / 2)) * M2 ^ (1 / 2 : ℝ))) :
    let z := r ^ (1 / 18 : ℝ)
    let k : ℝ := n - 1 / 2
    (∫⁻ x, ENNReal.ofReal ((z / r) ^ k * z ^ (-4 : ℝ)) * F x ^ 2 ∂μ) ≤
      ENNReal.ofReal (4 * CH ^ 2 * V) *
        (ENNReal.ofReal (r ^ (1 / 4 - n : ℝ)) * a ^ 2 +
          ENNReal.ofReal (r ^ (1 / 4 : ℝ)) * M2) := by
  dsimp only
  set z := r ^ (1 / 18 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos hr _
  set k : ℝ := n - 1 / 2
  set w := ENNReal.ofReal ((z / r) ^ k * z ^ (-4 : ℝ))
  set h := ENNReal.ofReal (CH * z ^ (-(n : ℝ)))
  set R := ENNReal.ofReal (r ^ ((n : ℝ) / 2))
  have hroot : (M2 ^ (1 / 2 : ℝ)) ^ 2 = M2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hR : R ^ 2 = ENNReal.ofReal (r ^ (n : ℝ)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 2
    push_cast
    ring
  have hae : ∀ᵐ x ∂μ, w * F x ^ 2 ≤
      w * (h ^ 2 * (4 * (a ^ 2 + ENNReal.ofReal (r ^ (n : ℝ)) * M2))) := by
    filter_upwards [hF] with x hx
    apply mul_le_mul le_rfl _ bot_le bot_le
    calc
      _ ≤ (h * (a + R * M2 ^ (1 / 2 : ℝ))) ^ 2 := pow_le_pow_left hx 2
      _ = h ^ 2 * (a + R * M2 ^ (1 / 2 : ℝ)) ^ 2 := mul_pow _ _ _
      _ ≤ _ := by
        apply mul_le_mul le_rfl _ bot_le bot_le
        simpa only [mul_pow, hR, hroot] using square_add_le a (R * M2 ^ (1 / 2 : ℝ))
  have hcoef :
      w * (h ^ 2 * 4) * ENNReal.ofReal (V * z ^ (n : ℝ)) =
        ENNReal.ofReal (4 * CH ^ 2 * V) * ENNReal.ofReal (r ^ (1 / 4 - n : ℝ)) := by
    dsimp only [w, h]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat (n := 4)]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_pow]
    have hw := transition_weight n hr
    change (z / r) ^ k * z ^ (-4 : ℝ) * z ^ (n : ℝ) *
      (z ^ (-(n : ℝ))) ^ 2 = r ^ (1 / 4 - n : ℝ) at hw
    rw [← hw]
    ring
  calc
    _ ≤ ∫⁻ _, w * (h ^ 2 * (4 * (a ^ 2 + ENNReal.ofReal (r ^ (n : ℝ)) * M2))) ∂μ :=
      lintegral_mono_ae hae
    _ = w * (h ^ 2 * 4) * μ univ * (a ^ 2 + ENNReal.ofReal (r ^ (n : ℝ)) * M2) := by
      rw [lintegral_const]
      ac_rfl
    _ ≤ w * (h ^ 2 * 4) * ENNReal.ofReal (V * z ^ (n : ℝ)) *
        (a ^ 2 + ENNReal.ofReal (r ^ (n : ℝ)) * M2) := by gcongr
    _ = _ := by
      rw [hcoef, mul_assoc, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add hr]
      congr 4
      ring


open LocalCalderon.Thm21

/-- The integrated transition estimate from (c), before the two terms of the
center integral are split. -/
theorem transition_of_traceC {n : ℕ} (K : ℕ → ℝ) (CH : ℝ) :
    ∃ D ≥ 0, ∀ (C : Collar n), C.Bounded K → ∀ (m : ℕ) (s : ℝ), 0 < s →
      ∀ (H : P n → ℂ) (a : E n → ℂ), C.TraceC m s CH H a →
      (∫⁻ p in C.midP m s, ENNReal.ofReal (C.χ p.2 ^ 2) *
        ENNReal.ofReal ((C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
          C.z m s p.2 ^ (-4 : ℝ)) * ‖H p‖ₑ ^ 2) ≤
        ENNReal.ofReal D * ∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) *
          (ENNReal.ofReal (C.r m s y ^ (1 / 4 - n : ℝ)) * ‖a y‖ₑ ^ 2 +
            ENNReal.ofReal (C.r m s y ^ (1 / 4 : ℝ)) * C.M2 m s H y) := by
  by_cases hK : 0 < K 0
  · let V := (3 / F2b.aK K) ^ n * (volume (Metric.ball (0 : E n) 1)).toReal
    let Cpos := max CH 0
    have hV : 0 ≤ V := by
      have := F2b.aK_pos hK
      dsimp [V]
      positivity
    let D := 4 * Cpos ^ 2 * V
    refine ⟨D, by dsimp [D]; positivity, fun C hC m s hs H a hca => ?_⟩
    let W (y : E n) :=
      ENNReal.ofReal ((C.z m s y / C.r m s y) ^ ((n : ℝ) - 1 / 2) * C.z m s y ^ (-4 : ℝ))
    let A (y : E n) : Set (E n) :=
      {x | ENNReal.ofReal (C.z m s y / 2) < C.ed x y ∧ C.ed x y < ENNReal.ofReal (3 * C.z m s y)}
    let f (p : P n) := ENNReal.ofReal (C.χ p.2 ^ 2) * W p.2 * ‖H p‖ₑ ^ 2
    have hA (y : E n) : MeasurableSet (A y) := by
      have h := C.enode_ed_measurable.comp (measurable_id.prodMk (measurable_const (a := y)))
      exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)
    have hp := (ae_restrict_iff' (C.midP_measurableSet m s)).1 hca
    have hp' := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp
    have hslice : ∀ᵐ y : E n, ∀ᵐ x : E n, (x,y) ∈ C.midP m s →
        ‖H (x,y)‖ₑ ≤ ENNReal.ofReal (CH * C.z m s y ^ (-(n : ℝ))) *
          (‖a y‖ₑ + ENNReal.ofReal (C.r m s y ^ ((n : ℝ) / 2)) *
            C.M2 m s H y ^ (1 / 2 : ℝ)) := Measure.ae_ae_of_ae_prod hp'
    have hvol (y : E n) : volume (A y) ≤ ENNReal.ofReal (V * C.z m s y ^ (n : ℝ)) := by
      have hz : 0 < C.z m s y := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs _) _
      have ha := F2b.aK_pos hK
      have hsub : A y ⊆ Metric.ball y (3 * C.z m s y / F2b.aK K) := by
        intro x hx
        have hb := F2b.ed_ge_euc C (F2b.lK_pos hK) (F2b.ellip K hK C hC).1 x y
        have hl := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 (hb.trans_lt hx.2)
        exact Metric.mem_ball.2 (by
          rwa [dist_eq_norm, lt_div_iff₀ ha, mul_comm] )
      refine (measure_mono hsub).trans_eq ?_
      rw [Measure.addHaar_ball_of_pos volume y (by positivity), finrank_euclideanSpace_fin]
      rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)).ne,
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast]
      congr 1
      rw [show 3 * C.z m s y / F2b.aK K = (3 / F2b.aK K) * C.z m s y by ring, mul_pow]
      dsimp [V]
      ring
    have hpoint : ∀ᵐ y ∂(volume.restrict C.Y),
        (∫⁻ x in A y, W y * ‖H (x,y)‖ₑ ^ 2) ≤ ENNReal.ofReal D *
          (ENNReal.ofReal (C.r m s y ^ (1 / 4 - n : ℝ)) * ‖a y‖ₑ ^ 2 +
            ENNReal.ofReal (C.r m s y ^ (1 / 4 : ℝ)) * C.M2 m s H y) := by
      filter_upwards [ae_restrict_of_ae hslice, ae_restrict_mem C.Y_compact.measurableSet] with y hy hyY
      have hbnd : ∀ᵐ x ∂(volume.restrict (A y)),
          ‖H (x,y)‖ₑ ≤ ENNReal.ofReal (Cpos * C.z m s y ^ (-(n : ℝ))) *
            (‖a y‖ₑ + ENNReal.ofReal (C.r m s y ^ ((n : ℝ) / 2)) *
              C.M2 m s H y ^ (1 / 2 : ℝ)) := by
        apply (ae_restrict_iff' (hA y)).2
        filter_upwards [hy] with x hx hxA
        exact (hx ⟨hyY, hxA.1, hxA.2⟩).trans
          (mul_le_mul (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Real.rpow_nonneg (BG.Collar_r_pos C hs y).le _) _))) le_rfl bot_le bot_le)
      apply transition_slice n (BG.Collar_r_pos C hs y) (le_max_right _ _) hV
        (fun x => ‖H (x,y)‖ₑ) _ _ (by simpa only [Measure.restrict_apply_univ, Collar.z] using hvol y) hbnd
    change ∫⁻ p in C.midP m s, f p ≤ _
    rw [← lintegral_indicator (C.midP_measurableSet m s)]
    refine (E5.lintegral_swap_le _).trans ?_
    have hi (y : E n) : (∫⁻ x, (C.midP m s).indicator f (x,y)) =
        C.Y.indicator (fun y => ENNReal.ofReal (C.χ y ^ 2) *
          ∫⁻ x in A y, W y * ‖H (x,y)‖ₑ ^ 2) y := by
      by_cases hy : y ∈ C.Y
      · rw [indicator_of_mem hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_indicator (hA y)]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ A y
        · have hp : (x,y) ∈ C.midP m s := ⟨hy, hx.1, hx.2⟩
          simp [hx, hp, f, mul_assoc]
        · have hp : (x,y) ∉ C.midP m s := fun h => hx h.2
          simp [hx, hp]
      · rw [indicator_of_notMem hy]
        have hn (x : E n) : (x,y) ∉ C.midP m s := fun h => hy h.1
        simp [hn]
    simp_rw [hi]
    rw [lintegral_indicator C.Y_compact.measurableSet, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hpoint] with y hy
    exact (mul_le_mul le_rfl hy bot_le bot_le).trans_eq (by ac_rfl)
  · exact ⟨0, le_rfl, fun C hC => (hK (D4Local.K0_pos C hC)).elim⟩

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.transition_weight
#print axioms LocalCalderon.Thm21.Geom.Trace.transition_slice

#print axioms LocalCalderon.Thm21.Geom.Trace.transition_of_traceC
