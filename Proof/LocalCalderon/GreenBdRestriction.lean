module

public import Proof.LocalCalderon.GreenBdScale
public import Proof.LocalCalderon.GreenBdAlpha
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set MeasureTheory Metric
open scoped ENNReal

variable {n : ℕ}

/-- The small-ball restriction power extracted from Hölder and Euclidean volume. -/
theorem ball_l2_le_lp {F : Type*} [NormedAddCommGroup F] (hn : 0 < n)
    {q : ℝ≥0∞} (hq : 2 ≤ q) {S : Set (E n)} {x : E n} {r : ℝ}
    (hr : 0 < r) (hB : ball x r ⊆ S) {u : E n → F}
    (hu : MemLp u q (volume.restrict S)) :
    (eLpNorm u 2 (volume.restrict (ball x r))).toReal ≤
      ((volume : Measure (E n)).real (ball 0 1)) ^ (1 / 2 - 1 / q.toReal) *
        r ^ ((n : ℝ) * (1 / 2 - 1 / q.toReal)) * (eLpNorm u q (volume.restrict S)).toReal := by
  let μ := (volume : Measure (E n)).restrict (ball x r)
  let a : ℝ := 1 / 2 - 1 / q.toReal
  have hμ : μ ≤ volume.restrict S := Measure.restrict_mono hB le_rfl
  have huB := hu.mono_measure hμ
  have hs : μ univ = volume (ball x r) := Measure.restrict_apply_univ _
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq huB.aestronglyMeasurable
  rw [hs, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h
  change eLpNorm u 2 μ ≤ eLpNorm u q μ * volume (ball x r) ^ a at h
  have hv : 0 < (volume : Measure (E n)) (ball x r) := measure_ball_pos _ _ hr
  have hvf : volume (ball x r) ≠ ⊤ := measure_ball_lt_top.ne
  have hvaf : volume (ball x r) ^ a ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hv.ne' hvf
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top huB.eLpNorm_lt_top.ne hvaf) h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at ht
  change _ ≤ (eLpNorm u q μ).toReal * ((volume : Measure (E n)).real (ball x r)) ^ a at ht
  rw [volume_real_ball hn x hr, Real.mul_rpow (pow_nonneg hr.le _) measureReal_nonneg,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le] at ht
  refine ht.trans ?_
  let V := ((volume : Measure (E n)).real (ball 0 1)) ^ a
  let R := r ^ ((n : ℝ) * a)
  change (eLpNorm u q μ).toReal * (R * V) ≤ V * R * (eLpNorm u q (volume.restrict S)).toReal
  calc
    _ = V * R * (eLpNorm u q μ).toReal := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono hu.eLpNorm_lt_top.ne (eLpNorm_mono_measure u hμ))
      (mul_nonneg (Real.rpow_nonneg measureReal_nonneg _) (Real.rpow_nonneg hr.le _))

/-- In dimension two use (q=4); in higher dimensions the critical Sobolev
exponent has reciprocal ((n-2)/(2n)). Both give the manuscript's power. -/
theorem restriction_power_eq_alpha (hn : 2 ≤ n) {q : ℝ≥0∞}
    (hq : 1 / q.toReal = if 3 ≤ n then ((n : ℝ) - 2) / (2 * n) else 1 / 4) :
    (n : ℝ) * (1 / 2 - 1 / q.toReal) = alpha n := by
  rw [hq, alpha]
  split_ifs with hn3
  · have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
    ring
  · have he : n = 2 := by omega
    norm_num [he]

end LocalCalderon.Thm21.GB
