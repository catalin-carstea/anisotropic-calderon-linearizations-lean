module

public import Proof.LocalCalderon.GreenBdBall
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Metric Set TopologicalSpace TauCeti
open LocalCalderon.Thm21.Cross
open scoped ENNReal

variable {n : ℕ}

/-- For (0<r≤1), the Dirichlet inverse power (r^2) is sufficient in both
dimension regimes of the Green estimate. -/
theorem dirichlet_power_le_green_power {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r ^ 2 ≤ r ^ (2 * alpha n) := by
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge hr hr1
  unfold alpha
  split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
/-- The actual small-ball transpose Dirichlet inverse has the required block
bound on any two subsets of the ball, using zero extension and restriction. -/
theorem dirichlet_restricted_block (i₀ : Fin n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C ≥ (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ y ∈ K, ∀ r ∈ Ioo 0 r₀,
      ∃ R : Lp ℂ 2 (volume.restrict (Metric.ball y r)) →L[ℂ] Lp ℂ 2 (volume.restrict (Metric.ball y r)),
        (∀ f χ, TestFn (Metric.ball y r) χ →
          (∫ z in Metric.ball y r, R f z * L.app χ z) = ∫ z in Metric.ball y r, f z * χ z) ∧
        ∀ {A B : Set (E n)} (hA : A ⊆ Metric.ball y r) (hB : B ⊆ Metric.ball y r)
          (hBm : MeasurableSet B) (f : Lp ℂ 2 (volume.restrict B)),
          ‖Lp.restrictOfSubsetL hA
            (R (extendByZeroLpₗᵢ ℂ volume hBm.nullMeasurableSet hB f))‖ ≤
              C * r ^ (2 * alpha n) * ‖f‖ := by
  obtain ⟨C, hC, ρ, hρ, hR⟩ := uniform_ball_right_inverse_norm i₀ hL hK hKU
  refine ⟨C, hC, min ρ 1, lt_min hρ one_pos, ?_⟩
  intro y hy r hr
  obtain ⟨R, hRnorm, hRight⟩ := hR y hy r hr.1 (hr.2.trans_le (min_le_left _ _))
  refine ⟨R, hRight, ?_⟩
  intro A B hA hB hBm f
  let v := extendByZeroLpₗᵢ ℂ volume hBm.nullMeasurableSet hB f
  let P : Lp ℂ 2 (volume.restrict (Metric.ball y r)) →L[ℝ] Lp ℂ 2 (volume.restrict A) :=
    Lp.restrictOfSubsetL hA
  have hP : ‖P‖ ≤ 1 := Lp.norm_restrictOfSubsetL_le hA
  change ‖P (R v)‖ ≤ _
  calc
    ‖P (R v)‖ ≤ 1 * ‖R v‖ := P.le_of_opNorm_le hP _
    _ ≤ (C * r ^ 2) * ‖v‖ := by simpa only [one_mul] using R.le_of_opNorm_le hRnorm v
    _ ≤ C * r ^ (2 * alpha n) * ‖f‖ := by
      rw [show ‖v‖ = ‖f‖ from (extendByZeroLpₗᵢ ℂ volume hBm.nullMeasurableSet hB).norm_map f]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (dirichlet_power_le_green_power hr.1 (hr.2.le.trans (min_le_right _ _))) hC) (norm_nonneg _)

end LocalCalderon.Thm21.GB
