module

public import Proof.LocalCalderon.GreenBdRows
import Proof.LocalCalderon.GreenBdShell
import Proof.LocalCalderon.InteriorH2
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter _root_.Metric
open scoped ENNReal

variable {n : ℕ}

/-- Integrating a uniform row estimate over a ball supplies the missing
half-volume power in the product mass. -/
theorem rectangle_mass_of_rows (hn : 0 < n) {x : E n} {r : ℝ} (hr : 0 < r)
    {B : Set (E n)} (hB : IsCompact B) {g : P n → ℂ}
    (hg : ContinuousOn g (closedBall x r ×ˢ B)) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ a ∈ ball x r, eLpNorm (fun z => g (a, z)) 2 (volume.restrict B) ≤ ENNReal.ofReal M) :
    Real.sqrt (∫ p in ball x r ×ˢ B, ‖g p‖ ^ 2) ≤
      Real.sqrt ((volume : Measure (E n)).real (ball 0 1)) * r ^ ((n : ℝ) / 2) * M := by
  let A := ball x r
  let μ := (volume : Measure (E n)).restrict A
  let ν := (volume : Measure (E n)).restrict B
  let q := fun p => ‖g p‖ ^ 2
  have hGc := (isCompact_closedBall x r).prod hB
  have hi : Integrable q (μ.prod ν) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hg.norm.pow 2).integrableOn_compact hGc).mono_set (prod_mono ball_subset_closedBall Subset.rfl)
  have hinner : ∀ᵐ a ∂μ, (∫ z, q (a, z) ∂ν) ≤ M ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball (μ := (volume : Measure (E n)))] with a ha
    have hc : ContinuousOn (fun z => g (a, z)) B :=
      hg.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz =>
        show (a, z) ∈ closedBall x r ×ˢ B from ⟨ball_subset_closedBall ha, hz⟩)
    obtain ⟨N, hN⟩ := hB.exists_bound_of_continuousOn hc
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
    have hm : MemLp (fun z => g (a, z)) 2 ν :=
      MemLp.of_bound (hc.aestronglyMeasurable hB.measurableSet) N
        ((ae_restrict_mem hB.measurableSet).mono hN)
    change (∫ z, ‖g (a, z)‖ ^ 2 ∂ν) ≤ M ^ 2
    rw [int_sq_eq_gen hm]
    apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ 2
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow a ha)).trans_eq
      (ENNReal.toReal_ofReal hM)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hle : (∫ p, q p ∂μ.prod ν) ≤ M ^ 2 * (volume : Measure (E n)).real A := by
    rw [integral_prod _ hi]
    refine (integral_mono_ae hi.integral_prod_left (integrable_const (M ^ 2)) hinner).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
    simp [μ, Measure.real]
  change (∫ p, q p ∂((volume : Measure (E n)).restrict A).prod (volume.restrict B)) ≤ _ at hle
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hle
  refine (Real.sqrt_le_sqrt hle).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM, volume_real_ball hn x hr,
    Real.sqrt_mul (pow_nonneg hr.le _)]
  have hp : Real.sqrt (r ^ n) = r ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hp]
  ring

end LocalCalderon.Thm21.GB
