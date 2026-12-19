module

public import Proof.LocalCalderon.GreenBdSmoothJet
public import Proof.LocalCalderon.GreenBdSmoothLift
public import Proof.LocalCalderon.GreenBdSmoothBasis
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff ENNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The sum of the norms of the derivatives of `w` of order at most `j`. -/
def Qf (w : E n → ℂ) (j : ℕ) (z : E n) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i w z‖

theorem Qf_nonneg (w : E n → ℂ) (j : ℕ) (z : E n) : 0 ≤ Qf w j z :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_Qf (w : E n → ℂ) {i j : ℕ} (h : i ≤ j) (z : E n) :
    ‖iteratedFDeriv ℝ i w z‖ ≤ Qf w j z :=
  Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i w z‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem Qf_mono (w : E n → ℂ) {i j : ℕ} (h : i ≤ j) (z : E n) : Qf w i z ≤ Qf w j z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => norm_nonneg _

theorem Qf_succ (w : E n → ℂ) (j : ℕ) (z : E n) :
    Qf w (j + 1) z = Qf w j z + ‖iteratedFDeriv ℝ (j + 1) w z‖ := by
  simp [Qf, Finset.sum_range_succ]

theorem memLp_of_continuousOn_closedBall {f : E n → ℝ} {R R' : ℝ} (hR : R ≤ R')
    (hf : ContinuousOn f (closedBall (0 : E n) R')) :
    MemLp f p (volume.restrict (ball (0 : E n) R)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : E n) R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hsub : ball (0 : E n) R ⊆ closedBall (0 : E n) R' :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hR)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E n) R').exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_closedBall).mono_measure
    (Measure.restrict_mono hsub le_rfl)) C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using hC x (hsub hx)

theorem continuousOn_iteratedFDeriv_ball {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S)
    (hw : ContDiffOn ℝ ∞ w S) (i : ℕ) : ContinuousOn (iteratedFDeriv ℝ i w) S := fun z hz =>
  ((hw.contDiffAt (hS.mem_nhds hz)).iteratedFDeriv_right (m := 0) (i := i)
    (by simp)).continuousAt.continuousWithinAt

theorem memLp_Qf {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S) (hw : ContDiffOn ℝ ∞ w S)
    {R R' : ℝ} (hR : R ≤ R') (hRS : closedBall (0 : E n) R' ⊆ S) (j : ℕ) :
    MemLp (Qf w j) p (volume.restrict (ball (0 : E n) R)) := by
  refine memLp_of_continuousOn_closedBall hR ?_
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact (continuousOn_iteratedFDeriv_ball hS hw i).norm.mono hRS

theorem memLp_norm_iteratedFDeriv {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S)
    (hw : ContDiffOn ℝ ∞ w S) {R R' : ℝ} (hR : R ≤ R') (hRS : closedBall (0 : E n) R' ⊆ S)
    (j : ℕ) : MemLp (fun z => ‖iteratedFDeriv ℝ j w z‖) p (volume.restrict (ball (0 : E n) R)) :=
  memLp_of_continuousOn_closedBall hR
    ((continuousOn_iteratedFDeriv_ball hS hw j).norm.mono hRS)

/-- Radii may be shrunk. -/
theorem lpNorm_Qf_mono_radius {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S)
    (hw : ContDiffOn ℝ ∞ w S) {r R R' : ℝ} (hr : r ≤ R) (hR : R ≤ R')
    (hRS : closedBall (0 : E n) R' ⊆ S) (j : ℕ) :
    lpNorm (Qf w j) p (volume.restrict (ball (0 : E n) r)) ≤
      lpNorm (Qf w j) p (volume.restrict (ball (0 : E n) R)) :=
  lpNorm_mono_measure (memLp_Qf hS hw hR hRS j) (Measure.restrict_mono (ball_subset_ball hr) le_rfl)

end LocalCalderon.Thm21.GB.SM
