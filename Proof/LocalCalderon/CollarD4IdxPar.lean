module

public import Proof.LocalCalderon.CollarD4XFrame
import Proof.LocalCalderon.CollarD4IdxCalc
import TauCeti.Analysis.ODE.DysonSeries
import Mathlib

-- Adapted from Proof/LocalCalderon/CollarD4XFrame.lean (anisotropic-calderon-linearizations)

/-! # D4 index bound: parallel fields with prescribed value at any time -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D4X
open scoped ContDiff
variable {n : ℕ}

theorem exists_parallel (G : MetricField n) (c : ℝ → E n) {t0 : ℝ} (ht0 : t0 ∈ Icc (0 : ℝ) 1)
    (hcont : ∀ W : E n, ContinuousOn (fun t => chr G (c t) (deriv c t) W) (Icc 0 1)) (v : E n) :
    ∃ Z : ℝ → E n, ContDiff ℝ 1 Z ∧
      (∀ t ∈ Icc (0 : ℝ) 1, deriv Z t + chr G (c t) (deriv c t) (Z t) = 0) ∧ Z t0 = v := by
  let pr : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hpr : Continuous pr := continuous_subtypeVal.comp continuous_projIcc
  have hprm : ∀ t, pr t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hpr_eq : ∀ t ∈ Icc (0 : ℝ) 1, pr t = t := fun t ht => by
    simp [pr, projIcc_of_mem _ ht]
  let A : ℝ → E n →L[ℝ] E n := fun t => -chrL G (c (pr t)) (deriv c (pr t))
  have hA : Continuous A := by
    refine continuous_clm_apply.mpr fun W => ?_
    have he : (fun x => A x W) = -((fun t => chr G (c t) (deriv c t) W) ∘ pr) := by
      funext x; simp [A, chrL_apply]
    rw [he]
    exact ((hcont W).comp_continuous hpr hprm).neg
  let B : ℝ → E n →L[ℝ] E n := fun s => A (s + t0)
  have hB : Continuous B := hA.comp (continuous_id.add continuous_const)
  let Z : ℝ → E n := fun t => TauCeti.dysonSeriesLeft B (t - t0) v
  have hZ : ∀ t, HasDerivAt Z (A t (Z t)) t := by
    intro t
    have := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hB v (t - t0)).scomp t
      ((hasDerivAt_id t).sub_const t0)
    simpa [B, Function.comp_def, Z] using this
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ t).continuousAt
  have hdZ : deriv Z = fun t => A t (Z t) := funext fun t => (hZ t).deriv
  have hZ1 : ContDiff ℝ 1 Z := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hZ t).differentiableAt, by rw [hdZ]; exact hA.clm_apply hZc⟩
  refine ⟨Z, hZ1, fun t ht => ?_, by simp [Z, TauCeti.dysonSeriesLeft_zero]⟩
  rw [hdZ]
  simp [A, hpr_eq t ht, chrL_apply]

end LocalCalderon.Thm21.Geom.Idx
