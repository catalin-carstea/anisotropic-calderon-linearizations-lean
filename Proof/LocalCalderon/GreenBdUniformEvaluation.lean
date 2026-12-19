module

public import Proof.LocalCalderon.GreenBdScaledEvaluation
import Proof.LocalCalderon.InhomUniform
import Proof.LocalCalderon.GreenWkpGain
import Proof.LocalCalderon.GreenB0Reg
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set
open LocalCalderon.Thm21.GK0
open scoped ENNReal ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}

/-- Uniform physical evaluation on a compact family of centers, allowing the
open set occupied by the homogeneous solution to vary with its center. -/
theorem normalized_compact_evaluation (hn : 2 ≤ n) {L : Op n} {Ω : Opens (E n)}
    (hL : L.Admissible Ω) {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : SmoothElliptic Ω m)
    (hprincipal : ∀ x ∈ Ω, L.a x = cplx (m x))
    {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ R > 0, ∃ C ≥ 0, ∀ x ∈ K, ∀ r ∈ Ioo 0 R, ∀ {V : Opens (E n)}, V ≤ Ω →
      closedBall x r ⊆ V → ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
        {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      H2Loc V u Du D2u → (∀ᵐ y ∂volume.restrict (V : Set (E n)), L.jet u Du D2u y = 0) →
      ContDiffOn ℝ 1 u V →
      ‖u x‖ + r * ‖fderiv ℝ u x‖ ≤
        C * r ^ (-(n : ℝ) / 2) * Real.sqrt (∫ y in ball x r, ‖u y‖ ^ 2) := by
  obtain ⟨S, hS, hSΩ, d, hd, hballs⟩ := Inhom.compact_ball_neighborhood hK hKΩ
  have hKS : K ⊆ S := fun x hx => hballs x hx (mem_closedBall_self hd.le)
  have hmc : ContinuousOn m S := by
    intro y hy
    exact continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j =>
      ((hm.1 i j).continuousOn.mono hSΩ) y hy
  obtain ⟨lam, hlam, hell⟩ := Inhom.compact_uniform_ellipticity
    (fun i j => (hm.1 i j).continuousOn.mono hSΩ) hS (fun y hy => hm.2 y (hSΩ hy))
  obtain ⟨L₀, hL₀⟩ := hS.exists_bound_of_continuousOn hmc
  have hbc : ContinuousOn L.b S := by
    intro y hy
    exact continuousWithinAt_pi.2 fun i => ((hL.2.1 i).continuousOn.mono hSΩ) y hy
  obtain ⟨B₀, hB₀⟩ := hS.exists_bound_of_continuousOn hbc
  obtain ⟨B₁, hB₁⟩ := ae_bound_of_memLp_top (hL.2.2.1 S hSΩ hS)
  let Λ := max L₀ 0
  let B := max (max B₀ B₁) 0
  obtain ⟨δ, hδ, C, hC, hest⟩ := normalized_ball_evaluation hn hlam (le_max_right L₀ 0)
    (le_max_right (max B₀ B₁) 0)
  obtain ⟨e, he, hosc⟩ := Metric.uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous hmc) δ hδ
  refine ⟨min (min d e) 1, lt_min (lt_min hd he) one_pos, C, hC, ?_⟩
  intro x hx r hr V hVΩ hcl u Du D2u hu heq hreg
  have hrd : r ≤ d := hr.2.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hre : r ≤ e := hr.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1 : r ≤ 1 := hr.2.le.trans (min_le_right _ _)
  have hBS : ball x r ⊆ S := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall hrd).trans (hballs x hx))
  have hA (ξ : E n) : lam * ‖ξ‖ ^ 2 ≤ (m x).toQuadraticForm' ξ := by
    rw [EuclideanSpace.norm_sq_eq]
    have hh := hell x (hKS hx) (fun i => ξ i)
    convert hh using 1
    · simp [Real.norm_eq_abs, sq_abs]
    · change Matrix.toLinearMap₂' ℝ (m x) ξ.ofLp ξ.ofLp = _
      simp only [Matrix.toLinearMap₂'_apply', IH.qf, Matrix.mulVec, dotProduct]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hosc' y (hy : y ∈ ball x r) i j : |m y i j - m x i j| ≤ δ := by
    have hyx := hosc y (hBS hy) x (hKS hx) ((mem_ball.mp hy).trans_le hre)
    rw [dist_eq_norm] at hyx
    exact ((Matrix.norm_apply_le_norm (m y - m x) (i := i) (j := j)).trans hyx.le)
  have hΛ' y (hy : y ∈ ball x r) i j : |m y i j| ≤ Λ :=
    (Matrix.norm_apply_le_norm (m y) (i := i) (j := j)).trans ((hL₀ y (hBS hy)).trans (le_max_left _ _))
  have hb' : ∀ᵐ y ∂volume.restrict (ball x r), ∀ i, ‖L.b y i‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy i
    calc
      _ ≤ ‖L.b y‖ := norm_le_pi_norm _ _
      _ ≤ B₀ := hB₀ y (hBS hy)
      _ ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hc' : ∀ᵐ y ∂volume.restrict (ball x r), ‖L.c y‖ ≤ B :=
    (ae_restrict_of_ae_restrict_of_subset hBS hB₁).mono fun y hy =>
      hy.trans ((le_max_right _ _).trans (le_max_left _ _))
  exact hest hA hr.1 hr1 hcl (admissible_mono hL hVΩ)
    ⟨fun i j => (hm.1 i j).mono hVΩ, fun y hy => hm.2 y (hVΩ hy)⟩
    (fun y hy => hprincipal y (hVΩ hy)) hosc' hΛ' hb' hc' hu heq hreg

end LocalCalderon.Thm21.GB
