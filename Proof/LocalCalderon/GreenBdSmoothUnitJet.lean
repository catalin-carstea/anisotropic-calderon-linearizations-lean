module

public import Proof.LocalCalderon.GreenBdScaledEvaluation
public import Proof.LocalCalderon.GreenBdSmoothPoint
public import Proof.LocalCalderon.GreenBdSmoothClassical
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open LocalCalderon.Thm21.GB.SM
open scoped ENNReal ContDiff Matrix.Norms.Elementwise

variable {n : ℕ}

/-- The unit-scale `k`-th derivative bound at the origin for a normalized smooth equation. -/
theorem normalized_unit_jet (hn : 2 ≤ n) {lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) (k : ℕ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {V : Opens (E n)}, closedBall (0 : E n) 1 ⊆ V →
      ∀ {N : Op n} {m : E n → Matrix (Fin n) (Fin n) ℝ},
      N.Admissible V → SmoothElliptic V m → (∀ y ∈ V, N.a y = cplx (m y)) →
      ContDiffOn ℝ ∞ N.c V →
      (∀ i j, Good (ball (0 : E n) 1) k K (fun z => (m z i j : ℂ))) →
      (∀ i, Good (ball (0 : E n) 1) k K (fun z => N.b z i)) →
      Good (ball (0 : E n) 1) k K N.c →
      (∀ y ∈ ball (0 : E n) 1, ∀ i j, |m y i j - A i j| ≤ δ) →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      H2Loc V u Du D2u →
      (∀ᵐ y ∂volume.restrict (V : Set (E n)), N.jet u Du D2u y = 0) →
      ContDiffOn ℝ ∞ u V →
      ‖iteratedFDeriv ℝ k u 0‖ ≤ C * lpNorm u 2 (volume.restrict (ball (0 : E n) 1)) := by
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hev⟩ := normalized_ball_evaluation hn hlam hK hK
  let p : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)
  have hn0 : 0 < n := by omega
  have hnp : (n : ℝ≥0∞) < p := by
    dsimp [p]; exact_mod_cast Nat.lt_succ_self n
  have hp1 : 1 < p := lt_of_le_of_lt (by exact_mod_cast hn0) hnp
  have hpt : p ≠ ⊤ := by dsimp [p]; exact ENNReal.natCast_ne_top _
  haveI : Fact (1 ≤ p) := ⟨hp1.le⟩
  obtain ⟨δ₂, hδ₂, C₂, hC₂, hpoint⟩ := unit_point (n := n) (p := p) hn0 hnp hpt hlam hK k
  let c₀ : ℝ := (1 / 4 : ℝ) ^ (-(n : ℝ) / 2)
  have hc₀ : 0 ≤ c₀ := Real.rpow_nonneg (by norm_num) _
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, C₂ * (4 * (C₁ * c₀)), by positivity, ?_⟩
  intro A hA V hV N m hN hm hprin hcV hmG hbG hcG hosc u Du D2u hH heq hu
  have hball1 : ball (0 : E n) 1 ⊆ V := ball_subset_closedBall.trans hV
  have hcont : ContinuousOn u (closedBall (0 : E n) 1) := (hu.continuousOn).mono hV
  have hmeas : AEStronglyMeasurable u (volume.restrict (ball (0 : E n) 1)) :=
    (hcont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hint : IntegrableOn (fun y => ‖u y‖ ^ 2) (ball (0 : E n) 1) := by
    have : ContinuousOn (fun y => ‖u y‖ ^ 2) (closedBall (0 : E n) 1) := hcont.norm.pow 2
    exact (this.integrableOn_compact (isCompact_closedBall (0 : E n) 1)).mono_set
      ball_subset_closedBall
  let E₀ : ℝ := C₁ * c₀ * lpNorm u 2 (volume.restrict (ball (0 : E n) 1))
  have hE₀ : 0 ≤ E₀ := mul_nonneg (mul_nonneg hC₁ hc₀) lpNorm_nonneg
  have hnorm : lpNorm u 2 (volume.restrict (ball (0 : E n) 1)) =
      Real.sqrt (∫ y in ball (0 : E n) 1, ‖u y‖ ^ 2) := lpNorm_two_eq_sqrt_integral_norm_sq hmeas
  -- base bounds
  have hbase : ∀ z ∈ ball (0 : E n) (3 / 4), ‖u z‖ ≤ 4 * E₀ ∧ ‖fderiv ℝ u z‖ ≤ 4 * E₀ := by
    intro z hz
    have hsub : ball z (1 / 4) ⊆ ball (0 : E n) 1 := fun y hy => by
      rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hz; rw [mem_ball_iff_norm] at hy
      calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ < 1 := by linarith
    have hcl : closedBall z (1 / 4) ⊆ V := fun y hy => hball1 (by
      rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hz; rw [mem_closedBall_iff_norm] at hy
      calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
        _ < 1 := by linarith)
    have h := hev hA (x := z) (by norm_num) (by norm_num) hcl hN ⟨hm.1, hm.2⟩ hprin
      (fun y hy i j => (hosc y (hsub hy) i j).trans (min_le_left _ _)
        |> fun h => by simpa using h)
      (fun y hy i j => by simpa using (hmG i j).norm_le (hsub hy))
      (by
        filter_upwards [ae_restrict_mem (measurableSet_ball (x := z) (ε := 1 / 4))] with y hy i
        exact (hbG i).norm_le (hsub hy))
      (by
        filter_upwards [ae_restrict_mem (measurableSet_ball (x := z) (ε := 1 / 4))] with y hy
        exact hcG.norm_le (hsub hy))
      hH heq (hu.of_le (by norm_num))
    have hmono : Real.sqrt (∫ y in ball z (1 / 4), ‖u y‖ ^ 2) ≤
        lpNorm u 2 (volume.restrict (ball (0 : E n) 1)) := by
      rw [hnorm]
      refine Real.sqrt_le_sqrt ?_
      exact setIntegral_mono_set hint (Eventually.of_forall fun y => by positivity)
        (Eventually.of_forall hsub)
    have h2 : ‖u z‖ + 1 / 4 * ‖fderiv ℝ u z‖ ≤ E₀ := by
      refine h.trans ?_
      calc _ = (C₁ * c₀) * Real.sqrt (∫ y in ball z (1 / 4), ‖u y‖ ^ 2) := by
            simp only [c₀]
        _ ≤ (C₁ * c₀) * lpNorm u 2 (volume.restrict (ball (0 : E n) 1)) :=
            mul_le_mul_of_nonneg_left hmono (mul_nonneg hC₁ hc₀)
        _ = E₀ := rfl
    constructor <;> nlinarith [norm_nonneg (u z), norm_nonneg (fderiv ℝ u z)]
  have hclass := classical_eq_of_h2 (Ω := V) (N := N) (fun i j => (hN.1 i j).continuousOn)
    (fun i => (hN.2.1 i).continuousOn) hcV.continuousOn hu hH heq
  have hHyp : Hyp lam K δ₂ k A u m N.b N.c := by
    refine ⟨hA, hu.mono hball1, hmG, hbG, hcG, fun y hy i j =>
      (hosc y hy i j).trans (min_le_right _ _), fun z hz => ?_⟩
    have h0 := hclass z (hball1 hz)
    unfold Op.app Op.jet at h0
    simp only [hprin z (hball1 hz), cplx, Matrix.map_apply] at h0
    simp only [jet_two_eq, jet_one_eq]
    linear_combination -h0
  have := hpoint hHyp hbase
  calc ‖iteratedFDeriv ℝ k u 0‖ ≤ C₂ * |4 * E₀| := this
    _ = C₂ * (4 * (C₁ * c₀)) * lpNorm u 2 (volume.restrict (ball (0 : E n) 1)) := by
      rw [abs_of_nonneg (by positivity)]; simp only [E₀]; ring

end LocalCalderon.Thm21.GB
