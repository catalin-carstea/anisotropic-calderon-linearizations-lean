module
public import Proof.LocalCalderon.ENodeDefs
import Mathlib

/-! # E5: Cauchy-Schwarz for (possibly non-measurable) integrands, ball volumes -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Cauchy-Schwarz for the lower integral, no measurability of `g` needed. -/
theorem lintegral_le_sqrt_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) (A : Set α)
    (hA : MeasurableSet A) (g : α → ℝ≥0∞) :
    ∫⁻ a in A, g a ∂μ ≤ μ A ^ (1 / 2 : ℝ) * (∫⁻ a in A, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  obtain ⟨g', hm, hle, heq⟩ := exists_measurable_le_lintegral_eq (μ.restrict A) g
  rw [heq]
  have h1 : ∫⁻ a in A, g' a ∂μ ≤ (∫⁻ a in A, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
      (∫⁻ a in A, g' a ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μ.restrict A) (p := 2) (q := 2)
      Real.HolderConjugate.two_two (f := fun _ => 1) (g := g') aemeasurable_const hm.aemeasurable
    simpa using this
  simp only [ENNReal.one_rpow, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
    univ_inter, one_mul] at h1
  refine h1.trans ?_
  gcongr
  exact ((ENNReal.rpow_le_rpow (hle _) (by norm_num : (0:ℝ) ≤ 2))).trans (le_of_eq (ENNReal.rpow_two _))

/-- Volume of a closed Euclidean ball. -/
theorem volume_closedBall_E (x : E n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.closedBall x ρ) = ENNReal.ofReal (ρ ^ n) * volume (Metric.ball (0 : E n) 1) := by
  rw [Measure.addHaar_closedBall volume x hρ, finrank_euclideanSpace_fin]

end LocalCalderon.Thm21.Geom.E5
