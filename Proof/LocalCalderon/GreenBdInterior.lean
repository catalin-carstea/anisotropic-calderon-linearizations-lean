module

public import Proof.LocalCalderon.Thm21Defs
public import TauCeti.Analysis.PDE.Regularity.Hessian.Interior
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Metric TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A frozen-coefficient Hessian estimate with one constant for all sufficiently
small balls, including the coefficient bounds appearing after normalization. -/
theorem uniform_scalar_hessian_ball (hp : 1 < p) (hpt : p ≠ ⊤)
    {lam Λ β γ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Ω : Opens (E n)} {x : E n} {R r : ℝ},
      0 ≤ r → r < R → R ≤ 1 → ball x R ⊆ Ω →
      ∀ {a : E n → Matrix (Fin n) (Fin n) ℝ} {b : E n → E n} {c : E n → ℝ},
      AEStronglyMeasurable a (volume.restrict (ball x R)) →
      (∀ᵐ y, y ∈ ball x R → ∀ i j, |a y i j - A i j| ≤ δ) →
      (∀ᵐ y, y ∈ ball x R → ∀ i j, |a y i j| ≤ Λ) →
      AEStronglyMeasurable b (volume.restrict (ball x R)) →
      (∀ᵐ y, y ∈ ball x R → ‖b y‖ ≤ β) →
      AEStronglyMeasurable c (volume.restrict (ball x R)) →
      (∀ᵐ y, y ∈ ball x R → |c y| ≤ γ) →
      ∀ (u : Wkp (volume : Measure (E n)) Ω p 2) (f : E n → ℝ),
      (∀ᵐ y ∂volume.restrict (ball x R),
        ∑ i, ∑ j, a y i j * ⟪Wkp.iteratedGradient 1 u y (axis i), axis j⟫_ℝ +
          ⟪b y, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) y⟫_ℝ +
          c y * Wkp.value 2 u y = f y) →
      (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x r)) ≤
        C * (R ^ 2 * lpNorm f p (volume.restrict (ball x R)) +
          lpNorm (Wkp.value 2 u) p (volume.restrict (ball x R))) := by
  obtain ⟨C₀, δ₀, hδ₀, hest⟩ :=
    PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq
      (n := n) hp hpt
  let M := (1 + (Λ + β + γ) / lam) ^ 2
  let D := max lam⁻¹ M
  have hD : 0 ≤ D := (inv_nonneg.mpr hlam.le).trans (le_max_left _ _)
  refine ⟨δ₀ * lam, mul_pos hδ₀ hlam, C₀ * D, mul_nonneg C₀.coe_nonneg hD, ?_⟩
  intro A hA Ω x R r hr hrR hR hB a b c ha haA haΛ hb hbβ hc hcγ u f heq
  have hR0 := hr.trans_lt hrR
  have hR2 : R ^ 2 ≤ 1 := by nlinarith [mul_nonneg hR0.le (sub_nonneg.mpr hR)]
  have hsmall : 0 ≤ 1 + (Λ + β * R + γ * R ^ 2) / lam := by positivity
  have hM : (1 + (Λ + β * R + γ * R ^ 2) / lam) ^ 2 ≤ M := by
    dsimp [M]
    apply pow_le_pow_left₀ hsmall
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hlam.le
    linarith [mul_le_mul_of_nonneg_left hR hβ, mul_le_mul_of_nonneg_left hR2 hγ]
  have h := hest hlam hA hrR hB ha le_rfl haA haΛ hb hbβ hc hcγ u f heq
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C₀.coe_nonneg
  rw [div_eq_mul_inv, mul_add]
  have hf0 : 0 ≤ R ^ 2 * lpNorm f p (volume.restrict (ball x R)) :=
    mul_nonneg (sq_nonneg _) lpNorm_nonneg
  rw [mul_comm (R ^ 2) lam⁻¹, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hf0)
    (mul_le_mul_of_nonneg_right (hM.trans (le_max_right _ _)) lpNorm_nonneg)

end LocalCalderon.Thm21.GB
