module

public import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.InteriorH2
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory
open scoped ENNReal ComplexConjugate

variable {n : ℕ}

/-- The (L^2) norm of a row is bounded by the norm of its bilinear evaluation
functional. Testing against the conjugate row avoids any choice of a dual representative. -/
theorem row_l2_of_evaluation {μ : Measure (E n)} {g : E n → ℂ} (hg : MemLp g 2 μ)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : E n → ℂ, MemLp f 2 μ →
      ‖∫ y, g y * f y ∂μ‖ ≤ C * (eLpNorm f 2 μ).toReal) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal C := by
  have hm := Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hnorm : eLpNorm (fun y => conj (g y)) 2 μ = eLpNorm g 2 μ :=
    eLpNorm_congr_norm_ae hm hg.aestronglyMeasurable (.of_forall fun y => Complex.norm_conj (g y))
  have hconj : MemLp (fun y => conj (g y)) 2 μ := by
    exact hg.congr_norm hm (.of_forall fun y => (Complex.norm_conj (g y)).symm)
  have he : (∫ y, g y * conj (g y) ∂μ) = ((∫ y, ‖g y‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal]
  have htest := h _ hconj
  rw [he, Complex.norm_real, Real.norm_eq_abs, int_sq_eq_gen hg, abs_of_nonneg (sq_nonneg _),
    hnorm] at htest
  have hreal : (eLpNorm g 2 μ).toReal ≤ C := by
    by_contra! hlt
    have ht := mul_lt_mul_of_pos_right hlt (hC.trans_lt hlt)
    nlinarith only [htest, ht]
  rw [← ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Operator norm control and the two one-variable evaluations give the
pointwise radius power. The two evaluation constants can be different. -/
theorem pointwise_of_block_evaluations {A B : Set (E n)} {g : P n → ℂ} {x y : E n}
    {r α C D₁ D₂ : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hrow : MemLp (fun z => g (x, z)) 2 (volume.restrict B))
    (hblock : ∀ f : E n → ℂ, MemLp f 2 (volume.restrict B) →
      (eLpNorm (fun w => ∫ z in B, g (w, z) * f z) 2 (volume.restrict A)).toReal ≤
        C * r ^ (2 * α) * (eLpNorm f 2 (volume.restrict B)).toReal)
    (hleft : ∀ f : E n → ℂ, MemLp f 2 (volume.restrict B) →
      ‖∫ z in B, g (x, z) * f z‖ ≤
        D₁ * r ^ (-(n : ℝ) / 2) *
          (eLpNorm (fun w => ∫ z in B, g (w, z) * f z) 2 (volume.restrict A)).toReal)
    (hright : ‖g (x, y)‖ ≤ D₂ * r ^ (-(n : ℝ) / 2) *
      (eLpNorm (fun z => g (x, z)) 2 (volume.restrict B)).toReal) :
    ‖g (x, y)‖ ≤ D₁ * D₂ * C * r ^ (2 * α - n) := by
  let t := r ^ (-(n : ℝ) / 2)
  have ht : 0 ≤ t := Real.rpow_nonneg hr.le _
  have h₁t : 0 ≤ D₁ * t := mul_nonneg hD₁ ht
  have h₂t : 0 ≤ D₂ * t := mul_nonneg hD₂ ht
  have hC' : 0 ≤ D₁ * t * (C * r ^ (2 * α)) :=
    mul_nonneg h₁t (mul_nonneg hC (Real.rpow_nonneg hr.le _))
  have he := row_l2_of_evaluation hrow hC' (fun f hf => by
    exact (hleft f hf).trans
      ((mul_le_mul_of_nonneg_left (hblock f hf) h₁t).trans_eq (by ring)))
  have her := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hC'] at her
  refine hright.trans ((mul_le_mul_of_nonneg_left her h₂t).trans_eq ?_)
  have hp : t * t * r ^ (2 * α) = r ^ (2 * α - n) := by
    dsimp [t]
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    ring
  calc
    _ = D₁ * D₂ * C * (t * t * r ^ (2 * α)) := by ring
    _ = _ := by rw [hp]

end LocalCalderon.Thm21.GB
