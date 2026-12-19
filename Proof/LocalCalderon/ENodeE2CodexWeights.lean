module

public import Proof.LocalCalderon.ENodeE2CodexAction
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.E2Codex

open Set MeasureTheory Filter
open scoped ContDiff

variable {n : ℕ}

theorem integrate_weight_fst {F : P n → ℂ} (hF : Integrable F volume)
    (hzero : ∀ g : E n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, (g p.1 : ℂ) * F p = 0)
    (a : E n → ℂ) (ha : Integrable (fun p => a p.1 * F p) volume) :
    ∫ p, a p.1 * F p = 0 := by
  have hF' : Integrable F ((volume : Measure (E n)).prod volume) := hF
  have hz : (fun x => ∫ y, F (x, y)) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hF'.integral_prod_left.locallyIntegrable
    intro g hg hgc
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
    have hgI : Integrable (fun p => (g p.1 : ℂ) * F p) ((volume : Measure (E n)).prod volume) := by
      exact hF'.bdd_mul
        ((Complex.continuous_ofReal.comp (hg.continuous.comp continuous_fst)).aestronglyMeasurable)
        (ae_of_all _ fun p => by simpa using hC p.1)
    simp only [Complex.real_smul, ← integral_const_mul]
    exact (integral_prod _ hgI).symm.trans (hzero g hg hgc)
  have ha' : Integrable (fun p => a p.1 * F p) ((volume : Measure (E n)).prod volume) := ha
  calc
    (∫ p, a p.1 * F p) = ∫ x, a x * ∫ y, F (x, y) := by
      rw [show (volume : Measure (P n)) = (volume : Measure (E n)).prod volume from rfl]
      simpa only [integral_const_mul] using integral_prod _ ha'
    _ = 0 := integral_eq_zero_of_ae (hz.mono fun x hx => by simp [hx])

theorem integrate_weight_snd {F : P n → ℂ} (hF : Integrable F volume)
    (hzero : ∀ g : E n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ p, (g p.2 : ℂ) * F p = 0)
    (a : E n → ℂ) (ha : Integrable (fun p => a p.2 * F p) volume) :
    ∫ p, a p.2 * F p = 0 := by
  have hF' : Integrable F ((volume : Measure (E n)).prod volume) := hF
  have hz : (fun y => ∫ x, F (x, y)) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hF'.integral_prod_right.locallyIntegrable
    intro g hg hgc
    obtain ⟨C, hC⟩ := hg.continuous.bounded_above_of_compact_support hgc
    have hgI : Integrable (fun p => (g p.2 : ℂ) * F p) ((volume : Measure (E n)).prod volume) := by
      exact hF'.bdd_mul
        ((Complex.continuous_ofReal.comp (hg.continuous.comp continuous_snd)).aestronglyMeasurable)
        (ae_of_all _ fun p => by simpa using hC p.2)
    simp only [Complex.real_smul, ← integral_const_mul]
    exact (integral_prod_symm _ hgI).symm.trans (hzero g hg hgc)
  have ha' : Integrable (fun p => a p.2 * F p) ((volume : Measure (E n)).prod volume) := ha
  calc
    (∫ p, a p.2 * F p) = ∫ y, a y * ∫ x, F (x, y) := by
      rw [show (volume : Measure (P n)) = (volume : Measure (E n)).prod volume from rfl]
      simpa only [integral_const_mul] using integral_prod_symm _ ha'
    _ = 0 := integral_eq_zero_of_ae (hz.mono fun y hy => by simp [hy])

#print axioms integrate_weight_fst
#print axioms integrate_weight_snd

end LocalCalderon.Thm21.E2Codex
