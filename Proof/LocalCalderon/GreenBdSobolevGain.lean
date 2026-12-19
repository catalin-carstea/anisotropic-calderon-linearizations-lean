module

public import Proof.LocalCalderon.Thm21Defs
public import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set TauCeti
open scoped ENNReal NNReal

variable {n : ℕ}

/-- Quantitative gain in the integrability of the value on a smaller region.
The norm on the right can be estimated using the first jet on the larger region. -/
theorem sobolev_value_gain {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hpq : p ≤ q) (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (n : ℝ)⁻¹)
    {Ω : Opens (E n)} {V : Set (E n)}
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ C ≥ (0 : ℝ), ∀ u : Wkp (volume : Measure (E n)) Ω (p : ℝ≥0∞) 2,
      lpNorm (Wkp.value 2 u) (q : ℝ≥0∞) (volume.restrict V) ≤
        C * (‖Wkp.value 2 u‖ + ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)‖) := by
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le (μ := volume) hpq
    (by rwa [hdim]) hVc hVΩ
  refine ⟨C, C.coe_nonneg, fun u => ?_⟩
  let w := Wkp.lowerOrder 1 u
  have he := hC w
  have hfinite : (C : ℝ≥0∞) * ‖w‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top
  have hreal := ENNReal.toReal_mono hfinite he
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm] at hreal
  change lpNorm (W1p.value w) (q : ℝ≥0∞) (volume.restrict V) ≤ (C : ℝ) * ‖w‖ at hreal
  rw [← Wkp.value_one, ← Wkp.value_succ 1 u] at hreal
  apply hreal.trans (mul_le_mul_of_nonneg_left _ C.coe_nonneg)
  rw [Wkp.value_succ 1, Wkp.value_one, Wkp.iteratedGradient_zero]
  exact W1p.norm_le_norm_value_add_norm_gradient w

end LocalCalderon.Thm21.GB
