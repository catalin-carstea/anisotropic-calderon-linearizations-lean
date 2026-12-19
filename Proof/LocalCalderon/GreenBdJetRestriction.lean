module

public import Proof.LocalCalderon.GreenBdSobolevGain
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set TauCeti
open scoped ENNReal NNReal

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- First-order graph norm of the restriction, estimated by the physical first jet. -/
theorem first_order_restrict_norm {Ω U : Opens (E n)} (hU : U ≤ Ω)
    (w : Wkp (volume : Measure (E n)) Ω p 2) :
    ‖Wkp.lowerOrder 1 (Wkp.restrictL hU 2 w)‖ ≤
      lpNorm (Wkp.value 2 w) p (volume.restrict U) +
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) p (volume.restrict U) := by
  apply (W1p.norm_le_norm_value_add_norm_gradient _).trans
  apply add_le_add
  · rw [← Wkp.value_one, ← Wkp.value_succ 1]
    exact (Lp.norm_eq_lpNorm_of_ae_eq (Wkp.value_restrictL_ae hU 2 w)).le
  · rw [← Wkp.iteratedGradient_zero, Wkp.lowerOrder_restrictL]
    exact (Lp.norm_eq_lpNorm_of_ae_eq
      (Wkp.iteratedGradient_restrictL_ae hU 0 (Wkp.lowerOrder 1 w))).le

/-- The full graph norm of the restriction, estimated by the physical weak jets. -/
theorem second_order_restrict_norm {Ω U : Opens (E n)} (hU : U ≤ Ω)
    (w : Wkp (volume : Measure (E n)) Ω p 2) :
    ‖Wkp.restrictL hU 2 w‖ ≤
      lpNorm (Wkp.value 2 w) p (volume.restrict U) +
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) p (volume.restrict U) +
      lpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict U) := by
  exact (Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 _).trans
    (add_le_add (first_order_restrict_norm hU w)
      (Lp.norm_eq_lpNorm_of_ae_eq (Wkp.iteratedGradient_restrictL_ae hU 1 w)).le)

/-- Quantitative gain from the first jet on a larger region, without a Hessian
on the right-hand side. -/
theorem sobolev_gain_of_restricted_first_jet {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hpq : p ≤ q) (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (n : ℝ)⁻¹)
    {U : Opens (E n)} {V : Set (E n)}
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U) :
    ∃ C ≥ (0 : ℝ), ∀ {Ω : Opens (E n)} (hU : U ≤ Ω)
      (w : Wkp (volume : Measure (E n)) Ω (p : ℝ≥0∞) 2),
      lpNorm (Wkp.value 2 w) (q : ℝ≥0∞) (volume.restrict V) ≤
        C * (lpNorm (Wkp.value 2 w) (p : ℝ≥0∞) (volume.restrict U) +
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w)) (p : ℝ≥0∞) (volume.restrict U)) := by
  obtain ⟨C, hC, hgain⟩ := sobolev_value_gain hpq hgap hVc hVU
  refine ⟨C, hC, fun hU w => ?_⟩
  let z := Wkp.restrictL hU 2 w
  have hv := Wkp.value_restrictL_ae hU 2 w
  have hg : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 z) : E n → E n) =ᵐ[volume.restrict U]
      Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) := by
    rw [show z = _ from rfl, Wkp.lowerOrder_restrictL]
    exact Wkp.iteratedGradient_restrictL_ae hU 0 (Wkp.lowerOrder 1 w)
  have h := hgain z
  rw [Lp.norm_eq_lpNorm_of_ae_eq hv, Lp.norm_eq_lpNorm_of_ae_eq hg,
    lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVU) hv)] at h
  exact h

end LocalCalderon.Thm21.GB
