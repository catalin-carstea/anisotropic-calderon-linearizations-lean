module

public import Proof.LocalCalderon.GreenBdH1Restriction
public import Proof.LocalCalderon.Sobolev
import Proof.LocalCalderon.GreenWkpGlue
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open LocalCalderon.Thm21.GK0
open scoped ENNReal

variable {n : ℕ}

theorem complex_h1_ball_restriction (hn : 2 ≤ n) {Ω : Opens (E n)} {S : Set (E n)}
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ C ≥ (0 : ℝ), ∀ x : E n, ∀ {r : ℝ}, 0 < r → ball x r ⊆ S →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ},
        MemLp u 2 (volume.restrict Ω) → MemLp Du 2 (volume.restrict Ω) →
        HasWeakFDerivOn volume Ω u Du →
        lpNorm u 2 (volume.restrict (ball x r)) ≤ C * r ^ alpha n *
          (lpNorm u 2 (volume.restrict Ω) + lpNorm Du 2 (volume.restrict Ω)) := by
  obtain ⟨C, hC, hest⟩ := h1_ball_restriction hn hS hSΩ
  let M := ‖Complex.reCLM‖ + ‖Complex.imCLM‖
  refine ⟨C * M, by positivity, ?_⟩
  intro x r hr hB u Du hu hDu hder
  let μ := (volume : Measure (E n)).restrict Ω
  have hstep (s : ℂ →L[ℝ] ℝ) :
      lpNorm (fun y => s (u y)) 2 (volume.restrict (ball x r)) ≤
        C * r ^ alpha n * (‖s‖ * (lpNorm u 2 μ + lpNorm Du 2 μ)) := by
    let d := fun y => s.comp (Du y)
    have hd : MemLp d 2 μ := memLp_clm_comp hDu (ContinuousLinearMap.compL ℝ (E n) ℂ ℝ s)
    have hsu := hu.continuousLinearMap_comp s
    obtain ⟨w, hw, hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hsu hd (hder.clm_comp s)
    have hnorm := W1p.enorm_le_eLpNorm_add_eLpNorm_of_ae_eq hw hg
    have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hsu.eLpNorm_ne_top, hd.eLpNorm_ne_top⟩) hnorm
    rw [toReal_enorm, ENNReal.toReal_add hsu.eLpNorm_ne_top hd.eLpNorm_ne_top] at hl
    change ‖w‖ ≤ lpNorm (fun y => s (u y)) 2 μ + lpNorm d 2 μ at hl
    have hD := lpNorm_le_mul_lpNorm_of_ae_le_mul hd.aestronglyMeasurable hDu
      (.of_forall fun y => s.opNorm_comp_le (Du y))
    have hu' := lpNorm_le_mul_lpNorm_of_ae_le_mul hsu.aestronglyMeasurable hu
      (.of_forall fun y => s.le_opNorm (u y))
    have hnorm' := hl.trans (add_le_add hu' hD)
    rw [← mul_add] at hnorm'
    have hb' := hest x hr hB w
    rw [lpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (hB.trans hSΩ) hw)] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left hnorm' (by positivity))
  have huB := hu.mono_measure (Measure.restrict_mono (hB.trans hSΩ) le_rfl)
  have hre := huB.continuousLinearMap_comp Complex.reCLM
  have him := huB.continuousLinearMap_comp Complex.imCLM
  have hdom := hre.norm.add him.norm
  have hpt z : ‖u z‖ ≤ ‖(u z).re‖ + ‖(u z).im‖ := by
    conv_lhs => rw [← Complex.re_add_im (u z)]
    simpa [norm_mul] using norm_add_le ((u z).re : ℂ) (((u z).im : ℂ) * Complex.I)
  have h0 := lpNorm_le_mul_lpNorm_of_ae_le_mul (c := 1) huB.aestronglyMeasurable hdom
    (.of_forall fun z => by
      change ‖u z‖ ≤ 1 * ‖‖(u z).re‖ + ‖(u z).im‖‖
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact hpt z)
  have hsum := lpNorm_add_le hre.norm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (g := fun z => ‖(u z).im‖)
  change _ ≤ lpNorm (fun z => ‖Complex.reCLM (u z)‖) 2 _ +
    lpNorm (fun z => ‖Complex.imCLM (u z)‖) 2 _ at hsum
  rw [lpNorm_norm hre.aestronglyMeasurable, lpNorm_norm him.aestronglyMeasurable] at hsum
  rw [one_mul] at h0
  exact (h0.trans hsum).trans ((add_le_add (hstep Complex.reCLM) (hstep Complex.imCLM)).trans_eq
    (by unfold M μ; ring))

end LocalCalderon.Thm21.GB
