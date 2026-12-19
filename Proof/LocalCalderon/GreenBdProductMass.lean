module

public import Proof.LocalCalderon.GreenBdCompactMass
public import Proof.LocalCalderon.ProductUCPEquiv
import Proof.LocalCalderon.ProductUCPAdm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter _root_.Metric
open LocalCalderon.Thm21.PU

variable {n : ℕ}

/-- The product ball inside the separated rectangle fits in Euclidean
coordinates with a fixed scale factor depending only on the coordinate map. -/
theorem green_compact_product_mass (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G g : P n → ℂ} (hG : GreenKernel L U G)
    (hg : g =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G)
    (hgc : ContinuousOn g (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag))
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ a > (0 : ℝ), ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y < δ →
      let p := pe n (x, y)
      let t := dist x y / a
      closedBall p t ⊆ (pe n).symm ⁻¹' (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) ∧
      Real.sqrt (∫ w in ball p t, ‖g ((pe n).symm w)‖ ^ 2) ≤ C * dist x y ^ (2 * alpha n) := by
  obtain ⟨δ, hδ, C, hC, hmass⟩ := green_compact_rectangle_mass hn hL hG hg hgc hK hKU
  let b := max (1 : ℝ) ‖(pe n).symm.toContinuousLinearMap‖
  have hb : 1 ≤ b := le_max_left _ _
  let a := 16 * b
  have ha : 0 < a := by dsimp [a]; linarith
  refine ⟨a, ha, δ, hδ, C * (8⁻¹ : ℝ) ^ (2 * alpha n), by positivity, ?_⟩
  intro x hx y hy hxy hd p t
  let r := dist x y / 8
  have hd₀ : 0 < dist x y := dist_pos.mpr hxy
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨hxU, hyU, hmass'⟩ := hmass x hx y hy hxy hd
  have hbt : b * t = r / 2 := by
    dsimp [t, a, r]
    field_simp [ne_of_gt (show 0 < b by linarith)]
    ring
  have hrect : closedBall p t ⊆ (pe n).symm ⁻¹' (ball x r ×ˢ closedBall y r) := by
    intro w hw
    have hnrm : ‖(pe n).symm w - (x, y)‖ ≤ r / 2 := by
      rw [← show (pe n).symm p = (x, y) by simp [p], ← map_sub, ← hbt]
      exact ((pe n).symm.toContinuousLinearMap.le_opNorm (w - p)).trans
        (mul_le_mul (le_max_right _ _) (by simpa only [dist_eq_norm] using mem_closedBall.mp hw)
          (norm_nonneg _) (by linarith))
    change (((pe n).symm w).1 ∈ ball x r) ∧ (((pe n).symm w).2 ∈ closedBall y r)
    refine ⟨mem_ball.mpr ?_, mem_closedBall.mpr ?_⟩
    · rw [dist_eq_norm]
      exact ((norm_fst_le ((pe n).symm w - (x, y))).trans hnrm).trans_lt (half_lt_self hr)
    · rw [dist_eq_norm]
      exact ((norm_snd_le ((pe n).symm w - (x, y))).trans hnrm).trans (half_le_self hr.le)
  have hprod : ball x r ×ˢ closedBall y r ⊆ (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) := by
    rintro ⟨v, w⟩ ⟨hv, hw⟩
    refine ⟨⟨hxU (ball_subset_closedBall hv), hyU hw⟩, ?_⟩
    intro hvw
    change v = w at hvw
    have hh := dist_triangle x v y
    rw [dist_comm x v] at hh
    have heq : dist x y = 8 * r := by dsimp [r]; ring
    have hw' : dist v y ≤ r := by simpa only [hvw] using (mem_closedBall.mp hw)
    linarith [mem_ball.mp hv]
  refine ⟨hrect.trans (preimage_mono hprod), ?_⟩
  have hpres := pe_symm_measurePreserving (n := n)
  have hemb := (pe n).symm.toHomeomorph.measurableEmbedding
  let S := ball x r ×ˢ closedBall y r
  let F := fun v : P n => ‖g v‖ ^ 2
  have hI : IntegrableOn F S := by
    apply IntegrableOn.mono_set (t := closedBall x r ×ˢ closedBall y r) _ (prod_mono ball_subset_closedBall Subset.rfl)
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))
    apply (hgc.norm.pow 2).mono
    rintro ⟨v, w⟩ ⟨hv, hw⟩
    refine ⟨⟨hxU hv, hyU hw⟩, ?_⟩
    intro hvw
    change v = w at hvw
    have hh := dist_triangle x v y
    rw [dist_comm x v] at hh
    have heq : dist x y = 8 * r := by dsimp [r]; ring
    have hw' : dist v y ≤ r := by simpa only [hvw] using (mem_closedBall.mp hw)
    linarith [mem_closedBall.mp hv]
  have hmp := hpres.restrict_preimage_emb hemb S
  have hmon : (∫ w in ball p t, F ((pe n).symm w)) ≤
      ∫ w in (pe n).symm ⁻¹' S, F ((pe n).symm w) := by
    exact setIntegral_mono_set ((hmp.integrable_comp_emb hemb).2 hI) (.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (ball_subset_closedBall.trans hrect))
  rw [hpres.setIntegral_preimage_emb hemb F S] at hmon
  refine ((Real.sqrt_le_sqrt hmon).trans hmass').trans_eq ?_
  change C * r ^ (2 * alpha n) = _
  rw [show r = dist x y * (8⁻¹ : ℝ) by dsimp [r]; ring, Real.mul_rpow hd₀.le (by norm_num)]
  ring

end LocalCalderon.Thm21.GB
