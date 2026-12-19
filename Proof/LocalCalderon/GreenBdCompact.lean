module

public import Proof.LocalCalderon.GreenBdRepresentative
public import Proof.LocalCalderon.GreenBdAlpha
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff

variable {n : ℕ}

/-- For a continuous weighted quantity, only the part near the diagonal requires
an analytic estimate. The remaining pairs form a compact subset off the diagonal. -/
theorem bounded_of_near_diagonal {U K : Set (E n)} (hKU : K ⊆ U) (hK : IsCompact K)
    {F : P n → ℝ} (hF : ContinuousOn F ((U ×ˢ U) ∩ offDiag))
    {r C : ℝ} (hr : 0 < r)
    (hnear : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ‖x - y‖ < r → F (x,y) ≤ C) :
    ∃ D : ℝ, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → F (x,y) ≤ D := by
  let S : Set (P n) := (K ×ˢ K) ∩ {z | r ≤ ‖z.1 - z.2‖}
  have hS : IsCompact S := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have hSU : S ⊆ (U ×ˢ U) ∩ offDiag := by
    intro z hz
    refine ⟨⟨hKU hz.1.1, hKU hz.1.2⟩, ?_⟩
    change ¬ z.1 = z.2
    intro he
    have hd := hz.2
    change r ≤ ‖z.1 - z.2‖ at hd
    simp only [he, sub_self, norm_zero] at hd
    exact (not_le_of_gt hr) hd
  obtain ⟨B, hB⟩ := (hS.bddAbove_image (hF.mono hSU))
  refine ⟨max B C, fun x hx y hy hxy => ?_⟩
  by_cases hd : ‖x - y‖ < r
  · exact (hnear x hx y hy hxy hd).trans (le_max_right _ _)
  · exact (hB (mem_image_of_mem F (show (x,y) ∈ S from ⟨⟨hx, hy⟩, le_of_not_gt hd⟩))).trans
      (le_max_left _ _)

/-- Extend any continuous power estimate near the diagonal to a compact set of pairs. -/
theorem power_bound_of_near_diagonal {U K : Set (E n)} (hKU : K ⊆ U) (hK : IsCompact K)
    {F : P n → ℝ} (hF : ContinuousOn F ((U ×ˢ U) ∩ offDiag)) (s : ℝ)
    {r C : ℝ} (hr : 0 < r)
    (hnear : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ‖x - y‖ < r → F (x,y) ≤ C * ‖x - y‖ ^ s) :
    ∃ D : ℝ, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → F (x,y) ≤ D * ‖x - y‖ ^ s := by
  have hpos {z : P n} (hz : z ∈ (U ×ˢ U) ∩ offDiag) : 0 < ‖z.1 - z.2‖ := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr hz.2
  have hc : ContinuousOn (fun z : P n => F z / ‖z.1 - z.2‖ ^ s) ((U ×ˢ U) ∩ offDiag) :=
    hF.div ((continuous_fst.sub continuous_snd).norm.continuousOn.rpow_const
      (fun z hz => Or.inl (hpos hz).ne')) (fun z hz => (Real.rpow_pos_of_pos (hpos hz) _).ne')
  obtain ⟨D, hD⟩ := bounded_of_near_diagonal hKU hK hc hr (C := C) (by
    intro x hx y hy hxy hd
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) s)).mpr
      (hnear x hx y hy hxy hd))
  exact ⟨D, fun x hx y hy hxy =>
    (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) s)).mp
      (hD x hx y hy hxy)⟩

/-- Compact-set criterion for the first-order part of the Green kernel estimate. -/
theorem green_first_order_globalize {U K : Set (E n)} (hU : IsOpen U)
    (hKU : K ⊆ U) (hK : IsCompact K) {G' : P n → ℂ}
    (hd : ContDiffOn ℝ 1 G' ((U ×ˢ U) ∩ offDiag))
    {r C : ℝ} (hr : 0 < r)
    (hnear : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ‖x - y‖ < r →
      ‖G' (x, y)‖ + ‖x - y‖ * ‖fderiv ℝ G' (x, y)‖ ≤ C * ‖x - y‖ ^ (2 * alpha n - n)) :
    ∃ D : ℝ, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      ‖G' (x, y)‖ + ‖x - y‖ * ‖fderiv ℝ G' (x, y)‖ ≤ D * ‖x - y‖ ^ (2 * alpha n - n) := by
  have ho : IsOpen ((U ×ˢ U) ∩ (offDiag : Set (P n))) :=
    (hU.prod hU).inter isClosed_diagonal.isOpen_compl
  have hg := hd.continuousOn_fderiv_of_isOpen ho le_rfl
  exact power_bound_of_near_diagonal hKU hK
    (hd.continuousOn.norm.add ((continuous_fst.sub continuous_snd).norm.continuousOn.mul hg.norm))
    (2 * alpha n - n) hr hnear

/-- Compact-set criterion for each higher derivative of the smooth Green kernel. -/
theorem green_higher_order_globalize {U K : Set (E n)} (hU : IsOpen U)
    (hKU : K ⊆ U) (hK : IsCompact K) {G' : P n → ℂ}
    (hd : ContDiffOn ℝ ∞ G' ((U ×ˢ U) ∩ offDiag)) (k : ℕ)
    {r C : ℝ} (hr : 0 < r)
    (hnear : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ‖x - y‖ < r →
      ‖iteratedFDeriv ℝ k G' (x, y)‖ ≤ C * ‖x - y‖ ^ ((2 : ℝ) - n - k)) :
    ∃ D : ℝ, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      ‖iteratedFDeriv ℝ k G' (x, y)‖ ≤ D * ‖x - y‖ ^ ((2 : ℝ) - n - k) := by
  have ho : IsOpen ((U ×ˢ U) ∩ (offDiag : Set (P n))) :=
    (hU.prod hU).inter isClosed_diagonal.isOpen_compl
  exact power_bound_of_near_diagonal hKU hK
    (ContinuousOn.continuousOn_iteratedFDeriv hd ho (by simp)).norm ((2 : ℝ) - n - k) hr hnear

end LocalCalderon.Thm21.GB
