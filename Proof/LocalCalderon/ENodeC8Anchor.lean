module

public import Proof.LocalCalderon.ENodeC8CrossLevelPlan
public import Proof.LocalCalderon.ENodeC8OpenGlue
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace MeasureTheory
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 Src
variable {n : ℕ}

/-- A compact tube about a segment contained in an open set, with an open
connected interior tube containing both endpoints. -/
theorem segment_tube {q w : P n} {D : Set (P n)} (hD : IsOpen D)
    (hseg : segment ℝ q w ⊆ D) :
    ∃ V K : Set (P n), IsOpen V ∧ IsConnected V ∧ q ∈ V ∧ w ∈ V ∧
      V ⊆ K ∧ IsCompact K ∧ K ⊆ D := by
  have hsc : IsCompact (segment ℝ q w) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ,hδ,hsub⟩ := hsc.exists_cthickening_subset_open hD hseg
  let V := Metric.thickening δ (segment ℝ q w)
  let K := Metric.cthickening δ (segment ℝ q w)
  have hq : q ∈ V := Metric.self_subset_thickening hδ _ (left_mem_segment ℝ q w)
  have hw : w ∈ V := Metric.self_subset_thickening hδ _ (right_mem_segment ℝ q w)
  exact ⟨V,K,Metric.isOpen_thickening,((convex_segment q w).thickening δ).isConnected ⟨q,hq⟩,
    hq,hw,Metric.thickening_subset_cthickening _ _,hsc.cthickening,hsub⟩

/-- If the normalized crossing has a compact tube in the prescribed side,
the continuation agrees throughout that tube once it agrees on the input. -/
theorem agree_on_cross_tube {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {src : P n → ℂ}
    {X : CrossPlan n} {D V : Set (P n)} {F F' : P n → ℂ}
    (hF : WeakSrc L₁ L₂ src D F) (hF' : WeakSrc L₁ L₂ src X.output F')
    (he : F' =ᵐ[volume.restrict (X.output ∩ X.input)] F)
    (hVo : IsOpen V) (hVc : IsConnected V) (hVD : V ⊆ D) (hVX : V ⊆ X.output)
    (hVU : V ⊆ UU U) (hne : (V ∩ X.input).Nonempty) :
    F' =ᵐ[volume.restrict V] F := by
  have hIn : IsOpen X.input := (X.open₁.prod X.sOpen₂).union (X.sOpen₁.prod X.open₂)
  exact weakSrc_unique h₁ h₂ hVo hVc hVU (weakSrc_mono hF' hVX) (weakSrc_mono hF hVD)
    (hVo.inter hIn) hne inter_subset_left
    (ae_restrict_of_ae_restrict_of_subset (inter_subset_inter_left _ hVX) he)

end LocalCalderon.Thm21.Geom.C8
