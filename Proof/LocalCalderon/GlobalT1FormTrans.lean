module

public import Proof.LocalCalderon.H10Frame
import Mathlib

/-! # Chart transitions on the interior of a chart target (B1, part 1)

For preferred charts `p`, `a` of `M` and `y` in the interior of the target of `p` with
`(extChartAt J p).symm y` in the source of `a`, the transition `φ = e_a ∘ e_p.symm` is smooth,
maps into the interior of the target of `a`, and its derivative is `dch a x` applied to the
frame of `p`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T1Form
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

/-- The transition map between preferred charts. -/
def trans (p a : M) : E n → E n := extChartAt J a ∘ (extChartAt J p).symm

/-- The interior of the target of `p`, intersected with the preimage of the source of `a`. -/
def overlap (p a : M) : Set (E n) :=
  interior (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' (extChartAt J a).source

theorem isOpen_overlap (p a : M) : IsOpen (overlap (n := n) p a) :=
  (continuousOn_extChartAt_symm (I := J) p).mono interior_subset |>.isOpen_inter_preimage
    isOpen_interior (isOpen_extChartAt_source (I := J) a)

theorem interior_target_subset (p : M) :
    interior (extChartAt J p).target ⊆ interior (range J) :=
  interior_mono (extChartAt_target_subset_range p)

theorem isInteriorPoint_iff_chart (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) :
    (J).IsInteriorPoint x ↔ extChartAt J p x ∈ interior (extChartAt J p).target :=
  ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p)
    (by simpa using hx)

theorem trans_mem_interior {p a : M} {y : E n} (hy : y ∈ overlap (n := n) p a) :
    trans (n := n) p a y ∈ interior (extChartAt J a).target := by
  obtain ⟨hy1, hy2⟩ := hy
  have hyt : y ∈ (extChartAt J p).target := interior_subset hy1
  have hxp : (extChartAt J p).symm y ∈ (extChartAt J p).source := (extChartAt J p).map_target hyt
  have h1 : (J).IsInteriorPoint ((extChartAt J p).symm y) := by
    rw [isInteriorPoint_iff_chart p hxp, (extChartAt J p).right_inv hyt]; exact hy1
  exact (isInteriorPoint_iff_chart a hy2).1 h1

theorem contDiffOn_trans (p a : M) : ContDiffOn ℝ ∞ (trans (n := n) p a) (overlap (n := n) p a) := by
  refine (contDiffOn_ext_coord_change (I := J) (n := ∞) a p).mono ?_
  intro y hy
  exact ⟨interior_subset hy.1, hy.2⟩

theorem fderiv_trans_eq (p a : M) {y : E n} (hy : y ∈ overlap (n := n) p a) :
    fderiv ℝ (trans (n := n) p a) y =
      (dch a ((extChartAt J p).symm y)).comp
        (mfderivWithin 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) y) := by
  obtain ⟨hy1, hy2⟩ := hy
  have hyt : y ∈ (extChartAt J p).target := interior_subset hy1
  have hint : range J ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 (interior_target_subset p hy1)
  have h1 : MDifferentiableAt J 𝓘(ℝ, E n) (extChartAt J a) ((extChartAt J p).symm y) :=
    mdifferentiableAt_extChartAt (by simpa using hy2)
  have h2 : MDifferentiableWithinAt 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) y :=
    mdifferentiableWithinAt_extChartAt_symm hyt
  have h3 := mfderivWithin_comp (I := 𝓘(ℝ, E n)) (I' := J) (I'' := 𝓘(ℝ, E n))
    (g := extChartAt J a) (f := (extChartAt J p).symm) (s := range J) (u := univ) y
    h1.mdifferentiableWithinAt h2 (fun _ _ => mem_univ _) (by
      rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact (uniqueDiffWithinAt_of_mem_nhds hint))
  rw [mfderivWithin_univ] at h3
  have h4 : mfderivWithin 𝓘(ℝ, E n) 𝓘(ℝ, E n) (trans (n := n) p a) (range J) y =
      fderiv ℝ (trans (n := n) p a) y := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds hint]
    ext v; rfl
  rw [← h4]
  exact h3

theorem fderiv_trans_axis (p a : M) {y : E n} (hy : y ∈ overlap (n := n) p a) (i : Fin n) :
    fderiv ℝ (trans (n := n) p a) y (axis i) =
      dch a ((extChartAt J p).symm y) (frame p y i) := by
  rw [fderiv_trans_eq p a hy]; rfl

theorem det_fderiv_trans_ne (p a : M) {y : E n} (hy : y ∈ overlap (n := n) p a) :
    (fderiv ℝ (trans (n := n) p a) y).det ≠ 0 := by
  have hyt : y ∈ (extChartAt J p).target := interior_subset hy.1
  have h1 : ContinuousLinearMap.IsInvertible (dch a ((extChartAt J p).symm y)) :=
    isInvertible_mfderiv_extChartAt (by simpa using hy.2)
  have h2 := isInvertible_mfderivWithin_extChartAt_symm (I := J) (x := p) hyt
  obtain ⟨A, hA⟩ := h1
  obtain ⟨B, hB⟩ := h2
  rw [fderiv_trans_eq p a hy, ← hA, ← hB]
  exact (B.trans A).toLinearEquiv.isUnit_det'.ne_zero

end LocalCalderon.Global.T1Form
