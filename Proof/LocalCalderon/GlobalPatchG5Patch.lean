module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! # G5: coordinate patches around interior points -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

section Patch

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

theorem GP.exists_patch {x : M} (hx : x ∈ (J).interior M) {Ω : Set M} (hΩ : IsOpen Ω)
    (hxΩ : x ∈ Ω) : ∃ c : CoordPatch n M, c.φ 0 = x ∧ IsConnected (c.U : Set (E n)) ∧
      c.φ '' (c.U : Set (E n)) ⊆ Ω := by
  set e := extChartAt J x with he
  set y0 := e x with hy0
  have hxs : x ∈ e.source := mem_extChartAt_source x
  have hint : ∀ z ∈ e.source, z ∈ (J).interior M ↔ e z ∈ interior e.target := fun z hz =>
    (J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x)
      (by rw [← extChartAt_source J x] at *; exact hz)
  have hy0i : y0 ∈ interior e.target := (hint x hxs).1 hx
  set T' : Set (E n) := interior e.target ∩ e.symm ⁻¹' Ω with hT'
  have hT'o : IsOpen T' :=
    ((continuousOn_extChartAt_symm (I := J) x).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hΩ
  have hy0T : y0 ∈ T' := ⟨hy0i, by
    show e.symm (e x) ∈ Ω
    rw [e.left_inv hxs]; exact hxΩ⟩
  obtain ⟨r, hr, hball⟩ := _root_.Metric.isOpen_iff.1 hT'o y0 hy0T
  have hmem : ∀ y ∈ _root_.Metric.ball (0 : E n) r, y0 + y ∈ T' := fun y hy => hball (by
    rw [_root_.Metric.mem_ball, dist_eq_norm]; simpa [add_sub_cancel_left] using (mem_ball_zero_iff.1 hy))
  have hmemT : ∀ y ∈ _root_.Metric.ball (0 : E n) r, y0 + y ∈ e.target := fun y hy =>
    interior_subset (hmem y hy).1
  let φ : E n → M := fun y => e.symm (y0 + y)
  let ψ : M → E n := fun z => e z - y0
  have hφ : ∀ y ∈ _root_.Metric.ball (0 : E n) r, φ y ∈ e.source := fun y hy => e.map_target (hmemT y hy)
  have himg : φ '' _root_.Metric.ball (0 : E n) r = e.source ∩ e ⁻¹' _root_.Metric.ball y0 r := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hφ y hy, ?_⟩
      show e (e.symm (y0 + y)) ∈ _root_.Metric.ball y0 r
      rw [e.right_inv (hmemT y hy), _root_.Metric.mem_ball, dist_eq_norm]; simpa using mem_ball_zero_iff.1 hy
    · rintro ⟨hzs, hze⟩
      refine ⟨e z - y0, ?_, ?_⟩
      · rw [mem_ball_zero_iff]
        have hze' : e z ∈ _root_.Metric.ball y0 r := hze
        rw [_root_.Metric.mem_ball, dist_eq_norm] at hze'; exact hze'
      · show e.symm (y0 + (e z - y0)) = z
        rw [add_sub_cancel]; exact e.left_inv hzs
  refine ⟨⟨⟨_root_.Metric.ball 0 r, _root_.Metric.isOpen_ball⟩, _root_.Metric.mem_ball_self hr, φ, ψ, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : ContMDiffOn Ie Ie ∞ (fun y : E n => y0 + y) (_root_.Metric.ball (0 : E n) r) :=
      (contDiff_const.add contDiff_id).contMDiff.contMDiffOn
    exact (contMDiffOn_extChartAt_symm (I := J) (n := ∞) x).comp h1 (fun y hy => hmemT y hy)
  · have h1 : ContMDiff Ie Ie ∞ (fun y : E n => y - y0) :=
      (contDiff_id.sub contDiff_const).contMDiff
    refine h1.comp_contMDiffOn ((contMDiffOn_extChartAt (I := J) (n := ∞) (x := x)).mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    have : φ y ∈ (extChartAt J x).source := hφ y hy
    rwa [extChartAt_source] at this
  · intro y hy
    show e (e.symm (y0 + y)) - y0 = y
    rw [e.right_inv (hmemT y hy)]; simp
  · change IsOpen (φ '' _root_.Metric.ball (0 : E n) r)
    rw [himg]
    exact (continuousOn_extChartAt (I := J) x).isOpen_inter_preimage (isOpen_extChartAt_source (I := J) x)
      _root_.Metric.isOpen_ball
  · rintro _ ⟨y, hy, rfl⟩
    refine (hint (φ y) (hφ y hy)).2 ?_
    show e (e.symm (y0 + y)) ∈ _
    rw [e.right_inv (hmemT y hy)]; exact (hmem y hy).1
  · show e.symm (y0 + 0) = x
    rw [add_zero]; exact e.left_inv hxs
  · exact (convex_ball (0 : E n) r).isConnected ⟨0, _root_.Metric.mem_ball_self hr⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hmem y hy).2

end Patch

end LocalCalderon.Global
