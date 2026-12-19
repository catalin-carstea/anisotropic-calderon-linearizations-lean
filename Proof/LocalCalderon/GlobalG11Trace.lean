module

public import Proof.LocalCalderon.GlobalG11Chart
import Proof.LocalCalderon.GlobalPatchG3Test
import Proof.LocalCalderon.GlobalPatchG3Weak
import Proof.LocalCalderon.GreenB0Setup
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ n

theorem mem_chartOverlap_of_mem_patch (c : CoordPatch n M) (p : M) {z : E n}
    (hz : z ∈ (extChartAt J p).target)
    (hx : (extChartAt J p).symm z ∈ c.φ '' (c.U : Set (E n))) :
    z ∈ chartOverlap c p := by
  let e := extChartAt J p
  obtain ⟨y, hy, he⟩ := hx
  have hyS : c.φ y ∈ e.source := by rw [he]; exact e.map_target hz
  have h := GP.chi_mem_interior c p (show y ∈ GP.W c p from ⟨hy, hyS⟩)
  rw [he, e.right_inv hz] at h
  exact ⟨h, ⟨y, hy, he⟩⟩

theorem patch_chart_local (c : CoordPatch n M) (p : M) {u : E n → ℂ}
    {Du : E n → E n →L[ℝ] ℂ} (hH : H1Loc c.U u Du)
    (huc : HasCompactSupport u) (hs : tsupport u ⊆ (c.U : Set (E n)))
    (hDu : ∀ x ∉ tsupport u, Du x = 0) :
    let e := extChartAt J p
    let w := patchExt c u ∘ e.symm
    let d := fun i z => patchForm c Du (e.symm z) (frame p z i)
    ∀ z ∈ e.target, ∃ r > 0,
      MemLp w 2 (volume.restrict (_root_.Metric.ball z r ∩ range J)) ∧
      (∀ i, MemLp (d i) 2 (volume.restrict (_root_.Metric.ball z r ∩ range J))) ∧
      (∀ i, TauCeti.HasWeakLineDerivOn volume ⟨_root_.Metric.ball z r, _root_.Metric.isOpen_ball⟩
        (e.target.indicator w) (e.target.indicator (d i)) (axis i)) := by
  dsimp only
  intro z hz
  let e := extChartAt J p
  let w := patchExt c u ∘ e.symm
  let d := fun i z => patchForm c Du (e.symm z) (frame p z i)
  change ∃ r > 0, MemLp w 2 (volume.restrict (_root_.Metric.ball z r ∩ range J)) ∧
    (∀ i, MemLp (d i) 2 (volume.restrict (_root_.Metric.ball z r ∩ range J))) ∧
    ∀ i, TauCeti.HasWeakLineDerivOn volume ⟨_root_.Metric.ball z r, _root_.Metric.isOpen_ball⟩
      (e.target.indicator w) (e.target.indicator (d i)) (axis i)
  let T := c.φ '' tsupport u
  have hT : IsClosed T := (GP.isCompact_image_tsupport c huc hs).isClosed
  have hd_zero : ∀ x ∉ T, patchForm c Du x = 0 := by
    intro x hx
    by_cases himg : x ∈ c.φ '' (c.U : Set (E n))
    · obtain ⟨y, hy, rfl⟩ := himg
      have hn : y ∉ tsupport u := fun h => hx ⟨y, h, rfl⟩
      simp [patchForm, show c.φ y ∈ c.φ '' (c.U : Set (E n)) from ⟨y, hy, rfl⟩,
        c.left_inv y hy, hDu y hn]
      ext v
      rfl
    · simp [patchForm, himg]
  by_cases hxt : e.symm z ∈ T
  · have hzo := mem_chartOverlap_of_mem_patch c p hz (image_mono hs hxt)
    obtain ⟨r, hr, hball⟩ := _root_.Metric.nhds_basis_closedBall.mem_iff.mp
      ((chartOverlap c p).isOpen.mem_nhds hzo)
    let B : Opens (E n) := ⟨_root_.Metric.ball z r, _root_.Metric.isOpen_ball⟩
    let K := _root_.Metric.closedBall z r
    have hK : IsCompact K := isCompact_closedBall _ _
    have hBK : (B : Set (E n)) ⊆ K := _root_.Metric.ball_subset_closedBall
    have hF : ContDiffOn ℝ 1 (chartPull c p) (chartOverlap c p) :=
      (chartPull_contDiffOn c p).of_le (by simp)
    have hdet : ∀ x ∈ K, (fderiv ℝ (chartPull c p) x).det ≠ 0 :=
      fun x hx => chartPull_det_ne c p (hball hx)
    have himg : chartPull c p '' K ⊆ (c.U : Set (E n)) := by
      rintro _ ⟨x, hx, rfl⟩
      exact chartPull_mem c p (hball hx)
    have himgc := hK.image_of_continuousOn (hF.continuousOn.mono hball)
    have hLw := (hH.1 _ himg himgc).comp_restrict_of_isCompact (chartOverlap c p).isOpen
      hF hdet hK hball
    have hLd := (hH.2.1 _ himg himgc).comp_fderiv_restrict_of_isCompact
      (chartOverlap c p).isOpen hF hdet hK hball
    have hw2 : MemLp w 2 (volume.restrict K) :=
      hLw.ae_eq (ae_restrict_of_forall_mem hK.measurableSet fun x hx =>
        (chartPull_value c p u (hball hx)).symm)
    have hd2 : ∀ i, MemLp (d i) 2 (volume.restrict K) := fun i =>
      (Thm21.GK0.memLp_apply1 hLd (axis i)).ae_eq (ae_restrict_of_forall_mem hK.measurableSet
        fun x hx => (chartPull_jet c p Du (hball hx) i).symm)
    have hW := hH.2.2.comp_contDiffOn_diffeo (U := chartOverlap c p) hF
      (fun x hx => chartPull_det_ne c p hx) (fun x hx => chartPull_mem c p hx)
    refine ⟨r, hr, hw2.mono_measure (Measure.restrict_mono (inter_subset_left.trans hBK) le_rfl),
      fun i => (hd2 i).mono_measure (Measure.restrict_mono (inter_subset_left.trans hBK) le_rfl),
      fun i => ?_⟩
    have hwB := (hW.hasWeakLineDerivOn (axis i)).mono (hBK.trans hball)
    refine (hwB.congr_ae ?_).congr_ae_deriv ?_
    · refine ae_restrict_of_forall_mem B.isOpen.measurableSet fun x hx => ?_
      have hxO := hball (hBK hx)
      rw [indicator_of_mem (interior_subset hxO.1)]
      exact (chartPull_value c p u hxO).symm
    · refine ae_restrict_of_forall_mem B.isOpen.measurableSet fun x hx => ?_
      have hxO := hball (hBK hx)
      rw [indicator_of_mem (interior_subset hxO.1)]
      exact (chartPull_jet c p Du hxO i).symm
  · obtain ⟨O, hO, hOT⟩ := chartTarget_relOpen (n := n) p
    obtain ⟨V, hV, hVT⟩ := continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := J) p)
      Tᶜ hT.isOpen_compl
    have hzOV : z ∈ O ∩ V := by
      refine ⟨(hOT ▸ hz).1, ?_⟩
      have hz' : z ∈ (extChartAt J p).symm ⁻¹' Tᶜ ∩ (extChartAt J p).target := ⟨hxt, hz⟩
      exact (hVT ▸ hz').1
    obtain ⟨r, hr, hball⟩ := _root_.Metric.nhds_basis_ball.mem_iff.mp
      ((hO.inter hV).mem_nhds hzOV)
    let B : Opens (E n) := ⟨_root_.Metric.ball z r, _root_.Metric.isOpen_ball⟩
    have hzero : ∀ x ∈ (B : Set (E n)), x ∈ e.target → w x = 0 ∧ ∀ i, d i x = 0 := by
      intro x hx hxT
      have hVx : x ∈ V ∩ (extChartAt J p).target := ⟨(hball hx).2, hxT⟩
      rw [← hVT] at hVx
      exact ⟨GP.testFn_eq_zero c u hVx.1, fun i => by
        change patchForm c Du (e.symm x) (frame p x i) = 0
        rw [hd_zero (e.symm x) hVx.1]
        rfl⟩
    have hsubset : (B : Set (E n)) ∩ range J ⊆ e.target := by
      intro x hx
      rw [hOT]
      exact ⟨(hball hx.1).1, hx.2⟩
    have hBm : MeasurableSet ((B : Set (E n)) ∩ range J) :=
      B.isOpen.measurableSet.inter (J).isClosed_range.measurableSet
    refine ⟨r, hr, MemLp.zero.ae_eq (ae_restrict_of_forall_mem hBm fun x hx =>
      (hzero x hx.1 (hsubset hx)).1.symm), fun i =>
      MemLp.zero.ae_eq (ae_restrict_of_forall_mem hBm fun x hx =>
        ((hzero x hx.1 (hsubset hx)).2 i).symm), fun i => ?_⟩
    refine ((TauCeti.hasWeakLineDerivOn_zero (μ := (volume : Measure (E n)))
      (Ω := B) (F := ℂ) (v := axis i)).congr_ae ?_).congr_ae_deriv ?_
    · exact ae_restrict_of_forall_mem B.isOpen.measurableSet fun x hx => by
        by_cases hxT : x ∈ e.target
        · simp [hxT, (hzero x hx hxT).1]
        · simp [hxT]
    · exact ae_restrict_of_forall_mem B.isOpen.measurableSet fun x hx => by
        by_cases hxT : x ∈ e.target
        · simp [hxT, (hzero x hx hxT).2 i]
        · simp [hxT]

theorem patchExt_h1Zero (c : CoordPatch n M) {u : E n → ℂ}
    {Du : E n → E n →L[ℝ] ℂ} (hH : H1Loc c.U u Du)
    (huc : HasCompactSupport u) (hs : tsupport u ⊆ (c.U : Set (E n)))
    (hDu : ∀ x ∉ tsupport u, Du x = 0) : H1Zero (patchExt c u) (patchForm c Du) := by
  intro p
  let e := extChartAt J p
  let w := patchExt c u ∘ e.symm
  let d := fun i z => patchForm c Du (e.symm z) (frame p z i)
  have hloc := patch_chart_local c p hH huc hs hDu
  have hV := chartTarget_relOpen (n := n) p
  refine zero_trace_chart_of_local hV
    (localL2_of_local hV.subset_range fun z hz => ?_)
    (fun i => localL2_of_local hV.subset_range fun z hz => ?_) fun z hz => ?_
  · obtain ⟨r, hr, hw, _, _⟩ := hloc z hz
    exact ⟨r, hr, hw⟩
  · obtain ⟨r, hr, _, hd, _⟩ := hloc z hz
    exact ⟨r, hr, hd i⟩
  · obtain ⟨r, hr, _, _, hg⟩ := hloc z hz
    exact ⟨r, hr, hg⟩

end LocalCalderon.Global.G11
