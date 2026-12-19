module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! # G2a and G2b: existence of the metric volume and nullity of the boundary -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

section G2a

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

theorem G2.metricVolume_tauCetiVolume (g : Metric (m + 1) M) :
    MetricVolume g (tauCetiVolume g) := by
  intro p
  let := g.rb
  have := g.isContinuousRiemannianBundle
  have hS := measurableSet_extChartAt_source (n := m + 1) p
  have hT := measurableSet_extChartAt_target (n := m + 1) p
  have hsrc : (chartAt (EuclideanHalfSpace (m + 1)) p).source = (extChartAt (𝓡∂ (m + 1)) p).source :=
    (extChartAt_source (𝓡∂ (m + 1)) p).symm
  ext B hB
  show _ = _
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt (I := 𝓡∂ (m + 1)) p).aemeasurable hS) hB,
    Measure.restrict_apply' hS]
  set e := extChartAt (𝓡∂ (m + 1)) p with he
  have hs' : MeasurableSet (e ⁻¹' B ∩ e.source) := by
    have hc : Continuous (e.source.restrict e) :=
      continuousOn_iff_continuous_restrict.mp (continuousOn_extChartAt (I := 𝓡∂ (m + 1)) p)
    have := hS.subtype_image (hc.measurable hB)
    convert this using 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image, mem_setOf_eq, Subtype.exists, exists_and_right,
      exists_eq_right, Set.restrict]
    tauto
  have hAT : e '' (e ⁻¹' B ∩ e.source) = B ∩ e.target := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      exact ⟨hx1, e.map_source hx2⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨e.symm y, ⟨?_, e.map_target hy2⟩, e.right_inv hy2⟩
      show e (e.symm y) ∈ B
      rw [e.right_inv hy2]; exact hy1
  have hA : MeasurableSet (B ∩ e.target) := hB.inter hT
  have hAT' : B ∩ e.target ⊆ e.target := inter_subset_right
  show TauCeti.riemannianVolume (𝓡∂ (m + 1)) M (e ⁻¹' B ∩ e.source) = _
  rw [TauCeti.riemannianVolume_apply_of_subset (α := p) (by rw [hsrc]; exact inter_subset_right),
    TauCeti.chartRiemannianVolume_apply p hs', inter_assoc, inter_self, hAT,
    withDensity_apply _ hB, Measure.restrict_restrict hB,
    setLIntegral_addHaar_congr_measurableSpace (Module.finBasis ℝ (E (m + 1))) _ _
      TauCeti.extChartAtMeasurableSpaceE inferInstance TauCeti.extChartAtBorelSpaceE inferInstance,
    TauCeti.EuclideanSpace.finBasis_addHaar_eq_smul_volume, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hA fun y hy => ?_
  have := stdDensity_eq_sqrt_det_coeff g p (hAT' hy)
  rw [TauCeti.stdChartVolumeDensity_def] at this
  rw [← this, ENNReal.ofReal_mul (TauCeti.EuclideanSpace.finBasisAddHaarFactor_pos _).le]

end G2a

section G2b

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

theorem G2.extChart_boundary_mem_frontier (p : M) {x : M} (hx : x ∈ (extChartAt (𝓡∂ n) p).source)
    (hb : x ∈ (𝓡∂ n).boundary M) : extChartAt (𝓡∂ n) p x ∈ frontier (range (𝓡∂ n)) := by
  by_contra hnf
  have hR : extChartAt (𝓡∂ n) p x ∈ range (𝓡∂ n) :=
    extChartAt_target_subset_range (I := 𝓡∂ n) p ((extChartAt (𝓡∂ n) p).map_source hx)
  have hint : extChartAt (𝓡∂ n) p x ∈ interior (range (𝓡∂ n)) := by
    rw [← closure_diff_interior] at hnf
    by_contra h
    exact hnf ⟨subset_closure hR, h⟩
  obtain ⟨O, hO, hOT⟩ : ∃ O, IsOpen O ∧ (extChartAt (𝓡∂ n) p).target = O ∩ range (𝓡∂ n) :=
    ⟨((𝓡∂ n).symm) ⁻¹' (chartAt (EuclideanHalfSpace n) p).target,
      (chartAt (EuclideanHalfSpace n) p).open_target.preimage (𝓡∂ n).continuous_symm,
      extChartAt_target (𝓡∂ n) p⟩
  have hxT : extChartAt (𝓡∂ n) p x ∈ (extChartAt (𝓡∂ n) p).target :=
    (extChartAt (𝓡∂ n) p).map_source hx
  have hxO : extChartAt (𝓡∂ n) p x ∈ O := by rw [hOT] at hxT; exact hxT.1
  have hI : extChartAt (𝓡∂ n) p x ∈ interior (extChartAt (𝓡∂ n) p).target := by
    rw [hOT, interior_inter, hO.interior_eq]; exact ⟨hxO, hint⟩
  have hxs : x ∈ (chartAt (EuclideanHalfSpace n) p).source := by
    simpa [extChartAt_source] using hx
  have hi : (𝓡∂ n).IsInteriorPoint x :=
    ((𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p) hxs).2 hI
  exact ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).1 hi hb

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem G2.boundary_null {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) :
    μ ((𝓡∂ n).boundary M) = 0 := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p : M => (extChartAt (𝓡∂ n) p).source)
    fun p _ => extChartAt_source_mem_nhds (I := 𝓡∂ n) p
  have hcov : (𝓡∂ n).boundary M ⊆ ⋃ p ∈ (t : Set M), ((𝓡∂ n).boundary M ∩ (extChartAt (𝓡∂ n) p).source) := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht.2 (mem_univ x))
    exact Set.mem_iUnion₂.2 ⟨p, hp, hx, hxp⟩
  refine measure_mono_null hcov ((measure_biUnion_null_iff t.countable_toSet).2 fun p _ => ?_)
  rw [hμ.measure_zero_iff_chart p inter_subset_right]
  refine measure_mono_null ?_ (((𝓡∂ n).convex_range).addHaar_frontier (μ := (volume : Measure (E n))))
  rintro _ ⟨x, ⟨hxb, hxs⟩, rfl⟩
  exact G2.extChart_boundary_mem_frontier p hxs hxb

end G2b

section Stmts

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

theorem exists_metricVolume : exists_metricVolumeStmt n M := by
  intro _ _ _ _ _ _ g
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact ⟨tauCetiVolume g, G2.metricVolume_tauCetiVolume g⟩

theorem boundary_null : boundary_nullStmt n M := by
  intro _ _ _ _ _ _ g μ hμ
  exact G2.boundary_null hμ

end Stmts

end LocalCalderon.Global
