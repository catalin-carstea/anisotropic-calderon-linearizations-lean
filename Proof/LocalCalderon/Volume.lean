module

public import Proof.LocalCalderon.Geometry
import Mathlib

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Filter Matrix
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, E n)

-- Adapted from Proof/CalderonPatch/BoundaryMetric.lean (calderon-theorem-1-1)
theorem coeff_contDiffOn (g : Metric n M) (p : M) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => coeff g p x i j) (extChartAt J p).target := by
  let e := extChartAt J p
  let _ : RiemannianBundle (fun x : M => TangentSpace J x) := ⟨g.toRiemannianMetric⟩
  have haxis (i : Fin n) : ContMDiffOn K (ModelWithCorners.tangent J) ∞
      (fun x : E n => (⟨e.symm x, mfderivWithin K J e.symm (range J) x (axis i)⟩ :
        TangentBundle J M)) e.target := by
    let σ : E n → TangentBundle K (E n) := fun x => ⟨x, axis i⟩
    have hσ : ContMDiff K (ModelWithCorners.tangent K) ∞ σ := by
      let d := tangentBundleModelSpaceDiffeomorph K ⊤
      have hpair : ContMDiff K (ModelWithCorners.prod K K) ∞
          (fun x : E n => (x, axis i)) := contMDiff_id.prodMk contMDiff_const
      rw [chartedSpaceSelf_prod] at hpair
      exact d.symm.contMDiff.comp hpair
    have hi : ContMDiffOn K J ∞ e.symm e.target := contMDiffOn_extChartAt_symm (I := J) p
    have hD := hi.contMDiffOn_tangentMapWithin (m := ∞)
      (by simp) (uniqueDiffOn_extChartAt_target (I := J) p).uniqueMDiffOn
    refine (hD.comp hσ.contMDiffOn (fun x hx => hx)).congr ?_
    intro x hx
    change _ = (⟨e.symm x, mfderivWithin K J e.symm e.target x (axis i)⟩ : TangentBundle J M)
    rw [mfderivWithin_congr_set (extChartAt_target_eventuallyEqSet_of_mem hx)]
  rw [← contMDiffOn_iff_contDiffOn]
  exact (haxis i).inner_bundle (haxis j)


-- Adapted from Proof/CalderonPatch/BoundaryMetric.lean (chartMetric_posDef)
theorem coeff_posDef (g : Metric n M) (p : M) {y : E n} (hy : y ∈ (extChartAt J p).target) :
    (coeff g p y).PosDef := by
  let e := extChartAt J p
  let D : E n →L[ℝ] TangentSpace J (e.symm y) := mfderivWithin K J e.symm (range J) y
  let b := g.inner (e.symm y)
  have hD : D.IsInvertible := isInvertible_mfderivWithin_extChartAt_symm (I := J) hy
  have hc : ∀ i j, coeff g p y i j = b (D (axis i)) (D (axis j)) := fun i j => rfl
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [conjTranspose_apply, hc, star_trivial]
    exact g.symm _ _ _
  · intro v hv
    let v' : E n := WithLp.toLp 2 v
    have hv' : v' ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    have hsum : D v' = ∑ i : Fin n, v i • D (axis i) := by
      have : v' = ∑ i : Fin n, v i • axis i := by
        ext k
        simp [v', axis, Pi.single_apply]
      rw [this, map_sum]
      simp only [map_smul]
    have hq : v ⬝ᵥ (coeff g p y *ᵥ v) = b (D v') (D v') := by
      rw [hsum]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
        smul_eq_mul, dotProduct, mulVec, hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      rw [g.symm _ (D (axis i)) (D (axis x))]
      ring
    rw [show star v = v from star_trivial v]
    rw [hq]
    exact g.pos _ _ (fun h => hv' (hD.injective (h.trans (D.map_zero).symm)))


theorem coeff_det_pos (g : Metric n M) (p : M) {y : E n} (hy : y ∈ (extChartAt J p).target) :
    0 < (coeff g p y).det :=
  (coeff_posDef g p hy).det_pos

theorem coeff_det_continuousOn (g : Metric n M) (p : M) :
    ContinuousOn (fun y => Real.sqrt (coeff g p y).det) (extChartAt J p).target := by
  have h : ContinuousOn (fun y => (coeff g p y).det) (extChartAt J p).target := by
    simp only [Matrix.det_apply']
    refine continuousOn_finsetSum _ fun σ _ => ?_
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_finsetProd _ fun i _ => ?_
    exact (coeff_contDiffOn g p _ _).continuousOn
  exact Real.continuous_sqrt.comp_continuousOn h

section Measure

variable [MeasurableSpace M] [BorelSpace M]

theorem measurableSet_extChartAt_target (p : M) : MeasurableSet (extChartAt J p).target := by
  rw [extChartAt_target]
  exact (((chartAt (EuclideanHalfSpace n) p).open_target.preimage
    (J).continuous_symm).measurableSet).inter (J).isClosed_range.measurableSet

theorem measurableSet_extChartAt_source (p : M) : MeasurableSet (extChartAt J p).source :=
  (isOpen_extChartAt_source (I := J) p).measurableSet


/-- The extended chart as a homeomorphism of its source onto its target. -/
def chartHomeo (p : M) : (extChartAt J p).source ≃ₜ (extChartAt J p).target where
  toEquiv := (extChartAt J p).toEquiv
  continuous_toFun :=
    (continuousOn_iff_continuous_restrict.mp (continuousOn_extChartAt (I := J) p)).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_restrict.mp (continuousOn_extChartAt_symm (I := J) p)).subtype_mk _

theorem chartHomeo_coe (p : M) (x : (extChartAt J p).source) :
    ((chartHomeo p x : (extChartAt J p).target) : E n) = extChartAt J p x := rfl

theorem chartHomeo_symm_coe (p : M) (y : (extChartAt J p).target) :
    (((chartHomeo p).symm y : (extChartAt J p).source) : M) = (extChartAt J p).symm y := rfl

/-- The chart density as a measure on the chart target. -/
def chartMeasure (g : Metric n M) (p : M) : Measure (E n) :=
  (volume.restrict (extChartAt J p).target).withDensity
    (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det))

theorem chartMeasure_aemeasurable (g : Metric n M) (p : M) :
    AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det))
      (volume.restrict (extChartAt J p).target) :=
  (((coeff_det_continuousOn g p).aemeasurable (measurableSet_extChartAt_target (n := n) p)).ennreal_ofReal)

/-- Transport of the measure through the chart homeomorphism on subtypes. -/
theorem comap_map_chart {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) (p : M) :
    (μ.comap (Subtype.val : (extChartAt J p).source → M)).map (chartHomeo p) =
      (chartMeasure g p).comap (Subtype.val : (extChartAt J p).target → E n) := by
  have hS := measurableSet_extChartAt_source (n := n) p
  have hT := measurableSet_extChartAt_target (n := n) p
  have hmap := hμ p
  ext B hB
  rw [Measure.map_apply (chartHomeo p).measurable hB,
    (MeasurableEmbedding.subtypeVal hS).comap_apply,
    (MeasurableEmbedding.subtypeVal hT).comap_apply]
  have hB' : MeasurableSet (Subtype.val '' B : Set (E n)) := hT.subtype_image hB
  have himg : (Subtype.val : (extChartAt J p).source → M) '' ((chartHomeo p) ⁻¹' B) =
      (extChartAt J p).source ∩ (extChartAt J p) ⁻¹' (Subtype.val '' B) := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.2, ⟨chartHomeo p s, hs, rfl⟩⟩
    · rintro ⟨hx, t, ht, hte⟩
      refine ⟨⟨x, hx⟩, ?_, rfl⟩
      have : chartHomeo p ⟨x, hx⟩ = t := Subtype.ext hte.symm
      show chartHomeo p ⟨x, hx⟩ ∈ B
      rw [this]; exact ht
  rw [himg]
  have hμe : (μ.restrict (extChartAt J p).source).map (extChartAt J p) (Subtype.val '' B) =
      μ ((extChartAt J p).source ∩ (extChartAt J p) ⁻¹' (Subtype.val '' B)) := by
    rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt (I := J) p).aemeasurable hS) hB',
      Measure.restrict_apply' hS, inter_comm]
  rw [← hμe, hmap]
  rfl


theorem chartMeasure_restrict (g : Metric n M) (p : M) :
    (chartMeasure g p).restrict (extChartAt J p).target = chartMeasure g p := by
  have hT := measurableSet_extChartAt_target (n := n) p
  unfold chartMeasure
  rw [restrict_withDensity hT, Measure.restrict_restrict hT, inter_self]

theorem chartDensity_ne_zero (g : Metric n M) (p : M) {y : E n} (hy : y ∈ (extChartAt J p).target) :
    ENNReal.ofReal (Real.sqrt (coeff g p y).det) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (coeff_det_pos g p hy))).ne'

/-- Chart formula for measures of arbitrary subsets of the chart source. -/
theorem MetricVolume.measure_eq_chartMeasure {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (p : M) {s : Set M} (hs : s ⊆ (extChartAt J p).source) :
    μ s = chartMeasure g p ((extChartAt J p) '' s) := by
  have hS := measurableSet_extChartAt_source (n := n) p
  have hT := measurableSet_extChartAt_target (n := n) p
  have h1 : μ s = (μ.comap (Subtype.val : (extChartAt J p).source → M))
      ((Subtype.val : (extChartAt J p).source → M) ⁻¹' s) := by
    rw [(MeasurableEmbedding.subtypeVal hS).comap_apply, Subtype.image_preimage_coe,
      inter_eq_right.mpr hs]
  have h2 := comap_map_chart hμ p
  have h3 : (μ.comap (Subtype.val : (extChartAt J p).source → M))
      ((Subtype.val : (extChartAt J p).source → M) ⁻¹' s) =
      ((chartMeasure g p).comap (Subtype.val : (extChartAt J p).target → E n))
        ((chartHomeo p) '' ((Subtype.val : (extChartAt J p).source → M) ⁻¹' s)) := by
    rw [← h2]
    have := (chartHomeo p).toMeasurableEquiv.map_apply
      (μ := μ.comap (Subtype.val : (extChartAt J p).source → M))
      ((chartHomeo p) '' ((Subtype.val : (extChartAt J p).source → M) ⁻¹' s))
    rw [Homeomorph.toMeasurableEquiv_coe] at this
    rw [this, (chartHomeo p).preimage_image]
  rw [h1, h3, (MeasurableEmbedding.subtypeVal hT).comap_apply]
  congr 1
  ext y
  constructor
  · rintro ⟨t, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨chartHomeo p ⟨x, hs hx⟩, ⟨⟨x, hs hx⟩, hx, rfl⟩, rfl⟩

theorem MetricVolume.measure_zero_iff_chart {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (p : M) {s : Set M} (hs : s ⊆ (extChartAt J p).source) :
    μ s = 0 ↔ volume ((extChartAt J p) '' s) = 0 := by
  have hT := measurableSet_extChartAt_target (n := n) p
  have hsub : (extChartAt J p) '' s ⊆ (extChartAt J p).target :=
    fun _ ⟨x, hx, h⟩ => h ▸ (extChartAt J p).map_source (hs hx)
  rw [hμ.measure_eq_chartMeasure p hs, chartMeasure, withDensity_apply_eq_zero' (chartMeasure_aemeasurable g p),
    Measure.restrict_apply' hT]
  have : {x | ENNReal.ofReal (Real.sqrt (coeff g p x).det) ≠ 0} ∩ (extChartAt J p) '' s ∩
      (extChartAt J p).target = (extChartAt J p) '' s := by
    ext y
    constructor
    · exact fun h => h.1.2
    · exact fun h => ⟨⟨chartDensity_ne_zero g p (hsub h), h⟩, hsub h⟩
  rw [this]

theorem MetricVolume.ae_iff_chart {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (p : M) (P : M → Prop) :
    (∀ᵐ x ∂μ.restrict (extChartAt J p).source, P x) ↔
      ∀ᵐ y ∂(volume : Measure (E n)).restrict (extChartAt J p).target, P ((extChartAt J p).symm y) := by
  have hS := measurableSet_extChartAt_source (n := n) p
  have hT := measurableSet_extChartAt_target (n := n) p
  rw [ae_iff, ae_iff, Measure.restrict_apply' hS, Measure.restrict_apply' hT]
  have hsub : {x | ¬ P x} ∩ (extChartAt J p).source ⊆ (extChartAt J p).source := inter_subset_right
  rw [hμ.measure_zero_iff_chart p hsub]
  have : (extChartAt J p) '' ({x | ¬ P x} ∩ (extChartAt J p).source) =
      {y | ¬ P ((extChartAt J p).symm y)} ∩ (extChartAt J p).target := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
      refine ⟨?_, (extChartAt J p).map_source hxs⟩
      simpa only [mem_setOf_eq, (extChartAt J p).left_inv hxs] using hx
    · rintro ⟨hy, hyt⟩
      exact ⟨(extChartAt J p).symm y, ⟨hy, (extChartAt J p).map_target hyt⟩,
        (extChartAt J p).right_inv hyt⟩
  rw [this]

theorem MetricVolume.integral_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) (p : M) {f : M → F}
    (hf : ∀ x, x ∉ (extChartAt J p).source → f x = 0) :
    ∫ x, f x ∂μ = ∫ y in (extChartAt J p).target,
      Real.sqrt (coeff g p y).det • f ((extChartAt J p).symm y) := by
  have hS := measurableSet_extChartAt_source (n := n) p
  have hT := measurableSet_extChartAt_target (n := n) p
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf, ← integral_subtype_comap hS f]
  have h2 := comap_map_chart hμ p
  have := integral_map_equiv (μ := μ.comap (Subtype.val : (extChartAt J p).source → M))
    (chartHomeo p).toMeasurableEquiv (fun t => f (((chartHomeo p).symm t : (extChartAt J p).source) : M))
  rw [Homeomorph.toMeasurableEquiv_coe] at this
  have h3 : ∫ x : (extChartAt J p).source, f (x : M)
      ∂(μ.comap (Subtype.val : (extChartAt J p).source → M)) =
      ∫ t : (extChartAt J p).target, f (((chartHomeo p).symm t : (extChartAt J p).source) : M)
        ∂((μ.comap (Subtype.val : (extChartAt J p).source → M)).map (chartHomeo p)) := by
    rw [this]
    simp only [Homeomorph.symm_apply_apply]
  rw [h3, h2]
  have h4 := integral_subtype_comap (μ := chartMeasure g p) hT
    (fun y => f ((extChartAt J p).symm y))
  have h5 : ∫ t : (extChartAt J p).target, f (((chartHomeo p).symm t : (extChartAt J p).source) : M)
      ∂((chartMeasure g p).comap (Subtype.val : (extChartAt J p).target → E n)) =
      ∫ t : (extChartAt J p).target, f ((extChartAt J p).symm (t : E n))
      ∂((chartMeasure g p).comap (Subtype.val : (extChartAt J p).target → E n)) := rfl
  rw [h5, h4, chartMeasure_restrict, chartMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul₀ (chartMeasure_aemeasurable g p)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]


-- Adapted from Proof/CalderonPatch/MetricVolumeFinite.lean (calderon-theorem-1-1)
theorem MetricVolume.isLocallyFiniteMeasure {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) : IsLocallyFiniteMeasure μ := by
  refine ⟨fun p => ?_⟩
  let e := extChartAt J p
  let d : E n → ℝ := fun x => Real.sqrt (coeff g p x).det
  have hT := measurableSet_extChartAt_target (n := n) p
  have hc : ContinuousOn d e.target := coeff_det_continuousOn g p
  have hep : e p ∈ e.target := mem_extChartAt_target p
  have hNear : ∀ᶠ x in 𝓝[e.target] e p, d x < d (e p) + 1 :=
    (hc (e p) hep).eventually_lt continuousWithinAt_const (lt_add_one _)
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhdsWithin_iff.mp hNear
  let O := e.source ∩ e ⁻¹' Metric.ball (e p) r
  have hOpen : IsOpen O := (continuousOn_extChartAt (I := J) p).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := J) p) Metric.isOpen_ball
  have hpO : p ∈ O := ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩
  refine ⟨O, hOpen.mem_nhds hpO, ?_⟩
  have hB : MeasurableSet (Metric.ball (e p) r) := Metric.isOpen_ball.measurableSet
  rw [hμ.measure_eq_chartMeasure p inter_subset_left]
  have hsub : e '' O ⊆ Metric.ball (e p) r ∩ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.2, e.map_source hx.1⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [chartMeasure, withDensity_apply _ (hB.inter hT), Measure.restrict_restrict (hB.inter hT)]
  rw [inter_assoc, inter_self]
  have hBound : ∀ᵐ x ∂(volume : Measure (E n)).restrict (Metric.ball (e p) r ∩ e.target),
      ENNReal.ofReal (d x) ≤ ENNReal.ofReal (d (e p) + 1) := by
    filter_upwards [ae_restrict_mem (hB.inter hT)] with x hx
    exact ENNReal.ofReal_le_ofReal (hrB hx).le
  refine (lintegral_mono_ae hBound).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)

theorem MetricVolume.isFiniteMeasure [CompactSpace M] {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) : IsFiniteMeasure μ := by
  have := hμ.isLocallyFiniteMeasure
  exact ⟨isCompact_univ.measure_lt_top⟩

theorem MetricVolume.pos_of_isOpen {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {s : Set M} (hs : IsOpen s) (hne : s.Nonempty) : 0 < μ s := by
  obtain ⟨p, hp⟩ := hne
  let e := extChartAt J p
  obtain ⟨W, hW, hWeq⟩ := continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := J) p) s hs
  have hepW : e p ∈ W := by
    have : e p ∈ e.symm ⁻¹' s ∩ e.target :=
      ⟨by
        show e.symm (e p) ∈ s
        rw [e.left_inv (mem_extChartAt_source p)]; exact hp,
        mem_extChartAt_target p⟩
    rw [hWeq] at this
    exact this.1
  have hTO : ∃ O, IsOpen O ∧ e.target = O ∩ range J := by
    refine ⟨((𝓡∂ n).symm) ⁻¹' (chartAt (EuclideanHalfSpace n) p).target, ?_, extChartAt_target (𝓡∂ n) p⟩
    exact (chartAt (EuclideanHalfSpace n) p).open_target.preimage (𝓡∂ n).continuous_symm
  obtain ⟨O, hO, hOeq⟩ := hTO
  have hepO : e p ∈ O := by
    have := mem_extChartAt_target (I := J) p
    rw [hOeq] at this
    exact this.1
  have hepR : e p ∈ range J := extChartAt_target_subset_range (I := J) p (mem_extChartAt_target p)
  have hcl := (𝓡∂ n).range_subset_closure_interior hepR
  obtain ⟨y, hyWO, hyI⟩ := mem_closure_iff.mp hcl (W ∩ O) (hW.inter hO) ⟨hepW, hepO⟩
  let U := W ∩ O ∩ interior (range J)
  have hUo : IsOpen U := (hW.inter hO).inter isOpen_interior
  have hUne : U.Nonempty := ⟨y, hyWO, hyI⟩
  have hUT : U ⊆ e.target := fun z hz => by
    rw [hOeq]; exact ⟨hz.1.2, interior_subset hz.2⟩
  have hUs : e.symm '' U ⊆ s := by
    rintro _ ⟨z, hz, rfl⟩
    have : z ∈ e.symm ⁻¹' s ∩ e.target := by
      rw [hWeq]; exact ⟨hz.1.1, hUT hz⟩
    exact this.1
  have hUS : e.symm '' U ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hUT hz)
  have himg : e '' (e.symm '' U) = U := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [e.right_inv (hUT hw)]
    · intro hz
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.right_inv (hUT hz)⟩
  refine lt_of_lt_of_le ?_ (measure_mono hUs)
  rw [pos_iff_ne_zero, Ne, hμ.measure_zero_iff_chart p hUS, himg]
  exact (hUo.measure_pos volume hUne).ne'

end Measure

end LocalCalderon
