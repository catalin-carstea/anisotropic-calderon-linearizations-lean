module

public import Proof.LocalCalderon.GlobalPatchMetric
import Mathlib

/-! # G2, G2' : metric volume in a coordinate patch -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section Jacobian

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

theorem GP.inner_congr_point (g : Metric n M) {x x' : M} (h : x = x') (v w : E n) :
    g.inner x v w = g.inner x' v w := by subst h; rfl

/-- Jacobian matrix of a map `E n → E n`. -/
def GP.jacMat (L : E n →L[ℝ] E n) : Matrix (Fin n) (Fin n) ℝ := fun k i => L (axis i) k

theorem GP.det_jacMat (L : E n →L[ℝ] E n) : (GP.jacMat L).det = L.det := by
  have := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (L : E n →ₗ[ℝ] E n)
  rw [ContinuousLinearMap.det, ← this]
  congr 1

theorem GP.pullMetric_eq (g : Metric n M) (c : CoordPatch n M) (p : M) {y : E n}
    (hy : y ∈ GP.W c p) :
    pullMetric g c.φ y = (GP.jacMat (fderiv ℝ (extChartAt J p ∘ c.φ) y))ᵀ *
      coeff g p (extChartAt J p (c.φ y)) * GP.jacMat (fderiv ℝ (extChartAt J p ∘ c.φ) y) := by
  set L := fderiv ℝ (extChartAt J p ∘ c.φ) y with hL
  have hpt : c.φ y = (extChartAt J p).symm (extChartAt J p (c.φ y)) := ((extChartAt J p).left_inv hy.2).symm
  have hv : ∀ i, (mfderiv Ie J c.φ y (axis i) : E n) =
      ∑ k, GP.jacMat L k i • (frame p (extChartAt J p (c.φ y)) k : E n) := fun i =>
    GP.mfderiv_axis_eq c p hy.1 hy.2 i
  ext i j
  have h1 : pullMetric g c.φ y i j = g.inner ((extChartAt J p).symm (extChartAt J p (c.φ y)))
      (mfderiv Ie J c.φ y (axis i) : E n) (mfderiv Ie J c.φ y (axis j) : E n) :=
    GP.inner_congr_point g hpt _ _
  rw [h1, hv i, hv j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coeff, map_sum, map_smul,
    _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem GP.jg_eq (g : Metric n M) (c : CoordPatch n M) (p : M) {y : E n} (hy : y ∈ GP.W c p) :
    Thm21.Jg (pullMetric g c.φ) y = |(fderiv ℝ (extChartAt J p ∘ c.φ) y).det| *
      Real.sqrt (coeff g p (extChartAt J p (c.φ y))).det := by
  unfold Thm21.Jg
  rw [GP.pullMetric_eq g c p hy, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    GP.det_jacMat]
  rw [show (fderiv ℝ (extChartAt J p ∘ c.φ) y).det * (coeff g p (extChartAt J p (c.φ y))).det *
      (fderiv ℝ (extChartAt J p ∘ c.φ) y).det = ((fderiv ℝ (extChartAt J p ∘ c.φ) y).det) ^ 2 *
      (coeff g p (extChartAt J p (c.φ y))).det by ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem GP.measurableSet_inter_preimage (c : CoordPatch n M) [MeasurableSpace M] [BorelSpace M]
    {B : Set M} (hB : MeasurableSet B) :
    MeasurableSet ((c.U : Set (E n)) ∩ c.φ ⁻¹' B) := by
  have hc : Continuous ((c.U : Set (E n)).restrict c.φ) :=
    continuousOn_iff_continuous_restrict.mp c.smooth.continuousOn
  have := c.U.isOpen.measurableSet.subtype_image (hc.measurable hB)
  convert this using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_setOf_eq, Subtype.exists,
    exists_and_right, exists_eq_right, Set.restrict]
  tauto

theorem GP.measurableSet_inter_preimage_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] {s : Set α} (hs : IsOpen s) {f : α → β} (hf : ContinuousOn f s) {B : Set β}
    (hB : MeasurableSet B) : MeasurableSet (s ∩ f ⁻¹' B) := by
  have hc : Continuous (s.restrict f) := continuousOn_iff_continuous_restrict.mp hf
  have := hs.measurableSet.subtype_image (hc.measurable hB)
  convert this using 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image, mem_setOf_eq, Subtype.exists,
    exists_and_right, exists_eq_right, Set.restrict]
  tauto

theorem GP.injOn_chi (c : CoordPatch n M) (p : M) :
    InjOn (extChartAt J p ∘ c.φ) (GP.W c p) := by
  intro y hy z hz h
  have h1 : c.φ y = c.φ z := (extChartAt J p).injOn hy.2 hz.2 h
  rw [← c.left_inv y hy.1, ← c.left_inv z hz.1, h1]

section MeasureLocal

variable [MeasurableSpace M] [BorelSpace M]

theorem GP.measure_local {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) (p : M) {B : Set M} (hB : MeasurableSet B) :
    μ (B ∩ (extChartAt J p).source ∩ c.φ '' (c.U : Set (E n))) =
      ∫⁻ y in GP.W c p ∩ c.φ ⁻¹' B, ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) := by
  set e := extChartAt J p with he
  have hT := measurableSet_extChartAt_target (n := n) p
  have hVB : MeasurableSet (GP.W c p ∩ c.φ ⁻¹' B) := by
    have := GP.measurableSet_inter_preimage c (hB.inter (isOpen_extChartAt_source (I := J) p).measurableSet)
    convert this using 1
    ext y; simp only [GP.W, mem_inter_iff, mem_preimage]; tauto
  have hD : B ∩ e.source ∩ c.φ '' (c.U : Set (E n)) ⊆ e.source :=
    fun x hx => hx.1.2
  have himg : e '' (B ∩ e.source ∩ c.φ '' (c.U : Set (E n))) =
      (e ∘ c.φ) '' (GP.W c p ∩ c.φ ⁻¹' B) := by
    ext z
    constructor
    · rintro ⟨x, ⟨⟨hxB, hxS⟩, y, hyU, rfl⟩, rfl⟩
      exact ⟨y, ⟨⟨hyU, hxS⟩, hxB⟩, rfl⟩
    · rintro ⟨y, ⟨⟨hyU, hyS⟩, hyB⟩, rfl⟩
      exact ⟨c.φ y, ⟨⟨hyB, hyS⟩, y, hyU, rfl⟩, rfl⟩
  rw [hμ.measure_eq_chartMeasure p hD, chartMeasure, withDensity_apply', Measure.restrict_restrict' hT,
    himg]
  have hsub : (e ∘ c.φ) '' (GP.W c p ∩ c.φ ⁻¹' B) ⊆ e.target := by
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
    exact e.map_source hy.2
  rw [inter_eq_left.mpr hsub]
  have hχ := GP.contDiffOn_chi c p
  have hf' : ∀ y ∈ GP.W c p ∩ c.φ ⁻¹' B,
      HasFDerivWithinAt (e ∘ c.φ) (fderiv ℝ (e ∘ c.φ) y) (GP.W c p ∩ c.φ ⁻¹' B) y := fun y hy =>
    (((hχ.differentiableOn (by simp)) y hy.1).differentiableAt
      ((GP.isOpen_W c p).mem_nhds hy.1)).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hVB hf'
    ((GP.injOn_chi c p).mono inter_subset_left)]
  refine setLIntegral_congr_fun hVB fun y hy => ?_
  rw [GP.jg_eq g c p hy.1, ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

/-- The measure on the patch with density `Jg`. -/
def GP.patchMeasure (g : Metric n M) (c : CoordPatch n M) : Measure (E n) :=
  (volume.restrict (c.U : Set (E n))).withDensity (fun y => ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y))

theorem GP.aemeasurable_phi (g : Metric n M) (c : CoordPatch n M) :
    AEMeasurable c.φ (GP.patchMeasure g c) :=
  (c.smooth.continuousOn.aemeasurable c.U.isOpen.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem GP.restrict_eq_map [CompactSpace M] {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (c : CoordPatch n M) :
    μ.restrict (c.φ '' (c.U : Set (E n))) = (GP.patchMeasure g c).map c.φ := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p : M => (extChartAt J p).source)
    fun p _ => extChartAt_source_mem_nhds (I := J) p
  have hcov : ⋃ p : (t : Set M), (extChartAt J p.1).source = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht.2 (mem_univ x))
    exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  refine Measure.ext_of_iUnion_eq_univ hcov fun p => ?_
  have hS := measurableSet_extChartAt_source (n := n) p.1
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    Measure.restrict_apply (hB.inter hS), Measure.map_apply_of_aemeasurable (GP.aemeasurable_phi g c) (hB.inter hS)]
  rw [GP.measure_local hμ c p.1 hB, GP.patchMeasure, withDensity_apply',
    Measure.restrict_restrict' c.U.isOpen.measurableSet]
  congr 2
  ext y
  simp only [GP.W, mem_inter_iff, mem_preimage]
  tauto

theorem GP.measure_patch [CompactSpace M] {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (c : CoordPatch n M) {B : Set M} (hB : MeasurableSet B) :
    μ (B ∩ c.φ '' (c.U : Set (E n))) =
      ∫⁻ y in (c.U : Set (E n)) ∩ c.φ ⁻¹' B, ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) := by
  have h := congrArg (fun m : Measure M => m B) (GP.restrict_eq_map hμ c)
  rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable (GP.aemeasurable_phi g c) hB,
    GP.patchMeasure, withDensity_apply', Measure.restrict_restrict' c.U.isOpen.measurableSet,
    inter_comm] at h
  rw [inter_comm B, inter_comm (c.U : Set (E n))]
  exact h

theorem GP.jg_pos (g : Metric n M) (c : CoordPatch n M) {y : E n} (hy : y ∈ (c.U : Set (E n))) :
    0 < Thm21.Jg (pullMetric g c.φ) y :=
  Real.sqrt_pos.mpr (GP.pullMetric_posDef g c hy).det_pos

theorem GP.jg_continuousOn (g : Metric n M) (c : CoordPatch n M) :
    ContinuousOn (Thm21.Jg (pullMetric g c.φ)) (c.U : Set (E n)) := by
  have h : ContinuousOn (fun y => (pullMetric g c.φ y).det) (c.U : Set (E n)) := by
    simp only [Matrix.det_apply']
    refine continuousOn_finsetSum _ fun σ _ => ?_
    refine ContinuousOn.mul continuousOn_const ?_
    refine continuousOn_finsetProd _ fun i _ => ?_
    exact (GP.pullMetric_contDiffOn g c _ _).continuousOn
  exact Real.continuous_sqrt.comp_continuousOn h

theorem GP.aemeasurable_density (g : Metric n M) (c : CoordPatch n M) :
    AEMeasurable (fun y => ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y))
      (volume.restrict (c.U : Set (E n))) :=
  ((GP.jg_continuousOn g c).aemeasurable c.U.isOpen.measurableSet).ennreal_ofReal

theorem GP.patchMeasure_eq_zero_iff (g : Metric n M) (c : CoordPatch n M) (A : Set (E n)) :
    GP.patchMeasure g c A = 0 ↔ volume (A ∩ (c.U : Set (E n))) = 0 := by
  unfold GP.patchMeasure
  rw [withDensity_apply_eq_zero' (GP.aemeasurable_density g c),
    Measure.restrict_apply' c.U.isOpen.measurableSet]
  have : {y | ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) ≠ 0} ∩ A ∩ (c.U : Set (E n)) =
      A ∩ (c.U : Set (E n)) := by
    ext y
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · exact fun h => ⟨⟨(ENNReal.ofReal_pos.mpr (GP.jg_pos g c h.2)).ne', h.1⟩, h.2⟩
  rw [this]

end MeasureLocal

/-- The restriction of `φ` to the patch is a measurable embedding of the subtype. -/
theorem GP.measurableEmbedding [MeasurableSpace M] [BorelSpace M] (c : CoordPatch n M) :
    MeasurableEmbedding (fun x : ↥(c.U : Set (E n)) => c.φ x) := by
  have hc : Continuous (fun x : ↥(c.U : Set (E n)) => c.φ x) :=
    continuousOn_iff_continuous_restrict.mp c.smooth.continuousOn
  refine ⟨?_, hc.measurable, ?_⟩
  · intro x y hxy
    exact Subtype.ext (by rw [← c.left_inv x.1 x.2, ← c.left_inv y.1 y.2]; exact congrArg c.ψ hxy)
  · intro s hs
    have h1 : MeasurableSet (c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' (Subtype.val '' s : Set (E n))) :=
      GP.measurableSet_inter_preimage_of_continuousOn c.isOpen_image c.inv_smooth.continuousOn
        (c.U.isOpen.measurableSet.subtype_image hs)
    convert h1 using 1
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x.1, x.2, rfl⟩, ?_⟩
      show c.ψ (c.φ x.1) ∈ (Subtype.val '' s : Set (E n))
      rw [c.left_inv x.1 x.2]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨⟨y, hyU, rfl⟩, hz⟩
      have hz' : c.ψ (c.φ y) ∈ (Subtype.val '' s : Set (E n)) := hz
      rw [c.left_inv y hyU] at hz'
      obtain ⟨x, hx, hxy⟩ := hz'
      refine ⟨x, hx, ?_⟩
      show c.φ x.1 = c.φ y
      rw [hxy]

end Jacobian

section Statements

variable (n) [NeZero n] (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]

theorem ae_patch : ae_patchStmt n M := by
  intro _ _ _ _ _ _ g μ hμ c P
  have hS : MeasurableSet (c.φ '' (c.U : Set (E n))) := c.isOpen_image.measurableSet
  rw [ae_iff, ae_iff, Measure.restrict_apply' hS, Measure.restrict_apply' c.U.isOpen.measurableSet]
  constructor
  · intro h
    obtain ⟨B, hNB, hBm, hB0⟩ := exists_measurable_superset_of_null h
    have h1 := GP.measure_patch hμ c hBm
    have h2 : μ (B ∩ c.φ '' (c.U : Set (E n))) = 0 := measure_mono_null inter_subset_left hB0
    rw [h2] at h1
    have h3 : GP.patchMeasure g c (c.φ ⁻¹' B) = 0 := by
      unfold GP.patchMeasure
      rw [withDensity_apply', Measure.restrict_restrict' c.U.isOpen.measurableSet, inter_comm]
      exact h1.symm
    rw [GP.patchMeasure_eq_zero_iff] at h3
    refine measure_mono_null ?_ h3
    rintro y ⟨hy, hyU⟩
    exact ⟨hNB ⟨hy, ⟨y, hyU, rfl⟩⟩, hyU⟩
  · intro h
    obtain ⟨A, hNA, hAm, hA0⟩ := exists_measurable_superset_of_null h
    have hA'm : MeasurableSet (A ∩ (c.U : Set (E n))) := hAm.inter c.U.isOpen.measurableSet
    have hA'0 : volume (A ∩ (c.U : Set (E n))) = 0 := measure_mono_null inter_subset_left hA0
    have hBm : MeasurableSet (c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' (A ∩ (c.U : Set (E n)))) :=
      GP.measurableSet_inter_preimage_of_continuousOn c.isOpen_image c.inv_smooth.continuousOn hA'm
    have h1 := GP.measure_patch hμ c hBm
    have h2 : (c.U : Set (E n)) ∩ c.φ ⁻¹' (c.φ '' (c.U : Set (E n)) ∩ c.ψ ⁻¹' (A ∩ (c.U : Set (E n)))) =
        A ∩ (c.U : Set (E n)) := by
      ext y
      constructor
      · rintro ⟨hyU, -, hy⟩
        rw [mem_preimage, c.left_inv y hyU] at hy
        exact hy
      · rintro ⟨hyA, hyU⟩
        refine ⟨hyU, ⟨y, hyU, rfl⟩, ?_⟩
        rw [mem_preimage, c.left_inv y hyU]
        exact ⟨hyA, hyU⟩
    rw [h2, setLIntegral_measure_zero _ _ hA'0] at h1
    refine measure_mono_null ?_ h1
    rintro x ⟨hx, y, hyU, rfl⟩
    refine ⟨⟨⟨y, hyU, rfl⟩, ?_⟩, ⟨y, hyU, rfl⟩⟩
    rw [mem_preimage, c.left_inv y hyU]
    exact ⟨hNA ⟨hx, hyU⟩, hyU⟩

theorem integral_patch : integral_patchStmt n M := by
  intro _ _ _ _ _ _ g μ hμ c F
  have hUm : MeasurableSet (c.U : Set (E n)) := c.U.isOpen.measurableSet
  have hS : MeasurableSet (c.φ '' (c.U : Set (E n))) := c.isOpen_image.measurableSet
  set ν := GP.patchMeasure g c with hν
  have hmap : (ν.comap (Subtype.val : ↥(c.U : Set (E n)) → E n)).map
      (fun x : ↥(c.U : Set (E n)) => c.φ x) = μ.restrict (c.φ '' (c.U : Set (E n))) := by
    ext B hB
    rw [Measure.map_apply (GP.measurableEmbedding c).measurable hB,
      (MeasurableEmbedding.subtypeVal hUm).comap_apply, Measure.restrict_apply hB,
      GP.measure_patch hμ c hB, hν, GP.patchMeasure, withDensity_apply',
      Measure.restrict_restrict' hUm]
    congr 2
    ext y
    simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right, mem_inter_iff]
    tauto
  have h1 : ∫ x in c.φ '' (c.U : Set (E n)), F x ∂μ =
      ∫ y in (c.U : Set (E n)), F (c.φ y) ∂ν := by
    rw [← integral_subtype_comap hUm, ← (GP.measurableEmbedding c).integral_map, hmap]
  rw [h1, hν, GP.patchMeasure, restrict_withDensity hUm, Measure.restrict_restrict hUm, inter_self,
    integral_withDensity_eq_integral_toReal_smul₀ (GP.aemeasurable_density g c)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Thm21.Jg, Complex.real_smul]

end Statements


end LocalCalderon.Global
