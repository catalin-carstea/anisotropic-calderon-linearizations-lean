module

public import Proof.LocalCalderon.Volume
import Mathlib

/-! Transfer of lintegrals and a.e. measurability through a chart with `MetricVolume`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n

/-- Lintegral over `M` of a function living on a compact-ish piece of a chart. -/
theorem lintegral_chart_eq {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {K : Set (E n)} (hKT : K ⊆ (extChartAt J p).target) (hKm : MeasurableSet K)
    {G : E n → ℝ≥0∞} (hG : AEMeasurable G (volume.restrict K)) (hGK : ∀ y ∉ K, G y = 0) :
    ∫⁻ x, (extChartAt J p).source.indicator (fun x => G (extChartAt J p x)) x ∂μ =
      ∫⁻ y in K, ENNReal.ofReal (Real.sqrt (coeff g p y).det) * G y := by
  have hS := measurableSet_extChartAt_source (n := n) p
  have hT := measurableSet_extChartAt_target (n := n) p
  rw [lintegral_indicator hS]
  have heae : AEMeasurable (extChartAt J p) (μ.restrict (extChartAt J p).source) :=
    (continuousOn_extChartAt (I := J) p).aemeasurable hS
  have hG' : AEMeasurable G (volume.restrict (extChartAt J p).target) := by
    have : G = K.indicator G := by
      ext y
      by_cases hy : y ∈ K
      · simp [hy]
      · simp [hy, hGK y hy]
    rw [this, aemeasurable_indicator_iff₀ hKm.nullMeasurableSet,
      Measure.restrict_restrict hKm, inter_eq_left.2 hKT]
    exact hG
  have hmap := hμ p
  have hGd : AEMeasurable G ((volume.restrict (extChartAt J p).target).withDensity
      fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det)) :=
    hG'.mono_ac (withDensity_absolutelyContinuous _ _)
  have hG'' : AEMeasurable G (Measure.map (extChartAt J p) (μ.restrict (extChartAt J p).source)) := by
    rw [hmap]
    exact hGd
  rw [← lintegral_map' hG'' heae, hmap,
    lintegral_withDensity_eq_lintegral_mul₀ (chartMeasure_aemeasurable g p) hG']
  have hsupp : Function.support (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det) * G y) ⊆ K :=
    fun y hy => by
      by_contra hyK
      exact hy (by simp [hGK y hyK])
  change ∫⁻ a in (extChartAt J p).target, ENNReal.ofReal (Real.sqrt (coeff g p a).det) * G a = _
  rw [setLIntegral_eq_of_support_subset (hsupp.trans hKT),
    setLIntegral_eq_of_support_subset hsupp]

/-- A.e. strong measurability of a function on `M` from a chart representative on a compact
subset of the chart target. -/
theorem aestronglyMeasurable_of_chart [T2Space M] {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (p : M) {K : Set (E n)} (hK : IsCompact K)
    (hKT : K ⊆ (extChartAt J p).target) {f : M → ℂ}
    (hf : AEStronglyMeasurable (fun y => f ((extChartAt J p).symm y)) (volume.restrict K)) :
    AEStronglyMeasurable f (μ.restrict ((extChartAt J p).symm '' K)) := by
  have hS := measurableSet_extChartAt_source (n := n) p
  set P := (extChartAt J p).symm '' K with hP
  have hPc : IsCompact P :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm (I := J) p).mono hKT)
  have hPm : MeasurableSet P := hPc.isClosed.measurableSet
  have hPS : P ⊆ (extChartAt J p).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (extChartAt J p).map_target (hKT hy)
  have heae : AEMeasurable (extChartAt J p) (μ.restrict P) :=
    ((continuousOn_extChartAt (I := J) p).aemeasurable hS).mono_measure (Measure.restrict_mono hPS le_rfl)
  have hac : Measure.map (extChartAt J p) (μ.restrict P) ≪ volume.restrict K := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
    rw [Measure.map_apply_of_aemeasurable heae hs, Measure.restrict_apply' hPm]
    have hsub : extChartAt J p ⁻¹' s ∩ P ⊆ (extChartAt J p).source := inter_subset_right.trans hPS
    rw [hμ.measure_zero_iff_chart p hsub]
    rw [Measure.restrict_apply hs] at hs0
    refine measure_mono_null ?_ hs0
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨hx1, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx2
    rwa [(extChartAt J p).right_inv (hKT hy)]
  have h2 := (hf.mono_ac hac).comp_aemeasurable heae
  refine h2.congr ?_
  filter_upwards [ae_restrict_mem hPm] with x hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hxS : (extChartAt J p).symm y ∈ (extChartAt J p).source :=
    (extChartAt J p).map_target (hKT hy)
  simp only [Function.comp_apply]
  rw [(extChartAt J p).left_inv hxS]

end LocalCalderon
