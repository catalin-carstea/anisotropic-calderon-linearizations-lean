module

public import Proof.LocalCalderon.H10Frame
import Mathlib

/-! # Chart transfer of lower integrals -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n

theorem MetricVolume.lintegral_chart_le {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (p : M) {K : Set (E n)} (hK : MeasurableSet K)
    (hKT : K ⊆ (extChartAt J p).target) {m : ℝ}
    (hmK : ∀ y ∈ K, m ≤ Real.sqrt (coeff g p y).det) {F : M → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal m * ∫⁻ y in K, F ((extChartAt J p).symm y) ≤ ∫⁻ x, F x ∂μ := by
  set e := extChartAt J p with he_def
  have hT := measurableSet_extChartAt_target (n := n) p
  have hS := measurableSet_extChartAt_source (n := n) p
  have hmap : (μ.restrict e.source).map e = (volume.restrict e.target).withDensity
      (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det)) := hμ p
  set d : E n → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det) with hd_def
  have hsymm : AEMeasurable e.symm (volume.restrict e.target) :=
    (continuousOn_extChartAt_symm p).aemeasurable hT
  set G : E n → ℝ≥0∞ := K.indicator (fun y => F (e.symm y)) with hG_def
  have hG : AEMeasurable G (volume.restrict e.target) :=
    (hF.comp_aemeasurable hsymm).indicator hK
  have he : AEMeasurable e (μ.restrict e.source) := (continuousOn_extChartAt p).aemeasurable hS
  have hd : AEMeasurable d (volume.restrict e.target) := chartMeasure_aemeasurable g p
  calc ENNReal.ofReal m * ∫⁻ y in K, F (e.symm y)
      = ∫⁻ y in K, ENNReal.ofReal m * F (e.symm y) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ y in K, d y * F (e.symm y) :=
        setLIntegral_mono' hK fun y hy =>
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (hmK y hy)) _
    _ = ∫⁻ y in e.target, (d * G) y := by
        have h1 : ∀ y, (d * G) y = K.indicator (fun y => d y * F (e.symm y)) y := by
          intro y
          by_cases hy : y ∈ K
          · simp [hG_def, hy]
          · simp [hG_def, hy]
        simp_rw [h1]
        rw [lintegral_indicator hK, Measure.restrict_restrict hK, inter_eq_left.2 hKT]
    _ = ∫⁻ y, G y ∂((volume.restrict e.target).withDensity d) :=
        (lintegral_withDensity_eq_lintegral_mul₀ hd hG).symm
    _ = ∫⁻ y, G y ∂((μ.restrict e.source).map e) := by rw [hmap]
    _ = ∫⁻ x in e.source, G (e x) ∂μ := by
        refine lintegral_map' ?_ he
        rw [hmap]; exact hG.mono_ac (withDensity_absolutelyContinuous _ _)
    _ ≤ ∫⁻ x in e.source, F x ∂μ := by
        refine setLIntegral_mono' hS fun x hx => ?_
        by_cases hy : e x ∈ K
        · simp [hG_def, hy, e.left_inv hx]
        · simp [hG_def, hy]
    _ ≤ ∫⁻ x, F x ∂μ := setLIntegral_le_lintegral _ _

end LocalCalderon
