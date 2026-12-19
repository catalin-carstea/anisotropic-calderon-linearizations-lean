module

public import Proof.LocalCalderon.Thm21Defs
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- Positive affine dilation of a Euclidean coordinate patch. -/
def affine (x : E n) (r : ℝ) (z : E n) : E n := r • z + x

theorem affine_measurableEmbedding (x : E n) {r : ℝ} (hr : r ≠ 0) :
    MeasurableEmbedding (affine x r) :=
  ((Homeomorph.smul (isUnit_iff_ne_zero.mpr hr).unit).trans
    (Homeomorph.addRight x)).measurableEmbedding

theorem affine_contDiff (x : E n) (r : ℝ) : ContDiff ℝ ∞ (affine x r) :=
  (contDiff_id.const_smul r).add contDiff_const

theorem map_volume_affine (x : E n) {r : ℝ} (hr : 0 < r) :
    Measure.map (affine x r) volume = ENNReal.ofReal ((r ^ n)⁻¹) • volume := by
  rw [show affine x r = (fun z : E n => z + x) ∘ (fun z : E n => r • z) from rfl,
    ← Measure.map_map (show Measurable (fun z : E n => z + x) from measurable_id.add measurable_const) (measurable_const_smul _),
    Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)), Measure.map_smul,
    (measurePreserving_add_right (volume : Measure (E n)) x).map_eq]
  exact (measurable_id.add measurable_const).aemeasurable

theorem map_restrict_affine (x : E n) {r : ℝ} (hr : 0 < r) (S : Set (E n)) :
    Measure.map (affine x r) (volume.restrict ((affine x r) ⁻¹' S)) =
      ENNReal.ofReal ((r ^ n)⁻¹) • volume.restrict S := by
  rw [← (affine_measurableEmbedding x hr.ne').restrict_map, map_volume_affine x hr,
    Measure.restrict_smul]

theorem affine_memLp_pullback {F : Type*} [NormedAddCommGroup F] {x : E n} {r : ℝ} (hr : 0 < r)
    {p : ℝ≥0∞} {S : Set (E n)} {f : E n → F} (hf : MemLp f p (volume.restrict S)) :
    MemLp (f ∘ affine x r) p (volume.restrict ((affine x r) ⁻¹' S)) := by
  apply MemLp.comp_of_map _ (affine_measurableEmbedding x hr.ne').measurable.aemeasurable
  rw [map_restrict_affine x hr]
  exact hf.smul_measure (by simp)

theorem affine_ae_pullback {x : E n} {r : ℝ} (hr : 0 < r)
    {S : Set (E n)} {P : E n → Prop} (h : ∀ᵐ y ∂volume.restrict S, P y) :
    ∀ᵐ z ∂volume.restrict ((affine x r) ⁻¹' S), P (affine x r z) := by
  apply ((affine_measurableEmbedding x hr.ne').ae_map_iff).mp
  rw [map_restrict_affine x hr]
  exact Measure.smul_absolutelyContinuous.ae_le h

theorem affine_preimage_ball (x : E n) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    affine x r ⁻¹' ball x (r * t) = ball 0 t := by
  ext z
  simp [affine, Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_mul_iff_right₀ hr

theorem affine_preimage_closedBall (x : E n) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    affine x r ⁻¹' closedBall x (r * t) = closedBall 0 t := by
  ext z
  simp [affine, Metric.mem_closedBall, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_iff_right₀ hr

/-- Weak derivatives under a positive affine change of coordinates. -/
theorem affine_weak_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E n} {r : ℝ} (hr : 0 < r) {U V : Opens (E n)}
    (hUV : MapsTo (affine x r) U V) {f : E n → F} {df : E n → E n →L[ℝ] F}
    (hf : HasWeakFDerivOn volume V f df) :
    HasWeakFDerivOn volume U (fun z => f (affine x r z)) (fun z => r • df (affine x r z)) := by
  let T : E n ≃L[ℝ] E n :=
    (LinearEquiv.smulOfNeZero ℝ (E n) r hr.ne' : E n ≃ₗ[ℝ] E n).toContinuousLinearEquiv
  have hT : ∀ z : E n, T z = r • z := fun _ => rfl
  have hh := hf.comp_continuousLinearEquiv_add T x (U := U)
    (by intro z hz; change T z + x ∈ V; rw [hT]; exact hUV hz)
  convert hh using 1
  · funext z
    rfl
  · funext z
    ext v
    simp [hT, affine]

/-- Local Sobolev membership is preserved by an affine dilation, with the
first and second weak derivatives multiplied by (r) and (r^2). -/
theorem affine_h2 {x : E n} {r : ℝ} (hr : 0 < r) {U V : Opens (E n)}
    (hUV : MapsTo (affine x r) U V) {u : E n → ℂ} {du : E n → E n →L[ℝ] ℂ}
    {ddu : E n → E n →L[ℝ] E n →L[ℝ] ℂ} (h : H2Loc V u du ddu) :
    H2Loc U (fun z => u (affine x r z)) (fun z => r • du (affine x r z))
      (fun z => r ^ 2 • ddu (affine x r z)) := by
  have hL {F : Type} [NormedAddCommGroup F] {f : E n → F} (hf : L2Loc V f) :
      L2Loc U (f ∘ affine x r) := by
    intro K hKU hK
    have hs : affine x r '' K ⊆ (V : Set (E n)) := (hUV.mono_left hKU).image_subset
    have hm := affine_memLp_pullback (x := x) hr (hf _ hs (hK.image (affine_contDiff x r).continuous))
    exact hm.mono_measure (Measure.restrict_mono (subset_preimage_image _ _) le_rfl)
  refine ⟨⟨hL h.1.1, ?_, affine_weak_deriv hr hUV h.1.2.2⟩, ?_, ?_⟩
  · intro K hKU hK
    exact (hL h.1.2.1 K hKU hK).const_smul r
  · intro K hKU hK
    have hmem := hL h.2.1 K hKU hK
    exact hmem.of_le_mul (c := ‖r ^ 2‖)
      ((show Continuous (fun D : E n →L[ℝ] E n →L[ℝ] ℂ => r ^ 2 • D) from
        continuous_const_smul (r ^ 2)).comp_aestronglyMeasurable hmem.aestronglyMeasurable)
      (.of_forall fun z => by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        change ‖r ^ 2 • ddu (affine x r z) v‖ ≤ ‖r ^ 2‖ * ‖ddu (affine x r z)‖ * ‖v‖
        rw [norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((ddu (affine x r z)).le_opNorm v) (norm_nonneg _))
  · have hw := (affine_weak_deriv hr hUV h.2.2).const_smul r
    convert hw using 1
    funext z
    rw [Pi.smul_apply, pow_two, mul_smul]

end LocalCalderon.Thm21.GB
