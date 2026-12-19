module

public import Proof.LocalCalderon.ENodeSetupIIIChart
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Set TopologicalSpace MeasureTheory Filter
open scoped ENNReal
variable {n : ℕ}

/-- Positive Jacobian of a constant real linear change of chart. -/
def chartJacobian {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] V) : ℝ :=
  |LinearMap.det e.toLinearEquiv.toLinearMap|

theorem chartJacobian_eq (e : E n ≃L[ℝ] E n) : chartJacobian e = |(chartMatrix e).det| := by
  unfold chartJacobian chartMatrix
  rw [LinearMap.det_toMatrix]

section Haar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (e : V ≃L[ℝ] V)

omit [MeasurableSpace V] [BorelSpace V] in
theorem chartJacobian_pos : 0 < chartJacobian e := by
  classical
  let b := Module.finBasis ℝ V
  unfold chartJacobian
  rw [← LinearMap.det_toMatrix b]
  exact abs_pos.mpr (isUnit_iff_ne_zero.mp (e.toLinearEquiv.isUnit_det b b))

theorem chart_map_restrict (μ : Measure V) [μ.IsAddHaarMeasure] (Q : Set V) :
    Measure.map e (μ.restrict (e ⁻¹' Q)) =
      ENNReal.ofReal (chartJacobian e)⁻¹ • μ.restrict Q := by
  have he : LinearMap.det e.toLinearEquiv.toLinearMap ≠ 0 := by
    simpa [chartJacobian] using chartJacobian_pos e
  change Measure.map e.toHomeomorph (μ.restrict (e.toHomeomorph ⁻¹' Q)) = _
  rw [← e.toHomeomorph.measurableEmbedding.restrict_map]
  change ((Measure.map e.toLinearEquiv.toLinearMap μ).restrict Q) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ he, Measure.restrict_smul, abs_inv]
  rfl

theorem chart_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure V) [μ.IsAddHaarMeasure] (Q : Set V) (u : V → F) :
    (∫ x in e ⁻¹' Q, u (e x) ∂μ) = (chartJacobian e)⁻¹ • ∫ x in Q, u x ∂μ := by
  change (∫ x in e.toHomeomorph ⁻¹' Q, u (e.toHomeomorph x) ∂μ) = _
  rw [← e.toHomeomorph.measurableEmbedding.integral_map]
  change (∫ x, u x ∂Measure.map e (μ.restrict (e ⁻¹' Q))) = _
  rw [chart_map_restrict,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (chartJacobian_pos e).le)]

theorem chart_memLp {F : Type*} [NormedAddCommGroup F] {μ : Measure V} [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} {Q : Set V} {u : V → F} (hu : MemLp u p (μ.restrict Q)) :
    MemLp (u ∘ e) p (μ.restrict (e ⁻¹' Q)) := by
  apply MemLp.comp_of_map _ e.continuous.measurable.aemeasurable
  rw [chart_map_restrict]
  exact hu.smul_measure ENNReal.ofReal_ne_top

theorem chart_ae {μ : Measure V} [μ.IsAddHaarMeasure] {Q : Set V} {P : V → Prop}
    (h : ∀ᵐ x ∂μ.restrict Q, P x) : ∀ᵐ x ∂μ.restrict (e ⁻¹' Q), P (e x) := by
  apply e.toHomeomorph.measurableEmbedding.ae_map_iff.mp
  change ∀ᵐ x ∂Measure.map e (μ.restrict (e ⁻¹' Q)), P x
  rw [chart_map_restrict]
  exact Measure.smul_absolutelyContinuous.ae_le h

theorem chart_l2 {F : Type*} [NormedAddCommGroup F] {μ : Measure V} [μ.IsAddHaarMeasure]
    {U : Set V} {u : V → F} {p : ℝ≥0∞}
    (hu : ∀ K ⊆ U, IsCompact K → MemLp u p (μ.restrict K)) :
    ∀ K ⊆ e ⁻¹' U, IsCompact K → MemLp (u ∘ e) p (μ.restrict K) := by
  intro K hK hKc
  have h := chart_memLp e (hu (e '' K) (image_subset_iff.mpr hK) (hKc.image e.continuous))
  rwa [e.injective.preimage_image] at h

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem chart_tsupport {F : Type*} [Zero F] (u : V → F) :
    tsupport (u ∘ e) = e ⁻¹' tsupport u := by
  change closure (e.toHomeomorph ⁻¹' Function.support u) =
    e.toHomeomorph ⁻¹' closure (Function.support u)
  exact (e.toHomeomorph.preimage_closure _).symm

end Haar

/-- Precomposition of a first derivative by the derivative of a linear chart change. -/
def chartDerivative (e : E n ≃L[ℝ] E n) :
    (E n →L[ℝ] ℂ) →L[ℝ] (E n →L[ℝ] ℂ) :=
  e.toContinuousLinearMap.precomp ℂ

theorem chartDerivative_apply (e : E n ≃L[ℝ] E n) (D : E n →L[ℝ] ℂ) (v : E n) :
    chartDerivative e D v = D (e v) := rfl

set_option maxHeartbeats 600000 in
theorem chart_h2 (e : E n ≃L[ℝ] E n) {U : Opens (E n)} {u : E n → ℂ}
    {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (h : H2Loc U u Du D2u) :
    H2Loc ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩
      (u ∘ e) (fun x => chartDerivative e (Du (e x)))
      (fun x => (chartDerivative e).comp ((D2u (e x)).comp e.toContinuousLinearMap)) := by
  let V : Opens (E n) := ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩
  have hv : MapsTo (fun x => e x + 0) V U := by
    intro x hx
    change e x ∈ U at hx
    simpa using hx
  refine ⟨⟨chart_l2 e h.1.1, ?_, ?_⟩, ?_, ?_⟩
  · intro K hKV hK
    have hm : MemLp (Du ∘ e) 2 (volume.restrict K) :=
      chart_l2 e (μ := volume) h.1.2.1 K hKV hK
    exact (chartDerivative e).comp_memLp' hm
  · simpa only [add_zero, Function.comp_def, chartDerivative, ContinuousLinearMap.precomp_apply] using h.1.2.2.comp_continuousLinearEquiv_add e 0 hv
  · intro K hKV hK
    let pre : (E n →L[ℝ] E n →L[ℝ] ℂ) →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℂ) := e.toContinuousLinearMap.precomp (E n →L[ℝ] ℂ)
    let post : (E n →L[ℝ] E n →L[ℝ] ℂ) →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℂ) := ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] ℂ) (E n →L[ℝ] ℂ)
      (chartDerivative e)
    have hm : MemLp (D2u ∘ e) 2 (volume.restrict K) :=
      chart_l2 e (μ := volume) h.2.1 K hKV hK
    exact ContinuousLinearMap.comp_memLp' (E := E n →L[ℝ] E n →L[ℝ] ℂ)
      (F := E n →L[ℝ] E n →L[ℝ] ℂ) (𝕜 := ℝ) (𝕜' := ℝ)
      (σ := RingHom.id ℝ) (post.comp pre) hm
  · simpa only [add_zero, Function.comp_def] using
      (h.2.2.comp_continuousLinearEquiv_add e 0 hv).clm_comp (chartDerivative e)

end LocalCalderon.Thm21.Geom
