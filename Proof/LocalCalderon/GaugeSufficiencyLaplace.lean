module

public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.Divergence
public import Proof.LocalCalderon.WeakGreen
import Mathlib

/-! # The chart Laplacian `laplace` is the divergence of the gradient -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

section Laplace

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

theorem coeff_symm (g : Metric (m + 1) M) (p : M) (z : E (m + 1)) (i j : Fin (m + 1)) :
    coeff g p z i j = coeff g p z j i := g.symm _ _ _

/-- The chart-frame coordinates of a vector field `Y`: `Y = ∑ fₖ ∂ₖ`. -/
theorem eq_sum_frameCoeff (p : M) (Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x)
    {z : E (m + 1)} (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target) :
    Y ((extChartAt (𝓡∂ (m + 1)) p).symm z) =
      ∑ k, frameCoeff p Y k ((extChartAt (𝓡∂ (m + 1)) p).symm z) • frame p z k := by
  have hy' : (extChartAt (𝓡∂ (m + 1)) p).symm z ∈
      (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡∂ (m + 1)) p]
    exact (extChartAt (𝓡∂ (m + 1)) p).map_target hz
  have hsum := (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).eq_sum_localFrameCoeff_smul
    (I := 𝓡∂ (m + 1)) (b := stdB m) (s := Y) hy'
  conv_lhs => rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [localFrame_stdB p hz k]
  rfl

theorem frameCoeff_grad (g : Metric (m + 1) M) (c : M → ℝ) (p : M) {z : E (m + 1)}
    (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target) (i : Fin (m + 1)) :
    frameCoeff p (grad g c) i ((extChartAt (𝓡∂ (m + 1)) p).symm z) =
      ∑ j, (coeff g p z)⁻¹ i j *
        (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c ((extChartAt (𝓡∂ (m + 1)) p).symm z)
          (frame p z j)) := by
  set x := (extChartAt (𝓡∂ (m + 1)) p).symm z with hx
  set f : Fin (m + 1) → ℝ := fun k => frameCoeff p (grad g c) k x with hf
  set C := coeff g p z with hC
  have hU : IsUnit C.det := isUnit_iff_ne_zero.mpr (coeff_det_pos g p hz).ne'
  have hY := eq_sum_frameCoeff p (grad g c) hz
  have key : ∀ j, ∑ k, f k * C k j =
      (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x (frame p z j)) := by
    intro j
    rw [← inner_grad_left g c x (frame p z j), hY]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    rfl
  have hsym : ∀ k j, C k j = C j k := fun k j => coeff_symm g p z k j
  have hCC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul _ hU
  have key' : ∀ j, (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x (frame p z j)) =
      (Matrix.mulVec C f) j := by
    intro j
    rw [← key j]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [hsym k j]; ring
  have h2 : Matrix.mulVec C⁻¹ (Matrix.mulVec C f) = f := by
    rw [Matrix.mulVec_mulVec, hCC, Matrix.one_mulVec]
  have h3 := congrFun h2 i
  simp only [Matrix.mulVec, dotProduct] at h3
  simp only [key']
  exact h3.symm

theorem laplace_eq_divergence (g : Metric (m + 1) M) {c : M → ℝ}
    (hc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ c) (p : M) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    laplace g c p = TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => grad g c x) p := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  haveI hinfty := g.isContMDiffRiemannianBundle
  set e := extChartAt (𝓡∂ (m + 1)) p with he
  set y := e p with hy
  have hyT : y ∈ e.target := mem_extChartAt_target p
  have hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% (fun x => grad g c x)) := by
    have := TauCeti.Manifold.contMDiff_mgradient_infty (I := 𝓡∂ (m + 1)) hc
    simpa only [grad_eq_mgradient] using this
  have hsum := sum_fderivWithin_metricFlux g p hY hyT
  have hcong : ∀ i, fderivWithin ℝ (flux g c p i) (range (𝓡∂ (m + 1))) y (axis i) =
      fderivWithin ℝ (metricFlux g p (fun x => grad g c x) i) (range (𝓡∂ (m + 1))) y (axis i) := by
    intro i
    have hpt : ∀ z ∈ e.target, flux g c p i z = metricFlux g p (fun x => grad g c x) i z := by
      intro z hz
      unfold metricFlux flux
      rw [Module.Basis.chartFlux_apply_of_mem _ _ _ hz, stdDensity_eq_sqrt_det_coeff g p hz]
      have := frameCoeff_grad g c p hz i
      simp only [frameCoeff] at this
      rw [this]
    have hev : flux g c p i =ᶠ[𝓝[range (𝓡∂ (m + 1))] y]
        metricFlux g p (fun x => grad g c x) i :=
      Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hyT) hpt
    rw [hev.fderivWithin_eq (hpt y hyT)]
  have hpos : 0 < Real.sqrt (coeff g p y).det := Real.sqrt_pos.mpr (coeff_det_pos g p hyT)
  have hl : laplace g c p = (∑ i, fderivWithin ℝ (flux g c p i) (range (𝓡∂ (m + 1))) y (axis i)) /
      Real.sqrt (coeff g p y).det := rfl
  rw [hl]
  simp only [hcong]
  rw [hsum, mul_div_cancel_left₀ _ hpos.ne']
  rw [hy, he, extChartAt_to_inv]

end Laplace
end LocalCalderon
