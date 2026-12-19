module

public import Proof.LocalCalderon.Geometry
import Mathlib
import TauCeti.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

/-- Multiply the normal coordinate by `s`. -/
def nrm (s : ℝ) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ (E n) +
    (s - 1) • (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).smulRight (axis (0 : Fin n))

theorem nrm_apply (s : ℝ) (x : E n) :
    nrm s x = x + ((s - 1) * x 0) • axis (0 : Fin n) := by
  simp [nrm, smul_smul]

theorem nrm_apply_zero (s : ℝ) (x : E n) : (nrm s x) 0 = s * x 0 := by
  simp [nrm_apply, axis]; ring

theorem nrm_apply_ne (s : ℝ) (x : E n) {i : Fin n} (hi : i ≠ 0) : (nrm s x) i = x i := by
  simp [nrm_apply, axis, hi]

theorem nrm_one : nrm (n := n) 1 = ContinuousLinearMap.id ℝ (E n) := by
  ext x; simp [nrm_apply]

theorem nrm_nrm (s t : ℝ) (x : E n) : nrm s (nrm t x) = nrm (s * t) x := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [nrm_apply_zero, mul_assoc]
  · simp [nrm_apply_ne _ _ hi]

theorem nrm_axis_zero (s : ℝ) : nrm s (axis (0 : Fin n)) = s • axis 0 := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [nrm_apply_zero, axis]
  · simp [nrm_apply_ne _ _ hi, axis, hi]

theorem nrm_axis_ne (s : ℝ) {i : Fin n} (hi : i ≠ 0) : nrm s (axis i) = axis i := by
  ext k
  by_cases hk : k = 0
  · subst hk; simp [nrm_apply_zero, axis, hi.symm]
  · simp [nrm_apply_ne _ _ hk]

theorem det_nrm (s : ℝ) : LinearMap.det (nrm s : E n →L[ℝ] E n).toLinearMap = s := by
  classical
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix b b (nrm s : E n →L[ℝ] E n).toLinearMap =
      Matrix.diagonal (fun i : Fin n => if i = 0 then s else 1) := by
    ext i j
    simp [LinearMap.toMatrix_apply, b, Matrix.diagonal_apply]
    by_cases hi : i = 0
    · subst hi
      rw [nrm_apply_zero]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · rw [nrm_apply_ne _ _ hi]
      simp [hi, Ne.symm hi]
  rw [this, Matrix.det_diagonal]
  simp [Finset.prod_ite_eq']


/-- The normal dilation as a continuous linear equivalence. -/
def nrmE (s : ℝ) (hs : s ≠ 0) : E n ≃L[ℝ] E n :=
  ContinuousLinearEquiv.equivOfInverse (nrm s) (nrm s⁻¹)
    (fun x => by rw [nrm_nrm, inv_mul_cancel₀ hs, nrm_one]; rfl)
    (fun x => by rw [nrm_nrm, mul_inv_cancel₀ hs, nrm_one]; rfl)

@[simp] theorem nrmE_apply (s : ℝ) (hs : s ≠ 0) (x : E n) : nrmE s hs x = nrm s x := rfl

theorem map_nrm (s : ℝ) (hs : s ≠ 0) :
    Measure.map (nrm s) (volume : Measure (E n)) = ENNReal.ofReal |s⁻¹| • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E n))
    (f := (nrm s : E n →L[ℝ] E n).toLinearMap) (by rw [det_nrm]; exact hs)
  rw [det_nrm] at h
  exact h

theorem measurableEmbedding_nrm (s : ℝ) (hs : s ≠ 0) : MeasurableEmbedding (nrm s : E n → E n) :=
  (nrmE s hs).toHomeomorph.measurableEmbedding

theorem integral_comp_nrm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {s : ℝ}
    (hs : s ≠ 0) (h : E n → G) : ∫ x, h (nrm s x) = |s|⁻¹ • ∫ x, h x := by
  rw [← (measurableEmbedding_nrm (n := n) s hs).integral_map, map_nrm s hs, integral_smul_measure]
  simp [abs_inv]

theorem memLp_smul_measure_iff' {α G : Type*} [MeasurableSpace α] [NormedAddCommGroup G] {μ : Measure α} {f : α → G} {p : ENNReal} {c : ENNReal}
    (h0 : c ≠ 0) (htop : c ≠ ⊤) : MemLp f p (c • μ) ↔ MemLp f p μ := by
  refine ⟨fun h => ?_, fun h => h.smul_measure htop⟩
  have := h.smul_measure (c := c⁻¹) (ENNReal.inv_ne_top.2 h0)
  rwa [smul_smul, ENNReal.inv_mul_cancel h0 htop, one_smul] at this

theorem integrable_comp_nrm {G : Type*} [NormedAddCommGroup G] {s : ℝ}
    (hs : s ≠ 0) {h : E n → G} : Integrable (fun x => h (nrm s x)) ↔ Integrable h := by
  have := (measurableEmbedding_nrm (n := n) s hs).integrable_map_iff (g := h) (μ := volume)
  rw [map_nrm s hs] at this
  have h2 : Integrable h (ENNReal.ofReal |s⁻¹| • (volume : Measure (E n))) ↔ Integrable h :=
    integrable_smul_measure (by simp [hs]) ENNReal.ofReal_ne_top
  exact this.symm.trans h2

theorem memLp_comp_nrm {G : Type*} [NormedAddCommGroup G] {s : ℝ} (hs : s ≠ 0)
    {h : E n → G} {p : ENNReal} : MemLp (fun x => h (nrm s x)) p ↔ MemLp h p := by
  have := (measurableEmbedding_nrm (n := n) s hs).memLp_map_measure_iff (g := h) (μ := volume) (p := p)
  rw [map_nrm s hs] at this
  have h2 := memLp_smul_measure_iff' (μ := (volume : Measure (E n))) (f := h) (p := p) (c := ENNReal.ofReal |s⁻¹|) (by simp [hs]) ENNReal.ofReal_ne_top
  exact this.symm.trans h2

theorem locallyIntegrable_comp_nrm {G : Type*} [NormedAddCommGroup G] {s : ℝ} (hs : s ≠ 0)
    {h : E n → G} (hh : LocallyIntegrable h volume) :
    LocallyIntegrable (fun x => h (nrm s x)) volume := by
  rw [← locallyIntegrableOn_univ] at hh ⊢
  exact hh.comp_continuousLinearEquiv_of_mapsTo (nrmE s hs) (mapsTo_univ _ _)

end LocalCalderon.G9
