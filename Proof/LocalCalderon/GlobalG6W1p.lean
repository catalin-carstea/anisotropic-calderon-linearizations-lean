module

public import Proof.LocalCalderon.Geometry
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib

/-! Assembling a `W^{1,2}` element from a function and its weak coordinate partials. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G6
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal

variable {n : ℕ} [NeZero n]

theorem toDual_symm_apply_coord (f : E n →L[ℝ] ℝ) (i : Fin n) :
    ((InnerProductSpace.toDual ℝ (E n)).symm f) i = f (axis i) := by
  rw [← InnerProductSpace.toDual_symm_apply, real_inner_comm, axis,
    EuclideanSpace.inner_single_left]
  simp

theorem toDual_vec_apply_axis (g : E n) (i : Fin n) :
    InnerProductSpace.toDual ℝ (E n) g (axis i) = g i := by
  rw [InnerProductSpace.toDual_apply_apply, axis, EuclideanSpace.inner_single_right]
  simp

/-- The vector with coordinates `d i x`. -/
def vecOf (d : Fin n → E n → ℝ) (x : E n) : E n := ∑ j, d j x • axis j

theorem vecOf_apply (d : Fin n → E n → ℝ) (x : E n) (i : Fin n) : vecOf d x i = d i x := by
  classical
  simp [vecOf, axis, Pi.single_apply]

theorem memLp_vecOf {μ : Measure (E n)} {d : Fin n → E n → ℝ} (hd : ∀ i, MemLp (d i) 2 μ) :
    MemLp (vecOf d) 2 μ := by
  have : vecOf d = fun x => ∑ j, d j x • axis j := rfl
  rw [this]
  refine memLp_finsetSum _ fun j _ => ?_
  have := (ContinuousLinearMap.toSpanSingleton ℝ (axis j)).comp_memLp' (hd j)
  simpa [Function.comp_def] using this

open TauCeti in
/-- **A `W^{1,2}` element from weak coordinate partials.** -/
theorem exists_w1p_of_partials {Ω : Opens (E n)} {u : E n → ℝ} {d : Fin n → E n → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hd : ∀ i, MemLp (d i) 2 (volume.restrict Ω))
    (hw : ∀ i, HasWeakLineDerivOn volume Ω u (d i) (axis i)) :
    ∃ v : W1p volume Ω 2, W1p.value v =ᵐ[volume.restrict Ω] u ∧
      ∀ i, (fun x => W1p.gradient v x i) =ᵐ[volume.restrict Ω] d i := by
  set D : E n → E n →L[ℝ] ℝ := fun x => InnerProductSpace.toDual ℝ (E n) (vecOf d x) with hD
  have hDm : MemLp D 2 (volume.restrict Ω) :=
    (InnerProductSpace.toDual ℝ (E n)).toLinearIsometry.toContinuousLinearMap.comp_memLp'
      (memLp_vecOf hd)
  have hDax : ∀ i x, D x (axis i) = d i x := fun i x => by
    rw [hD, toDual_vec_apply_axis, vecOf_apply]
  have hF : HasWeakFDerivOn volume Ω u D := by
    refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.hasWeakFDerivOn_of_forall
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (hu.locallyIntegrable (by norm_num))) fun i => ?_
    have hb : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i = axis i := by
      simp [axis]
    rw [hb]
    simpa only [hDax] using hw i
  obtain ⟨v, hv1, hv2⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hDm hF
  refine ⟨v, hv1, fun i => ?_⟩
  filter_upwards [hv2] with x hx
  rw [hx, toDual_symm_apply_coord, hDax]

end LocalCalderon.G6
