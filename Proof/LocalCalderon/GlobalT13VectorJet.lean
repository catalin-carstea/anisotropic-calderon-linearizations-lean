module

public import Proof.LocalCalderon.GlobalT13MetricChart
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! # T13: differentiating the vector-field transformation weakly -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
local notation "En" => LocalCalderon.E n

/-- A linear map with the given axis derivatives as columns. -/
def vectorJet (D : Fin n → Fin n → ℝ) : En →L[ℝ] En :=
  ∑ i, (EuclideanSpace.proj i : En →L[ℝ] ℝ).smulRight (WithLp.toLp 2 (D i))

omit [NeZero n] in
theorem vectorJet_apply (D : Fin n → Fin n → ℝ) (v : En) (a : Fin n) :
    vectorJet D v a = ∑ i, v i * D i a := by
  change (EuclideanSpace.proj a : En →L[ℝ] ℝ) (vectorJet D v) = _
  rw [vectorJet, _root_.sum_apply, map_sum]
  rfl

omit [NeZero n] in
@[simp] theorem vectorJet_axis (D : Fin n → Fin n → ℝ) (i a : Fin n) :
    vectorJet D (axis i) a = D i a := by
  classical
  simp [vectorJet_apply, axis]

omit [NeZero n] in
private theorem fderiv_jacobian_entry {F : En → En} (hF : ContDiff ℝ ∞ F)
    (y : En) (i a b : Fin n) :
    fderiv ℝ (fun z => fderiv ℝ F z (axis b) a) y (axis i) =
      fderiv ℝ (fderiv ℝ F) y (axis i) (axis b) a := by
  have hA := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have hd := ((EuclideanSpace.proj a : En →L[ℝ] ℝ).hasFDerivAt.comp y
    (hA.hasFDerivAt.clm_apply (hasFDerivAt_const (axis b) y))).fderiv
  exact congrArg (fun L : En →L[ℝ] ℝ => L (axis i)) hd |>.trans (by simp)


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1000 in
/-- The composed vector's weak derivative has both the Jacobian derivative and the derivative
of the original field. Equate this product rule with the weak chain rule in the other chart. -/
theorem vectorJet_cap_ae {U V : Opens En} {F : En → En} (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ y ∈ (U : Set En), (fderiv ℝ F y).det ≠ 0) (hmap : MapsTo F U V)
    {X X' : Fin n → En → ℝ} {D D' : Fin n → Fin n → En → ℝ}
    (hD : ∀ i a, TauCeti.HasWeakLineDerivOn volume U (X a) (D i a) (axis i))
    (hD' : ∀ i a, TauCeti.HasWeakLineDerivOn volume V (X' a) (D' i a) (axis i))
    (hX : ∀ y ∈ (U : Set En),
      fderiv ℝ F y (WithLp.toLp 2 (fun a => X a y)) = WithLp.toLp 2 (fun a => X' a (F y)))
    (i : Fin n) :
    (∀ᵐ y ∂(volume.restrict (U : Set En)),
      vectorJet (fun j a => D' j a (F y)) (fderiv ℝ F y (axis i)) =
        fderiv ℝ F y (vectorJet (fun j a => D j a y) (axis i)) +
          fderiv ℝ (fderiv ℝ F) y (axis i) (WithLp.toLp 2 (fun a => X a y))) := by
  let A := fderiv ℝ F
  let C := fun a b y => A y (axis b) a
  have hchain (a : Fin n) := hasWeakLineDerivOn_comp_axes_real (U := U) (fun j => hD' j a)
    hF hdet hmap i
  have hcoef (a b : Fin n) : ContDiff ℝ ∞ (C a b) :=
    (EuclideanSpace.proj a : En →L[ℝ] ℝ).contDiff.comp
      ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  have hprod (a : Fin n) : TauCeti.HasWeakLineDerivOn volume U
      (fun y => ∑ b, C a b y * X b y)
      (fun y => ∑ b, (C a b y * D i b y + fderiv ℝ (C a b) y (axis i) * X b y))
      (axis i) := by
    exact TauCeti.HasWeakLineDerivOn.sum Finset.univ fun b _ => (hD i b).contDiff_smul (hcoef a b)
  have hvalue (a : Fin n) :
      (fun y => ∑ b, C a b y * X b y) =ᵐ[volume.restrict (U : Set En)] fun y => X' a (F y) := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with y hy
    have h := clm_exp ((EuclideanSpace.proj a : En →L[ℝ] ℝ).comp (A y))
      (WithLp.toLp 2 (fun b => X b y))
    change A y (WithLp.toLp 2 (fun b => X b y)) a = ∑ b, X b y * C a b y at h
    rw [hX y hy] at h
    simpa only [mul_comm] using h.symm
  have huniq (a : Fin n) : ∀ᵐ y ∂volume.restrict (U : Set En),
      (∑ j, (A y (axis i) j) * D' j a (F y)) =
        ∑ b, (C a b y * D i b y + fderiv ℝ (C a b) y (axis i) * X b y) :=
    (hchain a).ae_eq ((hprod a).congr_ae (hvalue a))
  filter_upwards [ae_all_iff.mpr huniq] with y hy
  apply WithLp.ofLp_injective
  funext a
  change vectorJet (fun j a => D' j a (F y)) (A y (axis i)) a =
    A y (vectorJet (fun j a => D j a y) (axis i)) a +
      fderiv ℝ A y (axis i) (WithLp.toLp 2 (fun a => X a y)) a
  rw [vectorJet_apply, hy a]
  have h1 := clm_exp ((EuclideanSpace.proj a : En →L[ℝ] ℝ).comp (A y))
    (vectorJet (fun j a => D j a y) (axis i))
  have h2 := clm_exp ((EuclideanSpace.proj a : En →L[ℝ] ℝ).comp (fderiv ℝ A y (axis i)))
    (WithLp.toLp 2 (fun a => X a y))
  change A y (vectorJet (fun j a => D j a y) (axis i)) a =
    ∑ b, vectorJet (fun j a => D j a y) (axis i) b * C a b y at h1
  change fderiv ℝ A y (axis i) (WithLp.toLp 2 (fun a => X a y)) a =
    ∑ b, X b y * fderiv ℝ A y (axis i) (axis b) a at h2
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [vectorJet_axis, fderiv_jacobian_entry hF]
  ring

#print axioms vectorJet_cap_ae
end LocalCalderon.Global.Cap
