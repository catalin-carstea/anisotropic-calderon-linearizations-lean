module

-- Adapted from writers/global-g8-2/Proof/LocalCalderon/GlobalG8Pack.lean (anisotropic-calderon-linearizations)

public import Proof.LocalCalderon.GlobalG8Interior
public import Proof.LocalCalderon.GlobalG6W1p
import Mathlib

/-! **G8, packaging.** A real function on an open set of `E n` with weak first and second
coordinate partials in `L²` is the value of an element of `W^{2,2}`, whose gradient and Hessian
are the given partials. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G8
open TauCeti MeasureTheory Set TopologicalSpace Filter Module LocalCalderon.G6
open scoped ENNReal NNReal InnerProductSpace ContDiff

variable {n : ℕ} [NeZero n]

/-- The endomorphism field `x ↦ (v ↦ ∑ᵢ ∑ⱼ wᵢⱼ(x) vⱼ eᵢ)`. -/
def hessOf (w : Fin n → Fin n → E n → ℝ) (x : E n) : E n →L[ℝ] E n :=
  ∑ i, ∑ j, w i j x • (EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight (axis i : E n)

theorem hessOf_apply_axis (w : Fin n → Fin n → E n → ℝ) (x : E n) (k : Fin n) :
    hessOf w x (axis k) = vecOf (fun i => w i k) x := by
  classical
  ext i
  simp [hessOf, vecOf, axis]

theorem hessOf_apply_axis_coord (w : Fin n → Fin n → E n → ℝ) (x : E n) (k i : Fin n) :
    hessOf w x (axis k) i = w i k x := by
  rw [hessOf_apply_axis, vecOf_apply]

theorem memLp_hessOf {μ : Measure (E n)} {w : Fin n → Fin n → E n → ℝ}
    (hw : ∀ i j, MemLp (w i j) 2 μ) : MemLp (hessOf w) 2 μ := by
  have h : ∀ i j, MemLp (fun x => w i j x • (EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight
      (axis i : E n)) 2 μ := fun i j =>
    (ContinuousLinearMap.toSpanSingleton ℝ
      ((EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight (axis i : E n))).comp_memLp' (hw i j)
  have h2 : ∀ i, MemLp (fun x => ∑ j, w i j x • (EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight
      (axis i : E n)) 2 μ := fun i =>
    memLp_finsetSum (f := fun j x => w i j x • (EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight
      (axis i : E n)) Finset.univ fun j _ => h i j
  exact memLp_finsetSum (f := fun i x => ∑ j, w i j x •
    (EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight (axis i : E n)) Finset.univ fun i _ => h2 i

theorem vecOf_ae_eq_of_coord {Ω : Set (E n)} {G : E n → E n} {d : Fin n → E n → ℝ}
    (h : ∀ i, (fun x => G x i) =ᵐ[volume.restrict Ω] d i) :
    G =ᵐ[volume.restrict Ω] vecOf d := by
  filter_upwards [ae_all_iff.2 h] with x hx
  ext i
  rw [vecOf_apply, hx i]

theorem hasWeakLineDerivOn_vecOf {Ω : Opens (E n)} {d : Fin n → E n → ℝ}
    {w : Fin n → E n → ℝ} {v : E n}
    (h : ∀ i, HasWeakLineDerivOn volume Ω (d i) (w i) v) :
    HasWeakLineDerivOn volume Ω (vecOf d) (vecOf w) v := by
  have e1 : vecOf d = fun x => ∑ i ∈ Finset.univ,
      (ContinuousLinearMap.toSpanSingleton ℝ (axis i : E n)) (d i x) := by
    funext x; simp [vecOf]
  have e2 : vecOf w = fun x => ∑ i ∈ Finset.univ,
      (ContinuousLinearMap.toSpanSingleton ℝ (axis i : E n)) (w i x) := by
    funext x; simp [vecOf]
  rw [e1, e2]
  exact HasWeakLineDerivOn.sum _ fun i _ => (h i).clm_comp _

/-- **A `W^{2,2}` element from weak first and second partials.** -/
theorem exists_wkp_two {Ω : Opens (E n)} {u : E n → ℝ} {d : Fin n → E n → ℝ}
    {w : Fin n → Fin n → E n → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hd : ∀ i, MemLp (d i) 2 (volume.restrict Ω))
    (hw : ∀ i j, MemLp (w i j) 2 (volume.restrict Ω))
    (hud : ∀ i, HasWeakLineDerivOn volume Ω u (d i) (axis i))
    (hdw : ∀ i j, HasWeakLineDerivOn volume Ω (d i) (w i j) (axis j)) :
    ∃ v : Wkp (volume : Measure (E n)) Ω 2 2,
      (Wkp.value 2 v : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] u ∧
      (grad v : E n → E n) =ᵐ[volume.restrict (Ω : Set (E n))] vecOf d ∧
      (fun x => (Wkp.iteratedGradient 1 v x : E n →L[ℝ] E n))
        =ᵐ[volume.restrict (Ω : Set (E n))] hessOf w := by
  obtain ⟨v1, hv1, hv1g⟩ := exists_w1p_of_partials hu hd hud
  have hG : (W1p.gradient v1 : E n → E n) =ᵐ[volume.restrict (Ω : Set (E n))] vecOf d :=
    vecOf_ae_eq_of_coord hv1g
  have hb : ∀ k, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis k = axis k := by
    intro k; simp [axis]
  have hloc : LocallyIntegrableOn (vecOf d) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((memLp_vecOf hd).locallyIntegrable (by norm_num))
  have hF : HasWeakFDerivOn volume Ω (vecOf d) (hessOf w) := by
    refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.hasWeakFDerivOn_of_forall hloc
      fun k => ?_
    rw [hb]
    have : (fun x => hessOf w x (axis k)) = vecOf (fun i => w i k) := by
      funext x; exact hessOf_apply_axis w x k
    rw [this]
    exact hasWeakLineDerivOn_vecOf fun i => hdw i k
  have hHm : MemLp (hessOf w) 2 (volume.restrict (Ω : Set (E n))) := memLp_hessOf hw
  set D : Lp (IteratedGradient (E n) 1) 2 (volume.restrict (Ω : Set (E n))) := hHm.toLp _ with hD
  have hDae : (D : E n → IteratedGradient (E n) 1) =ᵐ[volume.restrict (Ω : Set (E n))]
      hessOf w := hHm.coeFn_toLp
  set v1' : Wkp (volume : Measure (E n)) Ω 2 (0 + 1) := v1 with hv1'
  have hF' : HasWeakFDerivOn volume Ω (Wkp.iteratedGradient 0 v1')
      (D : E n → IteratedGradient (E n) 1) := by
    rw [Wkp.iteratedGradient_zero]
    exact (hF.congr_ae hG.symm).congr_ae_deriv hDae.symm
  refine ⟨Wkp.mk 0 v1' D hF', ?_, ?_, ?_⟩
  · rw [Wkp.value_mk, Wkp.value_one]; exact hv1
  · show (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (Wkp.mk 0 v1' D hF'))
      : E n → E n) =ᵐ[_] _
    rw [Wkp.lowerOrder_mk, Wkp.iteratedGradient_zero]; exact hG
  · rw [Wkp.iteratedGradient_mk]; exact hDae

end LocalCalderon.G8
