module

public import Proof.LocalCalderon.GlobalG9Assemble
public import Proof.LocalCalderon.Sobolev
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # G9, from `H²` in components to `H2Loc` in operator form -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

/-- The standard basis of `E n` as a `Module.Basis`. -/
def bas (n : ℕ) : Module.Basis (Fin n) ℝ (E n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

theorem bas_apply (i : Fin n) : bas n i = axis i := by
  simp [bas, axis]

/-- Coordinate functional as a continuous linear map. -/
def cc (i : Fin n) : E n →L[ℝ] ℝ := ((bas n).coord i).toContinuousLinearMap

theorem memLp_clm_comp' {α E' F' : Type*} [MeasurableSpace α] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {μ : Measure α} {f : α → E'}
    (L : E' →L[ℝ] F') (hf : MemLp f 2 μ) : MemLp (fun x => L (f x)) 2 μ := L.comp_memLp' hf

/-- `E n →L ℂ`-valued first jet from components. -/
def jet1 (D : Fin n → E n → ℂ) (x : E n) : E n →L[ℝ] ℂ := ∑ i, (cc i).smulRight (D i x)

/-- Second jet from components. -/
def jet2 (DD : Fin n → Fin n → E n → ℂ) (x : E n) : E n →L[ℝ] E n →L[ℝ] ℂ :=
  ∑ j, (cc j).smulRight (∑ i, (cc i).smulRight (DD i j x))

theorem h2loc_of_components {V : Opens (E n)} {w : E n → ℂ} {D : Fin n → E n → ℂ}
    {DD : Fin n → Fin n → E n → ℂ} (h : H2c V w D DD) (hw : LocalL2 (V : Set (E n)) w)
    (hD : ∀ i, LocalL2 (V : Set (E n)) (D i)) (hDD : ∀ i j, LocalL2 (V : Set (E n)) (DD i j)) :
    H2Loc V w (jet1 D) (jet2 DD) := by
  have h1 : ∀ i, HasWeakLineDerivOn volume V w (D i) ((bas n) i) := fun i => by
    rw [bas_apply]; exact h.1 i
  have hloc : LocallyIntegrableOn w V volume := (h.1 (0 : Fin n)).locallyIntegrableOn
  have hDw : HasWeakFDerivOn volume V w (jet1 D) := by
    have := (bas n).hasWeakFDerivOn_sum_smulRight hloc h1
    exact this
  -- the second derivative
  have h2 : ∀ j, HasWeakLineDerivOn volume V (jet1 D) (fun x => ∑ i, (cc i).smulRight (DD i j x))
      ((bas n) j) := fun j => by
    rw [bas_apply]
    have := HasWeakLineDerivOn.sum (μ := volume) (Ω := V) (v := axis j) Finset.univ
      (w := fun i x => (cc i).smulRight (D i x)) (w' := fun i x => (cc i).smulRight (DD i j x))
      (fun i _ => (h.2 i j).clm_comp (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) ℂ (cc i)))
    exact this
  have hloc2 : LocallyIntegrableOn (jet1 D) V volume := (h2 (0 : Fin n)).locallyIntegrableOn
  have hD2 : HasWeakFDerivOn volume V (jet1 D) (jet2 DD) :=
    (bas n).hasWeakFDerivOn_sum_smulRight hloc2 h2
  refine ⟨⟨hw, ?_, hDw⟩, ?_, hD2⟩
  · intro K hKV hK
    have : jet1 D = fun x => ∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) ℂ (cc i) (D i x) := rfl
    rw [this]
    exact memLp_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) ℂ (cc i)).comp_memLp' (hD i K hKV hK)
  · intro K hKV hK
    have : jet2 DD = fun x => ∑ j, ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) (E n →L[ℝ] ℂ) (cc j)
        (∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) ℂ (cc i) (DD i j x)) := rfl
    rw [this]
    refine memLp_finsetSum _ fun j _ => ?_
    have hG : MemLp (fun x => ∑ i, ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) ℂ (cc i) (DD i j x))
        2 (volume.restrict K) := by
      refine memLp_finsetSum (f := fun i x => ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) ℂ (cc i) (DD i j x))
        (Finset.univ) fun i _ => ?_
      exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) ℂ (cc i)).comp_memLp' (hDD i j K hKV hK)
    have hL := memLp_clm_comp' (F' := E n →L[ℝ] E n →L[ℝ] ℂ)
      (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) (E n →L[ℝ] ℂ) (cc j)) hG
    exact hL.ae_eq (Filter.Eventually.of_forall fun x => by simp)

end LocalCalderon.G9
