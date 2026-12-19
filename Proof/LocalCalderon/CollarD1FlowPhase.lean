module

public import Proof.LocalCalderon.CollarD1FlowHamiltonian
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open LocalCalderon.Thm21
open scoped RealInnerProductSpace NNReal

/-- Extended phase space: position, covector and the frozen dilation parameter. -/
abbrev CollarPhase (n : ℕ) := E n × E n × ℝ

def collarPhaseX (n : ℕ) : E n →L[ℝ] CollarPhase n :=
  ContinuousLinearMap.inl ℝ (E n) (E n × ℝ)

def collarPhaseP (n : ℕ) : E n →L[ℝ] CollarPhase n :=
  (ContinuousLinearMap.inr ℝ (E n) (E n × ℝ)).comp
    (ContinuousLinearMap.inl ℝ (E n) ℝ)

/-- The canonical Poisson tensor, with zero component in the parameter direction. -/
def collarPhaseJ (n : ℕ) : (CollarPhase n →L[ℝ] ℝ) →L[ℝ] CollarPhase n :=
  let r := (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let rx := r.comp ((ContinuousLinearMap.compL ℝ (E n) (CollarPhase n) ℝ).flip (collarPhaseX n))
  let rp := r.comp ((ContinuousLinearMap.compL ℝ (E n) (CollarPhase n) ℝ).flip (collarPhaseP n))
  rp.prod ((-rx).prod 0)

theorem collarPhaseJ_skew (n : ℕ) (a : CollarPhase n →L[ℝ] ℝ) : a (collarPhaseJ n a) = 0 := by
  let x := (InnerProductSpace.toDual ℝ (E n)).symm (a.comp (collarPhaseX n))
  let p := (InnerProductSpace.toDual ℝ (E n)).symm (a.comp (collarPhaseP n))
  have hx : ∀ v, a (collarPhaseX n v) = inner ℝ x v := by
    intro v
    exact (InnerProductSpace.toDual_symm_apply (x := v) (y := a.comp (collarPhaseX n))).symm
  have hp : ∀ v, a (collarPhaseP n v) = inner ℝ p v := by
    intro v
    exact (InnerProductSpace.toDual_symm_apply (x := v) (y := a.comp (collarPhaseP n))).symm
  have heq : collarPhaseJ n a = collarPhaseX n p - collarPhaseP n x := by
    simp [collarPhaseJ, collarPhaseX, collarPhaseP, x, p]
  rw [heq, map_sub, hx, hp, real_inner_comm]
  exact sub_self _

/-- The Poisson tensor has no component in the parameter direction. -/
theorem collarPhaseJ_parameter (n : ℕ) (a : CollarPhase n →L[ℝ] ℝ) :
    (collarPhaseJ n a).2.2 = 0 := by
  simp [collarPhaseJ]

/-- The dilation parameter remains constant along every cut-off Hamiltonian trajectory. -/
theorem collarPhaseFlow_parameter (n : ℕ) (H : CollarPhase n → ℝ) (φ : CollarPhase n → ℝ)
    {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))
    (q : CollarPhase n) (t : ℝ) :
    (ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK q t).2.2 = q.2.2 := by
  let L : CollarPhase n →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (E n) ℝ).comp
      (ContinuousLinearMap.snd ℝ (E n) (E n × ℝ))
  have h := collar_flow_frozen (collarHamiltonianField (collarPhaseJ n) H φ) hK L
    (fun z => by simp [L, collarHamiltonianField, collarPhaseJ_parameter]) q t
  exact h

end LocalCalderon.Thm21.Geom.Construct
