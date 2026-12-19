module
public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.ENodeGlueTubeGeometry
import Proof.LocalCalderon.ENodeE1Reg
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TauCeti TopologicalSpace LocalCalderon.Thm21

/-- The kernel and its first weak jet vanish on the open exterior portion
of the tube. -/
theorem traceHyp_exterior_jets {n : ℕ} (C : Collar n) (m : ℕ) (s σ CF CH Cprep : ℝ)
    (L₁ L₂ : Op n) (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
    (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J a : E n → ℂ)
    (hT : C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a) :
    DH =ᵐ[volume.restrict {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ C.W}] 0 := by
  obtain ⟨O, hTO, -, hweak, -⟩ := hT.1
  let U : Opens (P n) := ⟨C.Tube m s ∩ Prod.snd ⁻¹' C.W,
    (C.enode_tube_open m s).inter (C.W_open.preimage continuous_snd)⟩
  have hU : U ≤ O := fun _ hp => hTO hp.1
  have hzero : H =ᵐ[volume.restrict U] 0 := hT.2.2.2.2.1
  have hw : HasWeakFDerivOn volume U (fun _ => (0 : ℂ)) DH :=
    (hweak.mono hU).congr_ae hzero
  have hz : HasWeakFDerivOn volume U (fun _ => (0 : ℂ)) (fun _ => 0) :=
    hasWeakFDerivOn_const 0
  exact hw.ae_eq hz

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.traceHyp_exterior_jets
