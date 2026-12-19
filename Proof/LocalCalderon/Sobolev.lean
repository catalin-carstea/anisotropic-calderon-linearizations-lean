module

public import Proof.LocalCalderon.Geometry

/-! Shared chart-level Sobolev vocabulary for the proof (integrator-owned interface).
Functions are plain representatives on the model space `E n`; regularity is a predicate. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory TopologicalSpace
open scoped ContDiff Topology

variable {d : ℕ}

/-- Square integrable on every compact subset of `U`. -/
def L2Loc {F : Type*} [NormedAddCommGroup F] (U : Set (E d)) (u : E d → F) : Prop :=
  ∀ K ⊆ U, IsCompact K → MemLp u 2 (volume.restrict K)

/-- Essentially bounded on every compact subset of `U`. -/
def LInfLoc {F : Type*} [NormedAddCommGroup F] (U : Set (E d)) (u : E d → F) : Prop :=
  ∀ K ⊆ U, IsCompact K → MemLp u ⊤ (volume.restrict K)

/-- `u ∈ H¹_loc(Ω)` with weak differential `Du`. -/
def H1Loc (Ω : Opens (E d)) (u : E d → ℂ) (Du : E d → E d →L[ℝ] ℂ) : Prop :=
  L2Loc Ω u ∧ L2Loc Ω Du ∧ TauCeti.HasWeakFDerivOn volume Ω u Du

/-- `u ∈ H²_loc(Ω)` with weak differentials `Du`, `D2u`. -/
def H2Loc (Ω : Opens (E d)) (u : E d → ℂ) (Du : E d → E d →L[ℝ] ℂ)
    (D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ) : Prop :=
  H1Loc Ω u Du ∧ L2Loc Ω D2u ∧ TauCeti.HasWeakFDerivOn volume Ω Du D2u

/-- Nondivergence second-order operator `-aⁱᵏ∂ᵢ∂ₖu + bⁱ∂ᵢu + c u` applied to a jet. -/
def ndOp (a : E d → Matrix (Fin d) (Fin d) ℝ) (b : E d → Fin d → ℂ) (c : E d → ℂ)
    (u : E d → ℂ) (Du : E d → E d →L[ℝ] ℂ) (D2u : E d → E d →L[ℝ] E d →L[ℝ] ℂ)
    (x : E d) : ℂ :=
  -(∑ i, ∑ k, ((a x i k : ℝ) : ℂ) * D2u x (axis i) (axis k)) +
    ∑ i, b x i * Du x (axis i) + c x * u x

/-- Real smooth uniformly elliptic principal part on `Ω`. -/
def SmoothElliptic (Ω : Set (E d)) (a : E d → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i k, ContDiffOn ℝ ∞ (fun x => a x i k) Ω) ∧ ∀ x ∈ Ω, (a x).PosDef

/-- Weak unique continuation (target of the first UCP assignment). -/
def WeakUCP (d : ℕ) : Prop :=
  ∀ (Ω : Opens (E d)), IsConnected (Ω : Set (E d)) →
  ∀ a b c, SmoothElliptic Ω a → (∀ i, ContDiffOn ℝ ∞ (fun x => b x i) Ω) → LInfLoc Ω c →
  ∀ u Du D2u, H2Loc Ω u Du D2u → (∀ᵐ x ∂volume.restrict Ω, ndOp a b c u Du D2u x = 0) →
  ∀ V : Set (E d), IsOpen V → V.Nonempty → V ⊆ Ω → u =ᵐ[volume.restrict V] 0 →
  u =ᵐ[volume.restrict Ω] 0

end LocalCalderon
