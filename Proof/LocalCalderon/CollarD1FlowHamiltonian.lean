module

public import Proof.LocalCalderon.CollarD1Flow
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open scoped ContDiff NNReal

/-- A compactly supported Hamiltonian field, written using a skew map from covectors to vectors. -/
def collarHamiltonianField {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : (X →L[ℝ] ℝ) →L[ℝ] X) (H : X → ℝ) (φ : X → ℝ) : X → X :=
  fun z => φ z • J (fderiv ℝ H z)

/-- Smooth cut-off Hamiltonian fields are globally Lipschitz and preserve the Hamiltonian. -/
theorem collarHamiltonianField_properties {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : (X →L[ℝ] ℝ) →L[ℝ] X) (hJ : ∀ a : X →L[ℝ] ℝ, a (J a) = 0)
    (H : X → ℝ) (hH : ContDiff ℝ ∞ H) (φ : X → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ) :
    ContDiff ℝ ∞ (collarHamiltonianField J H φ) ∧
      (∃ K : ℝ≥0, LipschitzWith K (collarHamiltonianField J H φ)) ∧
      ∀ z, fderiv ℝ H z (collarHamiltonianField J H φ z) = 0 := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ H) := by
    have h := hH.fderiv_right (m := ∞) (by simp)
    exact h
  have hv : ContDiff ℝ ∞ (collarHamiltonianField J H φ) := by
    exact hφ.smul (J.contDiff.comp hd)
  have hc : HasCompactSupport (collarHamiltonianField J H φ) := hcompact.smul_right
  refine ⟨hv, ContDiff.lipschitzWith_of_hasCompactSupport hc hv (by simp), ?_⟩
  intro z
  simp [collarHamiltonianField, hJ]

/-- The energy is constant along the globally defined cut-off Hamiltonian flow. -/
theorem collarHamiltonianFlow_energy {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (J : (X →L[ℝ] ℝ) →L[ℝ] X) (hJ : ∀ a : X →L[ℝ] ℝ, a (J a) = 0)
    (H : X → ℝ) (hH : ContDiff ℝ ∞ H) (φ : X → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField J H φ)) (x : X) (t : ℝ) :
    H (ODE.globalSolution (collarHamiltonianField J H φ) hK x t) = H x := by
  have hc := collarHamiltonianField_properties J hJ H hH φ hφ hcompact
  have he := collar_flow_conservation H (collarHamiltonianField J H φ)
    (ODE.globalSolution (collarHamiltonianField J H φ) hK x)
    (hH.differentiable (by simp)) (ODE.hasDerivAt_globalSolution _ hK x)
    (fun s => hc.2.2 _) t
  simpa [ODE.globalSolution_zero] using he

end LocalCalderon.Thm21.Geom.Construct
