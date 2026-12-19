module
public import Proof.LocalCalderon.Magnetic

/-! Integrator-owned statement of the transport of `H2Trace` data by a diffeomorphism
and a smooth multiplier. Workers must not edit this file. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]
local notation "J" => 𝓡∂ n
local notation "C" => 𝓘(ℝ, ℂ)

/-- The form of `(ρ u) ∘ Φ⁻¹`: `y ↦ (ρ Du + u dρ) ∘ dΦ⁻¹` at `Φ⁻¹ y`. -/
def transportForm (Φ : M ≃ₘ⟮J, J⟯ N) (ρ u : M → ℂ) (Du : Form n M) : Form n N :=
  fun y => (ρ (Φ.symm y) • Du (Φ.symm y) +
      u (Φ.symm y) • (show TangentSpace J (Φ.symm y) →L[ℝ] ℂ from mfderiv J C ρ (Φ.symm y))) ∘L
    mfderiv J J Φ.symm y

/-- `H2Trace` data are transported by diffeomorphisms and smooth multipliers. -/
def H2TraceTransport (Φ : M ≃ₘ⟮J, J⟯ N) : Prop :=
  ∀ ρ : M → ℂ, ContMDiff J C ∞ ρ →
    ∀ (u : M → ℂ) (Du : Form n M) (h : M → ℂ), ContMDiff J C ∞ h → H2Trace u Du h →
      H2Trace (fun y => ρ (Φ.symm y) * u (Φ.symm y)) (transportForm Φ ρ u Du)
        (fun y => ρ (Φ.symm y) * h (Φ.symm y))

end LocalCalderon
