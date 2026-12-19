module

public import Mathlib

/-! # G11, step 2a: exactly linear representatives of ae-linear maps -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11

/-- From a linear map `Φ : S → V/N₂` killing `S ∩ N₁`, build an exactly linear `R : V → V`
whose class agrees with `Φ` on `S` and which maps `N₁` into `N₂`. -/
theorem exists_linear_rep {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S N₁ N₂ : Submodule ℂ V) (Φ : S →ₗ[ℂ] V ⧸ N₂)
    (hΦ : ∀ s : S, (s : V) ∈ N₁ → Φ s = 0) :
    ∃ R : V →ₗ[ℂ] V, (∀ s : S, Submodule.Quotient.mk (R s) = Φ s) ∧ ∀ f ∈ N₁, R f ∈ N₂ := by
  let π : V →ₗ[ℂ] V ⧸ N₁ := N₁.mkQ
  let πS : S →ₗ[ℂ] V ⧸ N₁ := π.comp S.subtype
  have hker : LinearMap.ker πS ≤ LinearMap.ker Φ := by
    intro s hs
    have : (s : V) ∈ N₁ := by
      have h0 : π (s : V) = 0 := hs
      exact (Submodule.Quotient.mk_eq_zero N₁).1 h0
    exact hΦ s this
  let Ψ₀ : (S ⧸ LinearMap.ker πS) →ₗ[ℂ] V ⧸ N₂ := (LinearMap.ker πS).liftQ Φ hker
  let Ψ₁ : LinearMap.range πS →ₗ[ℂ] V ⧸ N₂ :=
    Ψ₀.comp (LinearMap.quotKerEquivRange πS).symm.toLinearMap
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend Ψ₁
  have hsec : ∃ σ : (V ⧸ N₂) →ₗ[ℂ] V, N₂.mkQ.comp σ = LinearMap.id :=
    LinearMap.exists_rightInverse_of_surjective N₂.mkQ (LinearMap.range_eq_top.2 N₂.mkQ_surjective)
  obtain ⟨σ, hσ⟩ := hsec
  refine ⟨σ.comp (Ψ.comp π), fun s => ?_, fun f hf => ?_⟩
  · have h1 : N₂.mkQ (σ (Ψ (π (s : V)))) = Ψ (π (s : V)) := by
      have := congrArg (fun T : (V ⧸ N₂) →ₗ[ℂ] V ⧸ N₂ => T (Ψ (π (s : V)))) hσ
      simpa using this
    show N₂.mkQ (σ (Ψ (π (s : V)))) = Φ s
    rw [h1]
    have h2 : Ψ (π (s : V)) = Ψ₁ ⟨πS s, ⟨s, rfl⟩⟩ := by
      have := congrArg (fun T : LinearMap.range πS →ₗ[ℂ] V ⧸ N₂ => T ⟨πS s, ⟨s, rfl⟩⟩) hΨ
      simpa [πS] using this
    rw [h2]
    show Ψ₀ ((LinearMap.quotKerEquivRange πS).symm ⟨πS s, ⟨s, rfl⟩⟩) = Φ s
    have : (LinearMap.quotKerEquivRange πS).symm ⟨πS s, ⟨s, rfl⟩⟩ =
        Submodule.Quotient.mk s := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    rw [this]
    rfl
  · have : π f = 0 := (Submodule.Quotient.mk_eq_zero N₁).2 hf
    show σ (Ψ (π f)) ∈ N₂
    rw [this, map_zero, map_zero]
    exact N₂.zero_mem

end LocalCalderon.Global.G11
