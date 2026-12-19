module

public import Proof.LocalCalderon.CollarD1Assembly
public import Proof.LocalCalderon.CollarD4Normal
import Mathlib

/-! # D1 `collar_exists` (TeX 764–834)

Integrator-written, 2026-12-19. Closes the conditional assembly `collar_exists_of_normalRadius`
with G4 `normal_radius` (collar-d4-4). Statement verbatim from `design/collar/CollarD1Plan.lean`. -/

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set
open LocalCalderon.Thm21

variable {n : ℕ}

open Construct in
/-- **D1** (TeX 764–834). -/
theorem collar_exists (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n)
    (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (h0 : g₁ 0 = 1 ∧ g₂ 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩) :
    ∃ (ε t₀ R₀ R lam₀ : ℝ) (K : ℕ → ℝ), 0 < lam₀ ∧ ∀ lam ∈ Ioo (0 : ℝ) lam₀,
      ∃ C : Collar n, C.vert = ⟨n - 1, by omega⟩ ∧ C.ε = ε ∧ C.t₀ = t₀ ∧ C.R₀ = R₀ ∧
        C.R = R ∧ C.Bounded K ∧
        (∀ x ∈ C.Ω, lam • x ∈ I.U ∧ C.gm 0 x = g₁ (lam • x) ∧ C.gm 1 x = g₂ (lam • x)) ∧
        C.W = {x | x ∈ C.Ω ∧ lam • x ∈ I.W} :=
  collar_exists_of_normalRadius (fun K hK δ hδ => normal_radius K hK δ hδ) hn I g₁ g₂ hg₁ hg₂ h0 htan

end LocalCalderon.Thm21.Geom
