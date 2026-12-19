module

public import Proof.LocalCalderon.CollarD1Assembly
public import Proof.LocalCalderon.CollarD4Normal
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set
open LocalCalderon.Thm21

variable {n : ℕ}

open Construct in
/-- The concrete collar supplies the connected-interior, null-frontier and
supporting-surface facts together with the uniform margin used in the case glue. -/
theorem collar_exists_std (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n)
    (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (h0 : g₁ 0 = 1 ∧ g₂ 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩) :
    ∃ (ε t₀ R₀ R lam₀ : ℝ) (K : ℕ → ℝ), 0 < lam₀ ∧ ∀ lam ∈ Ioo (0 : ℝ) lam₀,
      ∃ C : Collar n, C.vert = ⟨n - 1, by omega⟩ ∧ C.ε = ε ∧ C.t₀ = t₀ ∧ C.R₀ = R₀ ∧
        C.R = R ∧ C.Bounded K ∧
        (∀ x ∈ C.Ω, lam • x ∈ I.U ∧ C.gm 0 x = g₁ (lam • x) ∧ C.gm 1 x = g₂ (lam • x)) ∧
        C.W = {x | x ∈ C.Ω ∧ lam • x ∈ I.W} ∧ C.StdFacts ∧
        (∀ y ∈ C.Yh, Metric.ball y (K 0)⁻¹ ⊆ C.Y₀) ∧ Convex ℝ (C.Ω : Set (E n)) :=
  collar_exists_std_of_normalRadius (fun K hK δ hδ => normal_radius K hK δ hδ) hn I g₁ g₂ hg₁ hg₂ h0 htan

end LocalCalderon.Thm21.Geom
