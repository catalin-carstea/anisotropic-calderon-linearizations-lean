module

public import Proof.LocalCalderon.CollarD4Short
import Mathlib

/-! # D4 `short_jets` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

/-- **D4 (short)**, jet part, TeX 947–949, in Euclidean form: `ℓ` is smooth on `Near` and
`‖∂^k ℓ‖ ≤ C_k ℓ^{1-k} r(y)^{-k}`.  Equivalent on `Near` to `|∇^k ℓ|_{h⊕h} ≤ C_k ℓ^{1-k}`
because the Christoffel symbols of `h` are `O(β)` in `g`-units and `z β = o(1)` (DESIGN.md
§D4, departure D4-a). -/
theorem short_jets (K : ℕ → ℝ) :
    ∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n,
      C.Bounded K → ∀ p ∈ C.Near m s,
        ContDiffAt ℝ ∞ (C.ell m s) p ∧
          ‖iteratedFDeriv ℝ k (C.ell m s) p‖ ≤
            Ck * C.ell m s p ^ (1 - (k : ℤ)) * (C.r m s p.2)⁻¹ ^ k := by
  intro k hk
  obtain ⟨ε₀, hε₀, Cj, H⟩ := D4Local.ell_jets_local (n := n) K
  obtain ⟨m₂, h2⟩ := D4Local.near_scaled_small (n := n) K ε₀ hε₀
  refine ⟨Cj k, max (D4Local.m1 K) m₂, fun m hm s hs C hC p hp => ?_⟩
  have hm1 : D4Local.m1 K ≤ m := le_of_max_le_left hm
  have hm2 : m₂ ≤ m := le_of_max_le_right hm
  obtain ⟨-, hsm, hj⟩ := H C hC m hm1 s hs p.1 p.2 hp.1 hp.2.1 (h2 m hm2 s hs C hC p hp)
  exact ⟨hsm, hj k hk⟩

end LocalCalderon.Thm21.Geom
