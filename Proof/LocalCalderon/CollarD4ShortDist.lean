module

public import Proof.LocalCalderon.CollarD4Dist
import Mathlib

/-! # D4 `short_dist` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set
open scoped ContDiff ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

/-- **D4 (short)**, distance part, TeX 945–949: `ℓ = (1 + o(1)) d_g(x,y) / r(y)` on `Near`,
`o(1)` uniform in `s` and the dilation as `m → ∞`. -/
theorem short_dist (K : ℕ → ℝ) :
    ∀ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s,
        |C.ell m s p - C.d p.1 p.2 / C.r m s p.2| ≤ η * (C.d p.1 p.2 / C.r m s p.2) := by
  intro η hη
  obtain ⟨m₀, H⟩ := D4Local.short_dist_local (n := n) K η hη
  exact ⟨m₀, fun m hm s hs C hC p hp => H m hm s hs C hC p.1 p.2 hp.1 hp.2.1 hp.2.2⟩

end LocalCalderon.Thm21.Geom
