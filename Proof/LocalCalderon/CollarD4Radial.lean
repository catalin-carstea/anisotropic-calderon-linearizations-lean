module

public import Proof.LocalCalderon.CollarD4XRadial
public import Proof.LocalCalderon.CollarBG
import Mathlib

/-! # D4 `short_radial` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

/-- **D4 (short)**, radial part, used by D5 (TeX 1026–1032; reader correction 4).  Along the
`g`-ray `τ ↦ exp_y(τu)`, `|u|_g = 1`, inside `Near`: `∂_τ ℓ = (1 + o(1))/r(y)`; the eikonal
`|d_x ℓ|_h = 1` on `Near`; and the first-exit bound: points of the collar at `g`-distance
`> 10 z(y)` from `y` have `ℓ > 1/2`.  Uniform in `s` and in collars with `Bounded K`. -/
theorem short_radial (K : ℕ → ℝ) :
    ∀ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      (∀ y ∈ C.Y, ∀ u : E n, gIn C.g y u u = 1 → ∀ τ : ℝ, 0 < τ → τ ≤ 10 * C.z m s y →
        DifferentiableAt ℝ (fun τ' => C.ell m s (C.ex y (τ' • u), y)) τ ∧
          |deriv (fun τ' => C.ell m s (C.ex y (τ' • u), y)) τ - (C.r m s y)⁻¹| ≤
            η * (C.r m s y)⁻¹) ∧
      (∀ p ∈ C.Near m s,
        gInner (C.h m s 0) p.1 (gradVec (C.h m s 0) (fun x => C.ell m s (x, p.2)) p.1)
          (gradVec (C.h m s 0) (fun x => C.ell m s (x, p.2)) p.1) = 1) ∧
      (∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (10 * C.z m s y) < C.ed x y →
        cedist (C.h m s 0) C.Ωc x y < ⊤ → 1 / 2 < C.ell m s (x, y)) := by
  intro η hη
  obtain ⟨m₁, H₁⟩ := D4X.radial_deriv (n := n) K η hη
  obtain ⟨_c₀, m₂, H₂⟩ := D4X.ends (n := n) K
  obtain ⟨m₃, H₃⟩ := short_radial_exit (n := n) K
  refine ⟨max m₁ (max m₂ m₃), fun m hm s hs C hC => ⟨?_, ?_, ?_⟩⟩
  · exact H₁ m (le_of_max_le_left hm) s hs C hC
  · intro p hp
    exact (H₂ m (le_of_max_le_left (le_of_max_le_right hm)) s hs C hC p hp).2.1.1
  · exact H₃ m (le_of_max_le_right (le_of_max_le_right hm)) s hs C hC

end LocalCalderon.Thm21.Geom
