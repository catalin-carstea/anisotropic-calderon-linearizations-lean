module

public import Proof.LocalCalderon.CollarD4XExp
import Mathlib

/-! # D4 `ell_expansions` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

theorem D4X.scale_sq (K : ℕ → ℝ) (C : Collar n) (m : ℕ) (s : ℝ) (y : E n) :
    (C.r m s y * D4X.bS K C m s y) ^ 2 = D4Local.Lg n K * C.δ m s y ^ 2 := by
  have hL : 0 ≤ D4Local.Lg n K := by linarith [D4Local.one_le_Lg' (n := n) K]
  simp only [D4X.bS, Collar.δ]
  rw [show (C.r m s y * (Real.sqrt (D4Local.Lg n K) * C.β m s y)) ^ 2 =
    Real.sqrt (D4Local.Lg n K) ^ 2 * (C.r m s y * C.β m s y) ^ 2 by ring, Real.sq_sqrt hL]

/-- **D4 supplement** used by F1 (TeX 1500–1560): `Δ_{h,x} ℓ = (n-1)/ℓ + O(ℓ δ²)` and
`Hess_{h,x}(ℓ²/2) = h + O((ℓδ)²)`, `δ = r(y)β(y)`, on `Near` with `ℓ ≥ 1/2`; and the same
at the `y` endpoint (`Δ_{h,y}`, `Hess_{h,y}`, reader correction 5). -/
theorem ell_expansions (K : ℕ → ℝ) :
    ∃ C₁ : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, 1 / 2 ≤ C.ell m s p →
        (|lap (C.h m s 0) (fun x => C.ell m s (x, p.2)) p.1 - (n - 1) / C.ell m s p| ≤
            C₁ * C.ell m s p * C.δ m s p.2 ^ 2 ∧
          ∀ v : Fin n → ℝ,
            |covHess (C.h m s 0) (fun x => C.ell m s (x, p.2) ^ 2 / 2) p.1 v v -
                gInner (C.h m s 0) p.1 v v| ≤
              C₁ * (C.ell m s p * C.δ m s p.2) ^ 2 * gInner (C.h m s 0) p.1 v v) ∧
        |lap (C.h m s 0) (fun y => C.ell m s (p.1, y)) p.2 - (n - 1) / C.ell m s p| ≤
            C₁ * C.ell m s p * C.δ m s p.2 ^ 2 ∧
          ∀ v : Fin n → ℝ,
            |covHess (C.h m s 0) (fun y => C.ell m s (p.1, y) ^ 2 / 2) p.2 v v -
                gInner (C.h m s 0) p.2 v v| ≤
              C₁ * (C.ell m s p * C.δ m s p.2) ^ 2 * gInner (C.h m s 0) p.2 v v := by
  obtain ⟨c₀, m₀, H⟩ := D4X.ends (n := n) K
  have hL : 1 ≤ D4Local.Lg n K := D4Local.one_le_Lg' (n := n) K
  refine ⟨(n + 1) * |c₀| * D4Local.Lg n K, m₀, fun m hm s hs C hC p hp hhalf => ?_⟩
  obtain ⟨hg, ⟨-, hxH, hxL⟩, ⟨-, hyH, hyL⟩⟩ := H m hm s hs C hC p hp
  have hsq := D4X.scale_sq K C m s p.2
  have hℓ : 0 ≤ C.ell m s p := by linarith
  have hc : c₀ ≤ (n + 1) * |c₀| := by
    have : (0 : ℝ) ≤ n * |c₀| := by positivity
    nlinarith [le_abs_self c₀]
  have hnc : n * c₀ ≤ (n + 1) * |c₀| := by
    have : (n : ℝ) * c₀ ≤ n * |c₀| := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    nlinarith [abs_nonneg c₀]
  have hδ : 0 ≤ C.δ m s p.2 ^ 2 := sq_nonneg _
  have lapb : n * c₀ * (C.r m s p.2 * D4X.bS K C m s p.2) ^ 2 * C.ell m s p ≤
      (n + 1) * |c₀| * D4Local.Lg n K * C.ell m s p * C.δ m s p.2 ^ 2 := by
    rw [hsq]
    have hX : 0 ≤ D4Local.Lg n K * C.δ m s p.2 ^ 2 * C.ell m s p := by positivity
    have := mul_le_mul_of_nonneg_right hnc hX
    nlinarith
  have hessb : ∀ x : E n, (∀ v : Fin n → ℝ, 0 ≤ gInner (C.h m s 0) x v v) → ∀ v : Fin n → ℝ,
      c₀ * (C.r m s p.2 * D4X.bS K C m s p.2 * C.ell m s p) ^ 2 * gInner (C.h m s 0) x v v ≤
      (n + 1) * |c₀| * D4Local.Lg n K * (C.ell m s p * C.δ m s p.2) ^ 2 *
        gInner (C.h m s 0) x v v := by
    intro x hx v
    rw [mul_pow, hsq]
    have hX : 0 ≤ D4Local.Lg n K * C.δ m s p.2 ^ 2 * C.ell m s p ^ 2 * gInner (C.h m s 0) x v v :=
      mul_nonneg (by positivity) (hx v)
    have := mul_le_mul_of_nonneg_right hc hX
    nlinarith
  refine ⟨⟨hxL.trans lapb, fun v => (hxH v).trans (hessb p.1 (fun w => (hg w).1) v)⟩,
    hyL.trans lapb, fun v => (hyH v).trans (hessb p.2 (fun w => (hg w).2) v)⟩

end LocalCalderon.Thm21.Geom
