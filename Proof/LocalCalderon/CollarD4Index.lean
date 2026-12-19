module

public import Proof.LocalCalderon.CollarD4IdxInst
import Proof.LocalCalderon.CollarD4IdxShoot
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set
open scoped ContDiff
open LocalCalderon.Thm21 D4X D4Local

variable {n : ℕ}

/-- The product Hessian lower bound with constants uniform over the admissible collars. -/
theorem index_bound (K : ℕ → ℝ) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, ∀ γc : ℝ → E n, IsGeod (C.h m s 0) γc → γc 0 = p.2 → γc 1 = p.1 →
        (∀ t ∈ Icc (0 : ℝ) 1, γc t ∈ C.Ωc) → curveLen (C.h m s 0) γc = C.ell m s p →
        ∀ U V : E n, ∀ Z : ℝ → E n, IsPar (C.h m s 0) γc Z → Z 1 = U →
          let hy := C.h m s 0
          let y := p.2
          let T := (gNorm hy y (deriv γc 0))⁻¹ • deriv γc 0
          let Up := Z 0 - gIn hy y (Z 0) T • T
          let Vp := V - gIn hy y V T • T
          c * (gIn hy y (Up - Vp) (Up - Vp) +
              C.ell m s p ^ 2 * C.r m s y ^ 2 * C.β m s y * (gIn hy y Up Up + gIn hy y Vp Vp)) ≤
            C.ell m s p * prodHess hy hy (C.ell m s) p U V := by
  obtain ⟨Λ, B, ρ, Cj, mp, hΛ, _, hρ4, hpack⟩ := near_pack (n := n) K
  obtain ⟨δ, hδ, r, hr, hshoot⟩ := Idx.shoot_data (n := n) Λ B hΛ
  obtain ⟨cK, hcK, mc, hcurv⟩ := Idx.curv_nonunit (n := n) K
  let den := Real.exp 2 ^ 2 * 3
  let c₁ := min 1 (2 * cK / den)
  have hden : 0 < den := by dsimp [den]; positivity
  have hc₁ : 0 < c₁ := lt_min zero_lt_one (by positivity)
  have hc₁K : c₁ * Real.exp 2 ^ 2 * 3 ≤ 2 * cK := by
    rw [mul_assoc]
    exact (le_div_iff₀ hden).mp (min_le_right _ _)
  let ε := min (1 / (8 * Λ)) (min (δ / (8 * Λ)) (r / 2))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hL : 0 < Real.sqrt (Lg n K) := Real.sqrt_pos.mpr (by linarith [one_le_Lg' (n := n) K])
  obtain ⟨ms, hsmall⟩ := near_scaled_small (n := n) K (ε / Real.sqrt (Lg n K)) (by positivity)
  refine ⟨c₁ / 8, by positivity, mp + mc + ms, ?_⟩
  intro m hm s hs C hC p hp γc hγc hγ0 hγ1 hγΩ hlen U V Z hZ hZ1
  obtain ⟨hm1, G, hξρ, hdb, hbg, -, hgerm⟩ := hpack m (by omega) s hs C hC p hp
  obtain ⟨γ, hγ, hshoot'⟩ := hshoot (kS K C m s p.2) G.smooth G.symm G.ell G.jets
  have hscaled := hsmall m (by omega) s hs C hC p hp
  rw [lt_div_iff₀ hL] at hscaled
  have hnorm : ‖aff p.2 (bS K C m s p.2) p.1‖ < ε := by
    rw [aff, norm_smul, Real.norm_of_nonneg G.b_pos.le]
    change (Real.sqrt (Lg n K) * C.β m s p.2) * ‖p.1 - p.2‖ < ε
    linarith only [hscaled, show (Real.sqrt (Lg n K) * C.β m s p.2) * ‖p.1 - p.2‖ =
      C.β m s p.2 * ‖p.1 - p.2‖ * Real.sqrt (Lg n K) by ring]
  have h1 := (lt_div_iff₀ (show 0 < 8 * Λ by positivity)).mp (hnorm.trans_le (min_le_left _ _))
  have h2 := (lt_div_iff₀ (show 0 < 8 * Λ by positivity)).mp
    (hnorm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 := (lt_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp
    (hnorm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  exact Idx.index_instance K C hC hm1 hs hp hΛ G hδ hγ hshoot'
    (by linarith) (by linarith) (by linarith) (hξρ.le.trans hρ4) hdb hbg.1 hgerm
    (hcurv m (by omega) s hs C hC) hc₁ (min_le_left _ _) hc₁K hγc hγ0 hγ1 hγΩ hlen U V hZ hZ1

end LocalCalderon.Thm21.Geom
