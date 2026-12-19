module

public import Proof.LocalCalderon.CollarD5Perturb
public import Proof.LocalCalderon.CollarD5IndexGap
import Proof.LocalCalderon.CollarD4Comp
import Mathlib

/-! The strict mixed test on the moving distance-sphere front. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 PG D1 D4Local D4X
open scoped ContDiff
variable {n : ℕ}

theorem mixedTest_sub_const_iff (g₁ g₂ : MetricField n) (f : P n → ℝ) (p : P n) (c : ℝ) :
    MixedTest g₁ g₂ (fun q => f q - c) p ↔ MixedTest g₁ g₂ f p := by
  simp only [MixedTest, fderiv_sub_const]

/-- Strict pseudoconvexity of `ℓ - 1/2` for the two original metric factors,
uniformly for the sufficiently large collar exponents. -/
theorem level_mixed_test (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → C.MetricBound C₀ m s →
      ∀ p ∈ C.Near m s, C.ell m s p = 1 / 2 →
      MixedTest (C.gm 0) (C.gm 1) (fun q => C.ell m s q - 1 / 2) p := by
  obtain ⟨c₀, hc₀, mi, hi⟩ := index_tangential_gap (n := n) K
  obtain ⟨B, hB, me, hE⟩ := second_connection_error (n := n) K C₀
  obtain ⟨md, hD⟩ := ell_contDiffAt_near (n := n) K
  obtain ⟨_, mg, hG⟩ := ends (n := n) K
  obtain ⟨mn, hN⟩ := exists_minimizing_adm_near (n := n) K
  let δ := c₀ / (8 * (B + 1) * (1 + cβ⁻¹))
  have hδ : 0 < δ := by dsimp [δ]; have := cβ_pos; positivity
  obtain ⟨mr, hR⟩ := radius_small_at_Y (n := n) hδ
  refine ⟨1 + mi + me + md + mg + mn + mr, fun m hm s hs C hC hM p hp hL => ?_⟩
  let f := C.ell m s
  let h := C.h m s 0
  let k := C.h m s 1
  let r := C.r m s p.2
  let β := C.β m s p.2
  have hy : p.2 ∈ C.Y := hp.1
  have hr : 0 < r := cc_r_pos C m hs.1 _
  have hβ : cβ ≤ β := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact (by nlinarith [mul_nonneg (sub_nonneg.mpr h1) cβ_pos.le] : cβ ≤ (m : ℝ) * cβ).trans
      (beta_ge C (by omega) hs.1 hs.2 (t_le_of_mem_Y C hy))
  have hβ1 : 1 + β ≤ (1 + cβ⁻¹) * β := by
    have he : cβ⁻¹ * cβ = 1 := inv_mul_cancel₀ cβ_pos.ne'
    have h1 := mul_le_mul_of_nonneg_left hβ (inv_nonneg.mpr cβ_pos.le)
    linarith only [he, h1, show (1 + cβ⁻¹) * β = β + cβ⁻¹ * β by ring]
  have hrδ : r < δ := hR m (by omega) s hs C p.2 hy
  have herr : 2 * (B * r ^ 3 * (1 + β)) < c₀ * f p * r ^ 2 * β := by
    have hβ0 := cβ_pos.trans_le hβ
    have hr' := (lt_div_iff₀ (show 0 < 8 * (B + 1) * (1 + cβ⁻¹) by have := cβ_pos; positivity)).1 hrδ
    have hscale : 2 * (B + 1) * r * (1 + cβ⁻¹) < c₀ / 2 := by
      nlinarith only [hr', hc₀]
    have he0 : 2 * (B * r ^ 3 * (1 + β)) ≤
        (2 * (B + 1) * r * (1 + cβ⁻¹)) * (r ^ 2 * β) := by
      calc
        _ ≤ 2 * (B * r ^ 3 * ((1 + cβ⁻¹) * β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ1 (by positivity)) (by norm_num)
        _ ≤ 2 * ((B + 1) * r ^ 3 * ((1 + cβ⁻¹) * β)) := by
          have hcβ := cβ_pos
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
              (by positivity)) (by norm_num)
        _ = _ := by ring
    refine he0.trans_lt ?_
    have ht := mul_lt_mul_of_pos_right hscale (show 0 < r ^ 2 * β by positivity)
    change f p = 1 / 2 at hL
    rw [hL]
    convert ht using 1; ring
  have hsm : ContDiffAt ℝ ∞ f p := hD m (by omega) s hs C hC p hp
  have hd : DifferentiableAt ℝ f p := hsm.differentiableAt (by simp)
  obtain ⟨_, ⟨hex, _, _⟩, ⟨hey, _, _⟩⟩ := hG m (by omega) s hs C hC p hp
  have hx : gInner h p.1 (grF h p.1 (rx f p)) (grF h p.1 (rx f p)) = 1 := by
    rw [rx_grad_slice hd]
    exact hex
  have hy' : gInner h p.2 (grF h p.2 (ry f p)) (grF h p.2 (ry f p)) = 1 := by
    rw [ry_grad_slice hd]
    exact hey
  obtain ⟨hpos, hgap⟩ := hi m (by omega) s hs C hC p hp
  have hgap' (U V : E n) (hU : gIn h p.1 U (WithLp.toLp 2 (grF h p.1 (rx f p))) = 0) :
      c₀ * f p * r ^ 2 * β * gIn h p.1 U U ≤ prodHess h h f p U V := by
    rw [rx_grad_slice hd] at hU
    exact hgap U V hU
  have htest : MixedTest h k f p :=
    mixedTest_of_connection_error (hsm.of_le (by simp)) (gradient_components_nonzero hx)
      (gradient_components_nonzero hy') hx herr hpos hgap' (hE m (by omega) s hs C hC hM p hy hd hy')
  obtain ⟨c, ha, _, _, _, _⟩ := hN m (by omega) s hs C hC p hp
  have hxΩc : p.1 ∈ C.Ωc := ha.2.2.1 ▸ ha.2.2.2 1 ⟨zero_le_one, le_rfl⟩
  have hyΩc : p.2 ∈ C.Ωc := ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  let φ : E n → ℝ := fun z => C.vr m s z + C.ε * z C.vert
  have hdφ (z : E n) (hz : z ∈ C.Ωc) : DifferentiableAt ℝ φ z := by
    have hv := (cc_vr_contDiffAt C hC (m := m) hs.1 hz).differentiableAt (by simp)
    exact hv.add (by fun_prop)
  have hh (j : Fin 2) : C.h m s j = ccConf (C.gm j) φ := by
    rw [cc_h_conf' C m hs.1]
    funext z
    simp only [ccConf, Collar.gam, φ, smul_smul]
    rw [← Real.exp_add]
    congr 2
    ring
  have hg (j : Fin 2) (z : E n) (hz : z ∈ C.Ω) (i l : Fin n) :
      DifferentiableAt ℝ (fun w => C.gm j w i l) z :=
    ((C.gm_smooth j i l).contDiffAt (C.Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hxΩ := C.Ωc_sub hxΩc
  have hyΩ := C.Ωc_sub hyΩc
  rw [mixedTest_sub_const_iff]
  apply (mixedTest_conformal_iff (C.gm_posDef 0 p.1 hxΩ) (C.gm_posDef 1 p.2 hyΩ)
    (hg 0 p.1 hxΩ) (hg 1 p.2 hyΩ) (hdφ p.1 hxΩc) (hdφ p.2 hyΩc) f).1
  rwa [← hh 0, ← hh 1]

end LocalCalderon.Thm21.Geom
