module

public import Proof.LocalCalderon.CollarD4Jets
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarD1Radius
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarBG
import Mathlib

/-! # D4 index bound: points of the scaled ball lie in the band

A two-sided variant of `D4Local.scale_point`: the points of the scaled unit ball lie in the
collar band, with comparable `r` and a lower bound on `β`. -/

-- Adapted from Proof/LocalCalderon/CollarD4Jets.lean (anisotropic-calderon-linearizations)
@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D4Local Set Metric Filter
open scoped ContDiff ENNReal Topology
variable {n : ℕ}

/-- Points of the scaled unit ball: in the collar band, with comparable `r` and `β`. -/
theorem scale_point_band (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {m : ℕ} (hm : m1 K ≤ m)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y) {ξ : E n}
    (hξ : ξ ∈ Metric.ball (0 : E n) 1) :
    y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ ∈ (C.Ωc : Set (E n)) ∧
    |C.t (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ)| < 1 / 16 ∧
    C.r m s (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ) ≤ Real.exp 2 * C.r m s y ∧
    C.r m s y ≤ Real.exp 2 * C.r m s (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ) ∧
    2 / 3 * C.β m s y ≤ C.β m s (y + (Real.sqrt (Lg n K) * C.β m s y)⁻¹ • ξ) := by
  have hK := K0_pos C hC
  have hm2 : 2 ≤ m := (two_le_m1 K).trans hm
  have hΛ1 := one_le_Lg (n := n) hK
  have hΛ : 0 < Lg n K := by linarith
  have hsq : 0 < Real.sqrt (Lg n K) := Real.sqrt_pos.mpr hΛ
  have hβ := beta_pos_Y C (m := m) (by omega) hs hy
  set b := Real.sqrt (Lg n K) * C.β m s y with hb
  have hbpos : 0 < b := mul_pos hsq hβ
  have hbig := scale_big C hC hm hs hy
  have hR : (K 0)⁻¹ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
  have hKR : 1 ≤ K 0 * C.R := by
    have := mul_le_mul_of_nonneg_left hR hK.le
    rwa [mul_inv_cancel₀ hK.ne'] at this
  set ρE := C.R / Real.sqrt (Lg n K) with hρE
  have hρE0 : 0 < ρE := div_pos C.R_pos hsq
  have hρ : Real.sqrt (Lg n K) * ρE < 2 * C.R := by
    rw [hρE, mul_div_cancel₀ _ hsq.ne']; linarith [C.R_pos]
  have hbρ : b⁻¹ ≤ ρE := by
    rw [inv_le_comm₀ hbpos hρE0, hρE, inv_div, div_le_iff₀ C.R_pos]
    have h1 := mul_le_mul_of_nonneg_right hbig C.R_pos.le
    have h2 : Real.sqrt (Lg n K) ≤ (K 0 + 1) * Real.sqrt (Lg n K) * C.R := by
      have : Real.sqrt (Lg n K) * 1 ≤ Real.sqrt (Lg n K) * (K 0 * C.R + C.R) := by
        apply mul_le_mul_of_nonneg_left _ hsq.le
        linarith [C.R_pos]
      nlinarith
    linarith
  have hxb : y + b⁻¹ • ξ ∈ Metric.ball y ρE := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hbpos.le]
    have : ‖ξ‖ < 1 := by simpa using hξ
    calc b⁻¹ * ‖ξ‖ < b⁻¹ * 1 := by gcongr
      _ ≤ ρE := by rw [mul_one]; exact hbρ
  have hball := euclid_ball_in_collar C hΛ (fun x hx v => g_upper C hC hx v) hy hρE0 hρ _ hxb
  have hdiff := t_diff_le C hC hy hρE0 hρ hxb
  have hdiff' : |C.t (y + b⁻¹ • ξ) - C.t y| ≤ (C.β m s y)⁻¹ := by
    refine hdiff.trans ?_
    rw [add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg hbpos.le]
    have : ‖ξ‖ < 1 := by simpa using hξ
    have h0 : b⁻¹ * ‖ξ‖ ≤ b⁻¹ := by nlinarith [inv_pos.mpr hbpos, norm_nonneg ξ]
    have h1 : Real.sqrt (Lg n K) * (b⁻¹ * ‖ξ‖) ≤ Real.sqrt (Lg n K) * b⁻¹ :=
      mul_le_mul_of_nonneg_left h0 hsq.le
    refine h1.trans (le_of_eq ?_)
    rw [hb, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsq.ne', one_mul]
  have hrc := BG.r_comparable C hm2 hs.1 (x := y) (x' := y + b⁻¹ • ξ) hdiff'
  have hinv := BG.beta_mul_invBeta C m hs.1 y
  have hbc := BG.beta_comparable C m (by omega) hs.1 (x := y) (x' := y + b⁻¹ • ξ) (by
    refine hdiff'.trans ?_
    have hI : BG.invBeta s (C.t y) = m / C.β m s y := by
      field_simp; linarith
    rw [hI]
    have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    rw [inv_eq_one_div, div_le_div_iff₀ hβ (by norm_num)]
    nlinarith)
  exact ⟨hball.1, hball.2.1, hrc.1, hrc.2, hbc.1⟩

end LocalCalderon.Thm21.Geom.Idx
