module

public import Proof.LocalCalderon.CollarD4BG
public import Proof.LocalCalderon.CollarD4Germ
import Mathlib

/-! # D4: local structure of `ℓ` near the diagonal (smoothness and jets) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric Filter
open scoped ContDiff ENNReal Topology
variable {n : ℕ}

/-- Smoothness and jet bounds for `ℓ` at points in the scaled regime. -/
theorem ell_jets_local (K : ℕ → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ Cj : ℕ → ℝ, ∀ C : Collar n, C.Bounded K → ∀ m : ℕ, m1 K ≤ m →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x y : E n, y ∈ C.Y → x ≠ y →
      C.β m s y * ‖x - y‖ < ε₀ →
        0 < C.ell m s (x, y) ∧ ContDiffAt ℝ ∞ (C.ell m s) (x, y) ∧
        ∀ j : ℕ, 1 ≤ j → ‖iteratedFDeriv ℝ j (C.ell m s) (x, y)‖ ≤
          Cj j * C.ell m s (x, y) ^ (1 - (j : ℤ)) * ((C.r m s y)⁻¹) ^ j := by
  obtain ⟨Λ, B, ρ, Cj, hΛ, hρ, hρ4, hsmall, hCj, H⟩ := short_pack (n := n) K
  have hκ : 0 < Real.sqrt (Lg n K) := Real.sqrt_pos.mpr (by linarith [one_le_Lg' (n := n) K])
  refine ⟨ρ / Real.sqrt (Lg n K), by positivity, Cj, ?_⟩
  intro C hC m hm s hs x y hy hne hsm
  obtain ⟨G, Hc⟩ := H C hC m hm s hs y hy
  have ha := G.a_pos
  have hb := G.b_pos
  set a := C.r m s y with ha_def
  set b := Real.sqrt (Lg n K) * C.β m s y with hb_def
  set ξ := b • (x - y) with hξ_def
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hξnorm : ‖ξ‖ = b * ‖x - y‖ := by rw [hξ_def, norm_smul, Real.norm_of_nonneg hb.le]
  have hξ0 : 0 < ‖ξ‖ := by rw [hξnorm]; exact mul_pos hb hxy
  have hξρ : ‖ξ‖ < ρ := by
    rw [hξnorm, hb_def, mul_assoc]
    rw [lt_div_iff₀ hκ] at hsm
    nlinarith
  obtain ⟨hloc, hsmooth, hJ, happ, -, -, -⟩ := Hc x hξ0 hξρ
  have hdklow := dk_lower hΛ hCj G hξρ happ
  have hab : 0 < a * b := mul_pos ha hb
  set dk := fun q : P n => cdist (scaledMetric (C.h m s 0) y a b) (Metric.ball 0 1) q.1 q.2
    with hdk_def
  have hdkpos : 0 < dk (ξ, 0) := by
    have : 0 < Real.sqrt Λ⁻¹ * ‖ξ‖ / 2 := by positivity
    linarith
  have hell_eq : C.ell m s (x, y) = (a * b)⁻¹ * dk (ξ, 0) := by
    rw [hloc]; unfold Collar.ell; field_simp
  have hellpos : 0 < C.ell m s (x, y) := by rw [hell_eq]; positivity
  have hx4 : ‖b • ((x, y).1 - y)‖ < 1 / 4 := by
    show ‖ξ‖ < 1 / 4
    linarith
  have hz1 : ‖b • ((x, y).2 - y)‖ < 1 := by simp
  have hshort : Real.sqrt Λ * ‖b • ((x, y).2 - y) - b • ((x, y).1 - y)‖ < Real.sqrt Λ⁻¹ / 4 := by
    have : ‖b • ((x, y).2 - y) - b • ((x, y).1 - y)‖ = ‖ξ‖ := by
      simp [hξ_def, norm_sub_rev]
    rw [this]
    calc Real.sqrt Λ * ‖ξ‖ ≤ Real.sqrt Λ * ρ := by gcongr
      _ < _ := hsmall
  have hgerm := scaled_cdist_ball_germ (C.h m s 0) y (a := a) (b := b) (ell := Λ⁻¹) (B := Λ)
    ha hb (inv_pos.mpr hΛ) hΛ.le (C.Ωc : Set (E n)) (x, y) G.sub G.cont
    (fun ξ hξ v => (G.ell ξ hξ v).1) (fun ξ hξ v => (G.ell ξ hξ v).2) hx4 hz1 hshort
  have hpt : (b • ((x, y).1 - y), b • ((x, y).2 - y)) = (ξ, 0) := by simp [hξ_def]
  refine ⟨hellpos, ?_, ?_⟩
  · refine smooth_of_scaled_germ (C.h m s 0) y ha hb (C.Ωc : Set (E n)) (x, y) hgerm ?_
    rw [hpt]; exact hsmooth
  · intro j hj
    set v0 : P n := (-(b • y), -(b • y)) with hv0
    have hL : ∀ q : P n, v0 + b • q = (b • (q.1 - y), b • (q.2 - y)) := by
      intro q
      ext1 <;> simp [hv0, smul_sub] <;> abel
    have hell_ev : C.ell m s =ᶠ[𝓝 (x, y)] fun q : P n => (a * b)⁻¹ • dk (v0 + b • q) := by
      filter_upwards [hgerm] with q hq
      rw [hL q]
      show cdist (C.h m s 0) C.Ωc q.1 q.2 = _
      have := hq
      rw [smul_eq_mul]
      change dk (b • (q.1 - y), b • (q.2 - y)) = (a * b) * cdist (C.h m s 0) C.Ωc q.1 q.2 at this
      rw [this]; field_simp
    have hptL : v0 + b • (x, y) = (ξ, 0) := by rw [hL]; simpa using hpt
    have hsmooth' : ContDiffAt ℝ ∞ dk (v0 + b • (x, y)) := by rw [hptL]; exact hsmooth
    have hcdj : ContDiffAt ℝ (j : ℕ∞ω) dk (v0 + b • (x, y)) :=
      hsmooth'.of_le (natCast_le_infty j)
    have hlin : ContDiffAt ℝ (j : ℕ∞ω) (fun q : P n => v0 + b • q) (x, y) :=
      (contDiff_const.add (contDiff_id.const_smul b)).contDiffAt
    have hcd : ContDiffAt ℝ (j : ℕ∞ω) (fun q : P n => dk (v0 + b • q)) (x, y) :=
      ContDiffAt.comp (g := dk) (f := fun q : P n => v0 + b • q) (x, y) hcdj hlin
    rw [iteratedFDeriv_congr_nhds hell_ev j, iteratedFDeriv_const_smul_apply' hcd, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hab.le)]
    have h1 := norm_iteratedFDeriv_affine_le' v0 hb.le j hcdj
    have h2 := hJ j hj
    rw [hptL] at h1
    have hjet : ‖iteratedFDeriv ℝ j (fun q : P n => dk (v0 + b • q)) (x, y)‖ ≤
        b ^ j * (Cj j * dk (ξ, 0) ^ (1 - (j : ℤ))) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    refine (mul_le_mul_of_nonneg_left hjet (inv_nonneg.mpr hab.le)).trans (le_of_eq ?_)
    have hD : dk (ξ, 0) = a * b * C.ell m s (x, y) := by rw [hell_eq]; field_simp
    rw [hD, zpow_sub₀ (by positivity), zpow_sub₀ hellpos.ne', zpow_one, zpow_one,
      zpow_natCast, zpow_natCast]
    field_simp
    rw [mul_pow, mul_pow, one_div, inv_pow]
    field_simp
    simp only [hb_def]
    ring

end LocalCalderon.Thm21.Geom.D4Local
