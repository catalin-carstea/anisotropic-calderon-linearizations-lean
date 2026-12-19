module

public import Proof.LocalCalderon.CollarD4XCore
public import Proof.LocalCalderon.CollarD4XShoot
public import Proof.LocalCalderon.CollarD4XFrame
import Proof.LocalCalderon.CollarD4Local
import Mathlib

/-! # (G4) Uniform normal radius for the collar cores -/

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Filter Construct
open scoped Topology
variable {n : ℕ}

theorem isGeod_of_eventuallyEq {g : MetricField n} {c d : ℝ → E n} (hd : IsGeod g d)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c =ᶠ[𝓝 t] d) : IsGeod g c := by
  intro t ht
  obtain ⟨h1, h2⟩ := hd t ht
  have e := h t ht
  refine ⟨h1.congr_of_eventuallyEq e, ?_⟩
  rw [e.deriv.deriv_eq, e.deriv_eq, e.eq_of_nhds]
  exact h2

theorem coreK_eq_scaled (c : Core n) (y : E n) {l : ℝ} :
    coreK c y l = D4Local.scaledMetric c.g y 1 l⁻¹ := by
  funext ξ
  simp [coreK, D4Local.scaledMetric]

theorem isRescale_coreK (c : Core n) (y : E n) {l : ℝ} (hl : l ≠ 0) :
    IsRescale c.g (coreK c y l) y 1 l⁻¹ := by
  intro x
  simp only [one_pow, inv_one, one_smul, coreK, aff, smul_smul, mul_inv_cancel₀ hl]
  congr 1
  abel

theorem gNorm_coreK_smul (c : Core n) (y : E n) (l : ℝ) (hl : 0 < l) (v : E n) :
    gNorm (coreK c y l) 0 (l⁻¹ • v) = l⁻¹ * gNorm c.g y v := by
  have hk0 : coreK c y l 0 = c.g y := by simp [coreK]
  unfold gNorm
  rw [D4Local.gIn_smul_vectors]
  have : gIn (coreK c y l) 0 v v = gIn c.g y v v := by simp only [gIn, gInner, hk0]
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hl).le]

end LocalCalderon.Thm21.Geom.D4X

namespace LocalCalderon.Thm21.Geom.Construct
open LocalCalderon.Thm21 Set Filter Metric
open scoped Topology ENNReal ContDiff
variable {n : ℕ}

/-- (G4) Uniform normal radius: depends on `K, δ` only. -/
theorem normal_radius (K : ℕ → ℝ) (hK0 : 0 < K 0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R₄ > (0 : ℝ), ∀ c : Core n, c.Bd K → c.Marg δ → ∀ R : ℝ, 0 < R → R ≤ R₄ →
      ∀ y ∈ c.Y, ∃ ex : E n → E n, NormalBall c.g c.Ω y ex (2 * R) := by
  obtain ⟨Λ, hΛ, B, hcore⟩ := D4X.core_bounds (n := n) K hK0
  obtain ⟨δ₀, hδ₀, r, hr, RT, hRT, hshoot⟩ := D4X.uniform_normal_shooting (n := n) Λ B hΛ
  set l : ℝ := min δ 1 / 2 with hl_def
  have hl : 0 < l := by positivity
  have hl1 : l ≤ 1 := by have := min_le_right δ 1; linarith
  have hlδ : l < δ := by have := min_le_left δ 1; linarith
  set sΛ := Real.sqrt Λ with hsΛ_def
  have hsΛ : 0 < sΛ := Real.sqrt_pos.mpr hΛ
  have hss : sΛ * sΛ = Λ := Real.mul_self_sqrt hΛ.le
  have hsi : Real.sqrt Λ⁻¹ = sΛ⁻¹ := Real.sqrt_inv Λ
  set m : ℝ := min (min (δ₀ / (8 * sΛ)) RT) (min (sΛ⁻¹ / (8 * Λ + 8)) (r / sΛ)) with hm_def
  have hm : 0 < m := lt_min (lt_min (by positivity) hRT) (lt_min (by positivity) (by positivity))
  have hm1 : m ≤ δ₀ / (8 * sΛ) := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ RT := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ sΛ⁻¹ / (8 * Λ + 8) := (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : m ≤ r / sΛ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨l * m / 2, by positivity, ?_⟩
  intro c hc hmarg R hR hR₄ y hy
  have hsub : ball y l ⊆ (c.Ω : Set (E n)) := by
    intro x hx
    apply c.Ωc_sub
    apply hmarg.1
    rw [Metric.mem_thickening_iff]
    exact ⟨y, hy, (mem_ball.mp hx).trans hlδ⟩
  obtain ⟨hlowΩ, hks, hksymm, hkell, hkjet⟩ := hcore c hc y l hl hl1 hsub
  set k := D4X.coreK c y l with hk_def
  obtain ⟨γ, hγs, hinj, hγ0, hhom, hray, hdist, hsurj⟩ := hshoot k hks hksymm hkell hkjet
  set ρ := 2 * R with hρ_def
  have hρ : 0 < ρ := by positivity
  have hρm : ρ ≤ l * m := by linarith
  have hlρ : l⁻¹ * ρ ≤ m := (inv_mul_le_iff₀ hl).mpr hρm
  have hyΩ : y ∈ (c.Ω : Set (E n)) := hsub (mem_ball_self hl)
  have hgIn0 : ∀ v : E n, 0 ≤ gIn c.g y v v := fun v =>
    le_trans (by positivity) (hlowΩ y hyΩ v)
  have hsmall4 : sΛ⁻¹ / (8 * Λ + 8) ≤ sΛ⁻¹ / 4 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  -- the affine change of coordinates
  let Ωk : Set (E n) := {ξ | y + l⁻¹⁻¹ • ξ ∈ (c.Ω : Set (E n))}
  have hballk : ball (0 : E n) 1 ⊆ Ωk := fun ξ hξ => by
    simp only [Ωk, mem_ofPred_eq, inv_inv]; exact D4X.core_mem hl hsub hξ
  have hkcont : ∀ i j, ContinuousOn (fun ξ => k ξ i j) Ωk := by
    intro i j
    have h := (Core.g_continuousOn c i j).comp
      ((by fun_prop : Continuous fun ξ : E n => y + l⁻¹⁻¹ • ξ).continuousOn
        (s := Ωk)) (fun ξ hξ => hξ)
    refine h.congr fun ξ _ => ?_
    simp [k, D4X.coreK]
  have hscale : ∀ x : E n, cedist k Ωk 0 (l⁻¹ • (x - y)) =
      ENNReal.ofReal l⁻¹ * cedist c.g c.Ω y x := by
    intro x
    have h := D4Local.scaled_cedist c.g y one_pos (inv_pos.mpr hl) c.Ω y x
    rw [← D4X.coreK_eq_scaled, sub_self, smul_zero, one_mul] at h
    exact h
  have hdistK : ∀ w ∈ ball (0 : E n) (1 / 4), gNorm k 0 (δ₀ • w) < RT →
      gNorm k 0 (δ₀ • w) < sΛ⁻¹ / 4 →
      cedist k Ωk 0 (γ ((0, w), 1)) = ENNReal.ofReal (gNorm k 0 (δ₀ • w)) := by
    intro w hw hRw hsw
    have hd := hdist w hw hRw
    rw [D4Local.cedist_ball_eq k (inv_pos.mpr hΛ) hballk hkcont (fun ξ hξ v => (hkell ξ hξ v).1)
      (by simp) ?_, hd]
    rw [hd, hsi]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsw
  have hlinv : ENNReal.ofReal l⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hl)).ne'
  have hδw : ∀ v : E n, δ₀ • ((l * δ₀)⁻¹ • v) = l⁻¹ • v := by
    intro v
    rw [smul_smul]
    congr 1
    field_simp
  -- the ball of initial vectors
  have hB : ∀ v : E n, gIn c.g y v v < ρ ^ 2 →
      ‖(l * δ₀)⁻¹ • v‖ < 1 / 8 ∧ gNorm c.g y v < ρ := by
    intro v hv
    have hg : gNorm c.g y v < ρ := by
      unfold gNorm
      calc Real.sqrt (gIn c.g y v v) < Real.sqrt (ρ ^ 2) :=
            Real.sqrt_lt_sqrt (hgIn0 v) hv
        _ = ρ := Real.sqrt_sq hρ.le
    refine ⟨?_, hg⟩
    have hlo : Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn c.g y v v := hlowΩ y hyΩ v
    have hv2 : ‖v‖ ^ 2 < (sΛ * ρ) ^ 2 := by
      have h1 : Λ⁻¹ * ‖v‖ ^ 2 < ρ ^ 2 := hlo.trans_lt hv
      rw [mul_pow, sq sΛ, hss]
      rw [inv_mul_lt_iff₀ hΛ] at h1
      exact h1
    have hv1 : ‖v‖ < sΛ * ρ := abs_lt_of_sq_lt_sq' hv2 (by positivity) |>.2
    have hv3 : sΛ * ρ ≤ l * δ₀ / 8 := by
      calc sΛ * ρ ≤ sΛ * (l * m) := mul_le_mul_of_nonneg_left hρm hsΛ.le
        _ ≤ sΛ * (l * (δ₀ / (8 * sΛ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm1 hl.le) hsΛ.le
        _ = l * δ₀ / 8 := by field_simp
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
    linarith
  let ex : E n → E n := fun v => y + l • γ ((0, (l * δ₀)⁻¹ • v), 1)
  refine ⟨ex, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    have : ContDiff ℝ ∞ ex :=
      contDiff_const.add ((hγs.comp
        (by fun_prop : ContDiff ℝ ∞ fun v : E n => (((0 : E n), (l * δ₀)⁻¹ • v), (1 : ℝ)))).const_smul l)
    exact this.contDiffOn
  · -- the centre
    simp [ex, hγ0]
  · -- injectivity
    intro v hv v' hv' hvv
    have h1 : γ ((0, (l * δ₀)⁻¹ • v), 1) = γ ((0, (l * δ₀)⁻¹ • v'), 1) :=
      smul_right_injective (E n) hl.ne' (add_left_cancel hvv)
    have hw := (hB v hv).1
    have hw' := (hB v' hv').1
    have h2 := hinj (mem_ball_zero_iff.mpr (hw.trans (by norm_num)))
      (mem_ball_zero_iff.mpr (hw'.trans (by norm_num))) h1
    exact smul_right_injective (E n) (inv_ne_zero (by positivity)) h2
  · -- the rays
    intro v hv
    set w := (l * δ₀)⁻¹ • v with hw_def
    have hw8 : w ∈ ball (0 : E n) (1 / 8) := mem_ball_zero_iff.mpr (hB v hv).1
    have hw4 : w ∈ ball (0 : E n) (1 / 4) := ball_subset_ball (by norm_num) hw8
    obtain ⟨hgeo, -, -, hstay⟩ := hray w hw4
    have hstay1 : ∀ t ∈ Icc (0 : ℝ) 1, γ ((0, w), t) ∈ ball (0 : E n) 1 := fun t ht =>
      ball_subset_ball (by norm_num) (hstay t ht)
    have hSE : SmoothElliptic (ball (0 : E n) 1) k :=
      ⟨hks, fun ξ hξ => BG.metric_posDef_of_elliptic k ξ Λ⁻¹ (inv_pos.mpr hΛ) (hksymm ξ hξ)
        (fun u => (hkell ξ hξ u).1)⟩
    have hfr := (D4X.frame_of_rescale one_pos (inv_pos.mpr hl)
      (D4X.isRescale_coreK c y hl.ne') hSE hgeo hstay1).1
    simp only [inv_inv] at hfr
    have heq : ∀ t ∈ Ioo (-1 : ℝ) 2, ex (t • v) = y + l • γ ((0, w), t) := by
      intro t ht
      simp only [ex]
      rw [smul_comm, ← hhom w hw8 t ht]
    refine ⟨D4X.isGeod_of_eventuallyEq hfr fun t ht => ?_, fun t ht => ?_⟩
    · filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < t by linarith [ht.1])
        (show t < 2 by linarith [ht.2])] with s hs
      exact heq s hs
    · rw [heq t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      exact D4X.core_mem hl hsub (hstay1 t ht)
  · -- distances
    intro v hv
    set w := (l * δ₀)⁻¹ • v with hw_def
    obtain ⟨hw1, hg⟩ := hB v hv
    have hw4 : w ∈ ball (0 : E n) (1 / 4) := mem_ball_zero_iff.mpr (hw1.trans (by norm_num))
    have hN : gNorm k 0 (δ₀ • w) = l⁻¹ * gNorm c.g y v := by
      rw [hδw]; exact D4X.gNorm_coreK_smul c y l hl v
    have hlt : gNorm k 0 (δ₀ • w) < m := by
      rw [hN]
      exact (mul_lt_mul_of_pos_left hg (inv_pos.mpr hl)).trans_le hlρ
    have hK := hdistK w hw4 (hlt.trans_le hm2) (hlt.trans_le (hm3.trans hsmall4))
    have hS := hscale (ex v)
    have hxv : l⁻¹ • (ex v - y) = γ ((0, w), 1) := by
      show l⁻¹ • ((y + l • γ ((0, w), 1)) - y) = _
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [hxv, hK, hN, ENNReal.ofReal_mul (inv_pos.mpr hl).le] at hS
    exact ((ENNReal.mul_right_inj hlinv ENNReal.ofReal_ne_top).mp hS).symm
  · -- every point at distance `< 2R` is reached
    intro x hx
    have hd := cedist_lt_dist (inv_pos.mpr hΛ) (Core.g_continuousOn c) hlowΩ hx
    rw [hsi, div_inv_eq_mul] at hd
    set ξ := l⁻¹ • (x - y) with hξ_def
    have hξn : ‖ξ‖ < l⁻¹ * (ρ * sΛ) := by
      rw [hξ_def, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le, ← dist_eq_norm,
        dist_comm]
      exact mul_lt_mul_of_pos_left hd (inv_pos.mpr hl)
    have hξr : ‖ξ‖ < r := by
      refine hξn.trans_le ?_
      calc l⁻¹ * (ρ * sΛ) = (l⁻¹ * ρ) * sΛ := by ring
        _ ≤ (r / sΛ) * sΛ := mul_le_mul_of_nonneg_right (hlρ.trans hm4) hsΛ.le
        _ = r := by field_simp
    obtain ⟨w, hw4, hRw, hbd, hend⟩ := hsurj ξ (mem_ball_zero_iff.mpr hξr)
    have hsw : gNorm k 0 (δ₀ • w) < sΛ⁻¹ / 4 := by
      refine hbd.trans_lt ?_
      calc 2 * sΛ * ‖ξ‖ < 2 * sΛ * (l⁻¹ * (ρ * sΛ)) :=
            mul_lt_mul_of_pos_left hξn (by positivity)
        _ = 2 * Λ * (l⁻¹ * ρ) := by rw [← hss]; ring
        _ ≤ 2 * Λ * (sΛ⁻¹ / (8 * Λ + 8)) :=
            mul_le_mul_of_nonneg_left (hlρ.trans hm3) (by positivity)
        _ ≤ sΛ⁻¹ / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            have : 0 < sΛ⁻¹ := by positivity
            nlinarith
    have hK := hdistK w hw4 hRw hsw
    rw [hend, hscale x] at hK
    have hlt : ENNReal.ofReal (gNorm k 0 (δ₀ • w)) < ENNReal.ofReal (l⁻¹ * ρ) := by
      rw [← hK, ENNReal.ofReal_mul (inv_pos.mpr hl).le]
      exact ENNReal.mul_lt_mul_right hlinv ENNReal.ofReal_ne_top hx
    have hlt' := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    set v := (l * δ₀) • w with hv_def
    have hwv : (l * δ₀)⁻¹ • v = w := by
      rw [hv_def, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hN : gNorm k 0 (δ₀ • w) = l⁻¹ * gNorm c.g y v := by
      rw [← hwv, hδw]; exact D4X.gNorm_coreK_smul c y l hl v
    rw [hN] at hlt'
    have hgv : gNorm c.g y v < ρ := lt_of_mul_lt_mul_left hlt' (inv_pos.mpr hl).le
    refine ⟨v, ?_, ?_⟩
    · show gIn c.g y v v < ρ ^ 2
      have h1 : gIn c.g y v v = gNorm c.g y v ^ 2 := (Real.sq_sqrt (hgIn0 v)).symm
      rw [h1]
      exact pow_lt_pow_left₀ hgv (Real.sqrt_nonneg _) (by norm_num)
    · simp only [ex, hwv, hend, hξ_def, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
      abel

end LocalCalderon.Thm21.Geom.Construct
