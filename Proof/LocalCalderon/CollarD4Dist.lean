module

public import Proof.LocalCalderon.CollarD4HLen
public import Proof.LocalCalderon.CollarD4Scale
public import Proof.LocalCalderon.CollarD4Jets
import Mathlib

/-! # D4 `short_dist`: `ℓ = (1 + o(1)) d_g / r(y)` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric MeasureTheory
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- Two-sided comparison of `r` along points whose `t` is within `11 z` of `t(y)`. -/
theorem r_two_sided (C : Collar n) {m : ℕ} (hm1 : 1 ≤ m) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {y : E n} (hy : y ∈ C.Y) {ε : ℝ} (hε : 0 < ε) (hε' : 11 * ε ≤ 1 / 2)
    (hscale : (m : ℝ) * C.z m s y ≤ ε * wS s (C.t y)) {x' : E n}
    (h : |C.t x' - C.t y| ≤ 11 * C.z m s y) :
    (1 - 11 * ε) * C.r m s y ≤ C.r m s x' ∧ C.r m s x' ≤ Real.exp (11 * ε) * C.r m s y := by
  have hs0 := hs.1
  set w := wS s (C.t y) with hw_def
  have hw : 0 < w := RadiusAux.wS_pos s _ hs0
  have hz0 : 0 ≤ C.z m s y := by
    unfold Collar.z; exact (Real.rpow_nonneg (BG.Collar_r_pos C hs0 y).le _)
  set z := C.z m s y with hz_def
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h11 : 11 * z ≤ w := by nlinarith
  have hlip : |wS s (C.t x') - w| ≤ 11 * z := by
    refine le_trans ?_ h
    rcases le_total (C.t y) (C.t x') with hle | hle
    · have h1 := BG.wS_mono hs0 hle
      have h2 := BG.wS_sub_le hs0 hle
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have h1 := BG.wS_mono hs0 hle
      have h2 := BG.wS_sub_le hs0 hle
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  rw [abs_le] at hlip
  have hwx : 0 ≤ wS s (C.t x') := (RadiusAux.wS_pos s _ hs0).le
  rw [BG.Collar_r_eq C hs0, BG.Collar_r_eq C hs0]
  have hu : 11 * z / w ≤ 1 := by rw [div_le_one hw]; exact h11
  have hmu : (m : ℝ) * (11 * z / w) ≤ 11 * ε := by
    rw [← mul_div_assoc, div_le_iff₀ hw]; nlinarith
  constructor
  · have h1 : (w - 11 * z) ^ m ≤ wS s (C.t x') ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith) m
    have h2 : (w - 11 * z) ^ m = w ^ m * (1 + (-(11 * z / w))) ^ m := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have h3 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(11 * z / w) by linarith) m
    have h4 : 0 ≤ w ^ m := by positivity
    calc (1 - 11 * ε) * w ^ m ≤ w ^ m * (1 + (m : ℝ) * (-(11 * z / w))) := by nlinarith
      _ ≤ w ^ m * (1 + (-(11 * z / w))) ^ m := mul_le_mul_of_nonneg_left h3 h4
      _ = (w - 11 * z) ^ m := h2.symm
      _ ≤ _ := h1
  · have h1 : wS s (C.t x') ^ m ≤ (w + 11 * z) ^ m :=
      pow_le_pow_left₀ hwx (by linarith) m
    have h2 : (w + 11 * z) ^ m = w ^ m * (1 + 11 * z / w) ^ m := by
      rw [← mul_pow]; congr 1; field_simp
    have h3 : (1 + 11 * z / w) ^ m ≤ Real.exp (11 * ε) := by
      calc (1 + 11 * z / w) ^ m ≤ (Real.exp (11 * z / w)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (11 * z / w)]) m
        _ = Real.exp (m * (11 * z / w)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp (11 * ε) := Real.exp_le_exp.mpr hmu
    calc wS s (C.t x') ^ m ≤ (w + 11 * z) ^ m := h1
      _ = w ^ m * (1 + 11 * z / w) ^ m := h2
      _ ≤ w ^ m * Real.exp (11 * ε) := by gcongr
      _ = _ := by ring


set_option maxHeartbeats 1600000 in
theorem short_dist_local (K : ℕ → ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ x y : E n, y ∈ C.Y → x ≠ y → C.ed x y ≤ ENNReal.ofReal (10 * C.z m s y) →
        |C.ell m s (x, y) - C.d x y / C.r m s y| ≤ η * (C.d x y / C.r m s y) := by
  set Λ : ℝ := Lg n K with hΛ_def
  have hΛ1 : 1 ≤ Λ := one_le_Lg' K
  have hsΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr (by linarith)
  set ag : ℝ := (K 0)⁻¹ * Real.exp (-2 * K 0 ^ 2) with hag_def
  set q : ℝ := (Real.sqrt ag)⁻¹ with hq_def
  have hq0 : 0 ≤ q := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set Q : ℝ := 22 * (|K 0| + 1) * Real.sqrt Λ * (q + 1) with hQ_def
  have hQ : 0 < Q := by positivity
  set ε : ℝ := min (η / 22) (min (1 / 22) (1 / Q)) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hε1 : ε ≤ η / 22 := min_le_left _ _
  have hε2 : ε ≤ 1 / 22 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ 1 / Q := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m₀, hm36, hscale⟩ := scale_small ε hε
  refine ⟨m₀, fun m hm s hs C hC x y hy hne hed => ?_⟩
  have hK := K0_pos C hC
  have hag : 0 < ag := by positivity
  have hs0 := hs.1
  have hm1 : 1 ≤ m := by omega
  have hty : C.t y ≤ 1 / 16 := t_le_of_mem_Y C hy
  set w := wS s (C.t y) with hw_def
  have hw : 0 < w := RadiusAux.wS_pos s _ hs0
  have hwW : w ≤ BG.W0 := BG.wS_le_W0 hs0 hs.2 hty
  have hry : C.r m s y = w ^ m := BG.Collar_r_eq C hs0 y
  have hzdef : C.z m s y = (w ^ m) ^ (1 / 18 : ℝ) := by simp [Collar.z, hry]
  have hsc : (m : ℝ) * C.z m s y ≤ ε * w := by rw [hzdef]; exact hscale m hm w hw hwW
  have hz0 : 0 < C.z m s y := by
    unfold Collar.z; exact Real.rpow_pos_of_pos (BG.Collar_r_pos C hs0 y) _
  set z := C.z m s y with hz_def
  set a := C.r m s y with ha_def
  have ha : 0 < a := BG.Collar_r_pos C hs0 y
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hzε : z ≤ ε := by
    have : z ≤ (m : ℝ) * z := by nlinarith
    have hw1 : w ≤ 1 := hwW.trans BG.W0_lt_one.le
    nlinarith
  have hε11 : 11 * ε ≤ 1 / 2 := by linarith
  have hμ : 0 < 1 - 11 * ε := by linarith
  -- finiteness of `d`
  have hfin : C.ed x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hed
  set d := C.d x y with hd_def
  have hdcast : C.ed x y = ENNReal.ofReal d := by
    exact (ENNReal.ofReal_toReal hfin).symm
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hd10 : d ≤ 10 * z := by
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) hed
    exact this
  -- Euclidean room around `y`
  set ρE : ℝ := C.R / Real.sqrt Λ with hρE_def
  have hρE0 : 0 < ρE := div_pos C.R_pos hsΛ
  have hρ : Real.sqrt Λ * ρE < 2 * C.R := by
    rw [hρE_def, mul_div_cancel₀ _ hsΛ.ne']; linarith [C.R_pos]
  have hupΩ : ∀ x ∈ (C.Ω : Set (E n)), ∀ v : E n, gIn C.g x v v ≤ Λ * ‖v‖ ^ 2 :=
    fun x hx v => g_upper C hC hx v
  have hball := euclid_ball_in_collar C (by linarith : 0 < Λ) hupΩ hy hρE0 hρ
  have hroom : 11 * z * q < ρE := by
    have hR : (K 0)⁻¹ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
    have hKR : 1 ≤ K 0 * C.R := by
      have := mul_le_mul_of_nonneg_left hR hK.le
      rwa [mul_inv_cancel₀ hK.ne'] at this
    have hKabs : K 0 ≤ |K 0| + 1 := by linarith [le_abs_self (K 0)]
    have h1 : 1 ≤ ρE * ((|K 0| + 1) * Real.sqrt Λ) := by
      have : ρE * ((|K 0| + 1) * Real.sqrt Λ) = C.R * (|K 0| + 1) := by
        rw [hρE_def]; field_simp
      rw [this]; nlinarith [C.R_pos]
    have h2 : z ≤ 1 / Q := hzε.trans hε3
    have h3 : 11 * z * q * ((|K 0| + 1) * Real.sqrt Λ) < 1 := by
      have : z * Q ≤ 1 := by rwa [le_div_iff₀ hQ] at h2
      rw [hQ_def] at this
      nlinarith [mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg (K 0)) one_pos) hsΛ,
        mul_nonneg hz0.le hq0]
    nlinarith [mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg (K 0)) one_pos) hsΛ]
  -- curves of short `g`-length stay in the collar
  have hstay : ∀ c ∈ Adm (C.Ω : Set (E n)) x y, curveLen C.g c ≤ 11 * z →
      c ∈ Adm (C.Ωc : Set (E n)) x y := by
    intro c hc hL
    refine ⟨hc.1, hc.2.1, hc.2.2.1, fun u hu => ?_⟩
    have h1 := euclid_along C hag (fun x hx v => (collar_metric_elliptic K hK C hC hx v).1) hc hu
    have h2 := (tail_le_len C hc hu).trans hL
    have hsag : 0 < Real.sqrt ag := Real.sqrt_pos.mpr hag
    have h3 : ‖c u - y‖ ≤ 11 * z * q := by
      rw [hq_def, ← div_eq_mul_inv, le_div_iff₀ hsag]; nlinarith
    exact (hball (c u) (by rw [mem_ball, dist_eq_norm]; exact h3.trans_lt hroom)).1
  have hrr : ∀ x', |C.t x' - C.t y| ≤ 11 * z →
      (1 - 11 * ε) * a ≤ C.r m s x' ∧ C.r m s x' ≤ Real.exp (11 * ε) * a :=
    fun x' h => r_two_sided C hm1 hs hy hε hε11 hsc h
  have hμ1 : 0 < 1 - 11 * ε := hμ
  have hμ2 : 0 < Real.exp (11 * ε) := Real.exp_pos _
  have hcnn : ∀ c : ℝ → E n, 0 ≤ curveLen C.g c := fun c => by
    rw [curveLen_eq_Fg]; exact intervalIntegral.integral_nonneg zero_le_one (fun u _ => Fg_nonneg C c u)
  -- upper bound
  have hup1 : ∀ δ : ℝ, 0 < δ → δ ≤ z →
      cedist (C.h m s 0) (C.Ωc : Set (E n)) x y ≤ ENNReal.ofReal ((d + δ) / ((1 - 11 * ε) * a)) := by
    intro δ hδ hδz
    have hlt : C.ed x y < ENNReal.ofReal (d + δ) := by
      rw [hdcast]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    have hlt' := hlt
    unfold Collar.ed cedist at hlt'
    simp only [iInf_lt_iff] at hlt'
    obtain ⟨c, hc, hclt⟩ := hlt'
    have hcl : curveLen C.g c < d + δ := by
      have := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).1 hclt
      exact this
    have hcl11 : curveLen C.g c ≤ 11 * z := by linarith
    have hcc := hstay c hc hcl11
    have hbound := h_len_upper C hs0 hcc (L := d + δ) hμ1 hcl.le
      (fun x' h' => (hrr x' (h'.trans (by linarith))).1)
    exact (iInf₂_le c hcc).trans (ENNReal.ofReal_le_ofReal hbound)
  have hEfin : cedist (C.h m s 0) (C.Ωc : Set (E n)) x y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hup1 z hz0 le_rfl)
  have hell_def : C.ell m s (x, y) = (cedist (C.h m s 0) (C.Ωc : Set (E n)) x y).toReal := rfl
  have hupper : C.ell m s (x, y) ≤ d / ((1 - 11 * ε) * a) := by
    by_contra hcon
    rw [not_le] at hcon
    set T := d / ((1 - 11 * ε) * a) with hT
    set δ := min z ((C.ell m s (x, y) - T) * ((1 - 11 * ε) * a) / 2) with hδ
    have hpos : 0 < (C.ell m s (x, y) - T) * ((1 - 11 * ε) * a) / 2 := by
      have : 0 < C.ell m s (x, y) - T := by linarith
      positivity
    have hδ0 : 0 < δ := lt_min hz0 hpos
    have h1 := hup1 δ hδ0 (min_le_left _ _)
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by positivity), ← hell_def] at h2
    have h3 : (d + δ) / ((1 - 11 * ε) * a) = T + δ / ((1 - 11 * ε) * a) := by
      rw [hT]; field_simp
    have h4 : δ / ((1 - 11 * ε) * a) ≤ (C.ell m s (x, y) - T) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have := min_le_right z ((C.ell m s (x, y) - T) * ((1 - 11 * ε) * a) / 2)
      linarith
    linarith
  -- lower bound
  have hlower : d / (Real.exp (11 * ε) * a) ≤ C.ell m s (x, y) := by
    rw [hell_def]
    have hle : ENNReal.ofReal (d / (Real.exp (11 * ε) * a)) ≤
        cedist (C.h m s 0) (C.Ωc : Set (E n)) x y := by
      unfold cedist
      refine le_iInf₂ (fun c hc => ?_)
      have hcΩ : c ∈ Adm (C.Ω : Set (E n)) x y :=
        ⟨hc.1, hc.2.1, hc.2.2.1, fun v hv => C.Ωc_sub (hc.2.2.2 v hv)⟩
      have hdc : d ≤ curveLen C.g c := by
        have h1 : C.ed x y ≤ ENNReal.ofReal (curveLen C.g c) := iInf₂_le c hcΩ
        rw [hdcast] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (hcnn c)).1 h1
      have := h_len_lower C hs0 hc hd0 hdc hμ2
        (fun x' h' => (hrr x' (h'.trans (by linarith))).2)
      exact ENNReal.ofReal_le_ofReal this
    exact (ENNReal.ofReal_le_iff_le_toReal hEfin).1 hle
  -- conclude
  have hD : 0 ≤ d / a := by positivity
  have hu : 11 * ε ≤ η / 2 := by linarith
  rw [abs_le]
  constructor
  · have h1 : d / (Real.exp (11 * ε) * a) = d / a * Real.exp (-(11 * ε)) := by
      rw [Real.exp_neg]; field_simp
    have h2 := Real.add_one_le_exp (-(11 * ε))
    rw [h1] at hlower
    have h5 : d / a * (1 - 11 * ε) ≤ d / a * Real.exp (-(11 * ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) hD
    have h6 : d / a * (11 * ε) ≤ d / a * (η / 2) := mul_le_mul_of_nonneg_left hu hD
    have h7 : d / a * (η / 2) ≤ η * (d / a) := by nlinarith [mul_nonneg hD hη.le]
    nlinarith
  · have h1 : d / ((1 - 11 * ε) * a) = d / a / (1 - 11 * ε) := by field_simp
    rw [h1] at hupper
    have h3 : d / a / (1 - 11 * ε) ≤ d / a * (1 + 22 * ε) := by
      rw [div_le_iff₀ hμ1]
      have h8 : 0 ≤ 22 * ε * (1 / 2 - 11 * ε) * 2 := by
        have : 0 ≤ 1 / 2 - 11 * ε := by linarith
        positivity
      have h9 := mul_nonneg hD h8
      have h10 : d / a ≤ d / a * ((1 + 22 * ε) * (1 - 11 * ε)) := by nlinarith
      linarith [mul_assoc (d / a) (1 + 22 * ε) (1 - 11 * ε)]
    have h11 : d / a * (22 * ε) ≤ d / a * η := mul_le_mul_of_nonneg_left (by linarith) hD
    nlinarith

end LocalCalderon.Thm21.Geom.D4Local
