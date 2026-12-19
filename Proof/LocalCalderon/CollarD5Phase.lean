module

public import Proof.LocalCalderon.CollarCurvMetricEnt
public import Proof.LocalCalderon.CollarD4IdxColl
import Proof.LocalCalderon.CollarD4IdxCurv
import Proof.LocalCalderon.CollarD4HLen
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD4Euclid
import Proof.LocalCalderon.CollarD4IdxShoot
import Proof.LocalCalderon.CollarD4XFrame
import Mathlib

/-! Order of the moving distance levels. The level-set sweep uses the same
phase-sign condition as `ProductPhaseSweep.lean` in the earlier one-patch
formalization. For the present rescaled metric, it comes from comparing
the lengths of curves as the radius profile changes. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory
open scoped ContDiff
open LocalCalderon.Thm21 D4X D4Local

variable {n : ℕ}

/-- Increasing the positive regularization parameter strictly enlarges each
positive-power radius. -/
theorem radius_param_lt (C : Collar n) {m : ℕ} (hm : m ≠ 0) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (x : E n) :
    C.r m s x < C.r m t x := by
  have ht := hs.trans hst
  have hlt := RadiusAux.strictMonoOn_wS_delta (C.t x) hs ht hst
  have hp := RadiusAux.wS_pos s (C.t x) hs
  simp only [Collar.r, rS, hs.ne', ht.ne', ite_false]
  exact pow_lt_pow_left₀ hlt hp.le hm

theorem gNorm_rescaled_radius (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (x v : E n) :
    gNorm (C.h m s 0) x v = (C.r m s x)⁻¹ * gNorm C.g x v := by
  unfold gNorm
  rw [Idx.gIn_h_eq, ← inv_pow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_pos.mpr (D1.cc_r_pos C m hs x)).le]

/-- Comparing the same positive-length curve in the two conformal metrics
gives strict decrease without differentiating the minimizing geodesic in the
radius parameter. -/
theorem curveLen_radius_lt (C : Collar n) {m : ℕ} (hm : m ≠ 0) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) {c : ℝ → E n}
    (hc : ContDiff ℝ 1 c) (hmem : ∀ q ∈ Icc (0 : ℝ) 1, c q ∈ C.Ωc)
    (hpos : 0 < curveLen (C.h m s 0) c) :
    curveLen (C.h m t 0) c < curveLen (C.h m s 0) c := by
  let f := fun q => gNorm (C.h m t 0) (c q) (deriv c q)
  let g := fun q => gNorm (C.h m s 0) (c q) (deriv c q)
  have ht : 0 < t := hs.trans hst
  have hcont {σ : ℝ} (hσ : 0 < σ) :
      ∀ i j, ContinuousOn (fun x => C.h m σ 0 x i j) C.Ωc := by
    intro i j x hx
    exact ((Idx.h_contDiffAt C m hσ hx i j).continuousAt).continuousWithinAt
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) := Construct.curve_gNorm_continuousOn (hcont ht) hc hmem
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := Construct.curve_gNorm_continuousOn (hcont hs) hc hmem
  have hle (q : ℝ) : f q ≤ g q := by
    dsimp [f, g]
    rw [gNorm_rescaled_radius C m ht, gNorm_rescaled_radius C m hs]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (D1.cc_r_pos C m hs (c q)) (radius_param_lt C hm hs hst (c q)).le)
      (Real.sqrt_nonneg _)
  have hq : ∃ q ∈ Icc (0 : ℝ) 1, 0 < g q := by
    by_contra! h
    have hzero (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : g q = 0 :=
      le_antisymm (h q hq) (Real.sqrt_nonneg _)
    have hw : curveLen (C.h m s 0) c = 0 := by
      unfold curveLen
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun q hq => ?_)]
      · simp
      · rw [uIcc_of_le zero_le_one] at hq
        exact hzero q hq
    exact hpos.ne' hw
  obtain ⟨q, hq, hqpos⟩ := hq
  have hgl : 0 < gNorm C.g (c q) (deriv c q) := by
    dsimp [g] at hqpos
    rw [gNorm_rescaled_radius C m hs] at hqpos
    exact pos_of_mul_pos_right hqpos (inv_pos.mpr (D1.cc_r_pos C m hs _)).le
  have hlt : f q < g q := by
    dsimp [f, g]
    rw [gNorm_rescaled_radius C m ht, gNorm_rescaled_radius C m hs]
    exact mul_lt_mul_of_pos_right
      (inv_strictAnti₀ (D1.cc_r_pos C m hs (c q)) (radius_param_lt C hm hs hst (c q))) hgl
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hf hg (fun q _ => hle q) ⟨q, hq, hlt⟩

/-- A minimizing admissible curve at the smaller radius parameter furnishes
a strict comparison of the distances at the two parameters. -/
theorem distance_radius_lt_of_minimizer (C : Collar n) {m : ℕ} (hm : m ≠ 0)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) {p : P n} {c : ℝ → E n}
    (hc : c ∈ Adm C.Ωc p.2 p.1) (hlen : curveLen (C.h m s 0) c = C.ell m s p)
    (hpos : 0 < C.ell m s p) :
    C.ell m t p < C.ell m s p := by
  have hn : 0 ≤ curveLen (C.h m t 0) c := by
    unfold curveLen
    exact intervalIntegral.integral_nonneg zero_le_one fun q _ => Real.sqrt_nonneg _
  have hle : cedist (C.h m t 0) C.Ωc p.2 p.1 ≤ ENNReal.ofReal (curveLen (C.h m t 0) c) :=
    (iInf_le _ c).trans (iInf_le _ hc)
  have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal hn] at hbound
  change cdist (C.h m t 0) C.Ωc p.2 p.1 ≤ _ at hbound
  rw [D4Local.cdist_comm'] at hbound
  exact hbound.trans_lt (hlen ▸ curveLen_radius_lt C hm hs hst hc.1 hc.2.2.2
    (hlen.symm ▸ hpos))

/-- Short minimizing geodesics may be taken globally smooth as functions
of the curve parameter, so they are admissible in the distance infimum. -/
theorem exists_minimizing_adm_near_in_band (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, ∃ c ∈ Adm C.Ωc p.2 p.1,
        IsGeod (C.h m s 0) c ∧ curveLen (C.h m s 0) c = C.ell m s p ∧
          0 < C.ell m s p ∧ (∀ U : E n, ∃ Z, IsPar (C.h m s 0) c Z ∧ Z 1 = U) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, C.t (c t) ∈ Icc (-2) 2) := by
  obtain ⟨Λ, B, ρ, Cj, mp, hΛ, _, _, hpack⟩ := near_pack (n := n) K
  obtain ⟨δ, _, r, hr, hshoot⟩ := Idx.shoot_data (n := n) Λ B hΛ
  have hL : 0 < Real.sqrt (Lg n K) := Real.sqrt_pos.mpr (by linarith [one_le_Lg' (n := n) K])
  obtain ⟨ms, hsmall⟩ := near_scaled_small (n := n) K (r / Real.sqrt (Lg n K)) (by positivity)
  refine ⟨mp + ms, fun m hm s hs C hC p hp => ?_⟩
  obtain ⟨hm₁, G, _, hdB, _, _, hgerm⟩ := hpack m (by omega) s hs C hC p hp
  let a := C.r m s p.2
  let b := bS K C m s p.2
  let k := kS K C m s p.2
  let ξ := aff p.2 b p.1
  have ha : 0 < a := G.a_pos
  have hb : 0 < b := G.b_pos
  have hscaled := hsmall m (by omega) s hs C hC p hp
  rw [lt_div_iff₀ hL] at hscaled
  have hξ : ξ ∈ Metric.ball (0 : E n) r := by
    change aff p.2 b p.1 ∈ _
    rw [mem_ball_zero_iff, aff, norm_smul, Real.norm_of_nonneg hb.le]
    change (Real.sqrt (Lg n K) * C.β m s p.2) * ‖p.1 - p.2‖ < r
    nlinarith only [hscaled, show (Real.sqrt (Lg n K) * C.β m s p.2) * ‖p.1 - p.2‖ =
      C.β m s p.2 * ‖p.1 - p.2‖ * Real.sqrt (Lg n K) by ring]
  obtain ⟨γ, hγ, hγdata⟩ := hshoot k G.smooth G.symm G.ell G.jets
  have hdata := hγdata (0 : E n) (by simp)
  obtain ⟨w, hw, h1, hlen, -, -⟩ := hdata.2.2.2 ξ hξ
  obtain ⟨hgeod, h0, -⟩ := hdata.1 w hw
  let c := fun t => γ ((0, w), t)
  have hc : ContDiff ℝ ∞ c :=
    hγ.comp (contDiff_const.prodMk contDiff_id)
  have hcgeo : IsGeod k c := by
    intro t ht
    have H := hgeod t (by constructor <;> linarith [ht.1, ht.2])
    exact ⟨H.1, H.2.1⟩
  have hcb (t : ℝ) (ht : t ∈ Icc 0 1) : c t ∈ Metric.ball (0 : E n) 1 :=
    Metric.ball_subset_ball (by norm_num) (hgeod t (by constructor <;> linarith [ht.1, ht.2])).2.2
  have hk : SmoothElliptic (Metric.ball (0 : E n) 1) k :=
    ⟨G.smooth, fun x hx => BG.metric_posDef_of_elliptic k x Λ⁻¹ (inv_pos.mpr hΛ) (G.symm x hx)
      (fun v => (G.ell x hx v).1)⟩
  obtain ⟨hgeod', hrescale, hpar⟩ := frame_of_rescale ha hb
    (isRescale_kS K C m s p.2 ha.ne' hb.ne') hk hcgeo hcb
  have hlen' : curveLen k c = dB k (0, ξ) := hlen
  have hell : C.ell m s p = (a * b)⁻¹ * dB k (ξ, 0) := by
    simpa only [aff_self] using hgerm.self_of_nhds
  have hcs : ContDiff ℝ 1 (fun t => p.2 + b⁻¹ • c t) :=
    contDiff_const.add ((hc.of_le (by simp)).const_smul _)
  refine ⟨fun t => p.2 + b⁻¹ • c t, ⟨hcs, ?_, ?_, fun t ht => G.sub (hcb t ht)⟩,
    hgeod', ?_, ?_, hpar, ?_⟩
  · simp [c, h0]
  · simp only [c, h1, ξ, aff, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    abel
  · rw [hrescale]
    change (a * b)⁻¹ * curveLen k c = _
    rw [hlen', hell, dB_comm k 0 ξ]
  · rw [hell]
    exact mul_pos (inv_pos.mpr (mul_pos ha hb)) hdB

  · intro t ht
    have hy := hp.1
    have hdiff := (scale_point C hC hm₁ hs hy (hcb t ht)).2.2.1
    have hY := (abs_le.mp ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).2.2)
    have hβ := scale_big C hC hm₁ hs hy
    have hK := K0_pos C hC
    have hβK : K 0 + 1 ≤ C.β m s p.2 := le_of_mul_le_mul_left (by simpa only [mul_comm] using hβ) hL
    have hβ1 : 1 ≤ C.β m s p.2 := by linarith only [hβK, hK]
    have hInv := inv_le_one_of_one_le₀ hβ1
    change |C.t (p.2 + b⁻¹ • c t) - C.t p.2| ≤ _ at hdiff
    have h12 := abs_le.mp (hdiff.trans hInv)
    change -2 ≤ C.t (p.2 + b⁻¹ • c t) ∧ C.t (p.2 + b⁻¹ • c t) ≤ 2
    unfold Collar.t at h12 ⊢
    exact ⟨by linarith [h12.1, hY.1, C.t₀_small], by linarith [h12.2, hY.2, C.t₀_pos, C.t₀_small]⟩

/-- Short minimizing geodesics are admissible, with parallel fields of prescribed
terminal value. -/
theorem exists_minimizing_adm_near (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ p ∈ C.Near m s, ∃ c ∈ Adm C.Ωc p.2 p.1,
        IsGeod (C.h m s 0) c ∧ curveLen (C.h m s 0) c = C.ell m s p ∧
          0 < C.ell m s p ∧ ∀ U : E n, ∃ Z, IsPar (C.h m s 0) c Z ∧ Z 1 = U := by
  obtain ⟨m₀, H⟩ := exists_minimizing_adm_near_in_band (n := n) K
  exact ⟨m₀, fun m hm s hs C hC p hp => by
    obtain ⟨c, hc, hg, hlen, hpos, hpar, _⟩ := H m hm s hs C hC p hp
    exact ⟨c, hc, hg, hlen, hpos, hpar⟩⟩

/-- Strict decrease of the rescaled distance at any pair in the short-distance
regime for the smaller parameter. The pair need not be in a separate short
distance regime for the larger parameter. -/
theorem distance_param_strict_near (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      m ≠ 0 → ∀ p ∈ C.Near m s, ∀ t, s < t → C.ell m t p < C.ell m s p := by
  obtain ⟨m₀, H⟩ := exists_minimizing_adm_near (n := n) K
  refine ⟨m₀, fun m hm s hs C hC hmpos p hp t hst => ?_⟩
  obtain ⟨c, hc, -, hlen, hpos, -⟩ := H m hm s hs C hC p hp
  exact distance_radius_lt_of_minimizer C hmpos hs.1 hst hc hlen hpos

/-- An increasing phase family has an exact sign test. This is the
interface used by the compact phase sweep. -/
theorem level_phase_sign {I : Set ℝ} {ℓ : ℝ → ℝ} (hm : StrictAntiOn ℓ I)
    {a t c : ℝ} (ha : a ∈ I) (ht : t ∈ I) (hlevel : ℓ t = c) :
    0 < ℓ a - c ↔ a < t := by
  rw [sub_pos, ← hlevel]
  exact hm.lt_iff_gt ht ha

end LocalCalderon.Thm21.Geom
