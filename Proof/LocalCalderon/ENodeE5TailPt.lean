module
public import Proof.LocalCalderon.ENodeE5R2Identity
public import Proof.LocalCalderon.ENodeE5Ops
import Proof.LocalCalderon.ENodeE5CutJet
import Proof.LocalCalderon.ENodeE3MassD
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueMetric
import Proof.LocalCalderon.CutRegRadius
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem tailTest_point (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0)
    {F g : E n → ℂ} (hF : ContDiff ℝ ∞ F) {q : ℕ} {Uf : Fin q → E n → ℂ}
    (hbr : (∀ k, ContDiffOn ℝ ∞ (Uf k) S.C.Ω) ∨ ∃ b0 : E n → ℂ, ∀ f y, S.B f y = b0 y * f y)
    (c : E n → Fin q → ℂ) (p : P n) :
    tailTest S θ₀ m s g F Uf c p = g p.1 * S.B
      (fun y => (1 - (S.C.cut θ₀ m s (p.1,y) : ℂ)) * ((S.C.χ y : ℂ) * jetErr Uf (c p.1) F y)) p.2 := by
  let f := fun y => e3F S.C θ₀ m s (fun z => (S.C.χ z : ℂ) * F z) (p.1,y)
  let u := fun k y => e3F S.C θ₀ m s (fun z => (S.C.χ z : ℂ) * Uf k z) (p.1,y)
  have he : (fun y => (1 - (S.C.cut θ₀ m s (p.1,y) : ℂ)) * ((S.C.χ y : ℂ) * jetErr Uf (c p.1) F y)) =
      fun y => f y - ∑ k, c p.1 k * u k y := by
    funext y
    simp only [f, u, e3F, jetErr, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlin : S.B (fun y => f y - ∑ k, c p.1 k * u k y) p.2 =
      S.B f p.2 - ∑ k, c p.1 k * S.B (u k) p.2 := by
    rcases hbr with hU | ⟨b0, hb0⟩
    · have hs (w : E n → ℂ) (hw : ContDiffOn ℝ ∞ w S.C.Ω) :
          ContDiff ℝ ∞ (fun y => e3F S.C θ₀ m s (fun z => (S.C.χ z : ℂ) * w z) (p.1,y)) := by
        have hsupp := (e3_chiu S hw.continuousOn).2.2.trans S.C.χ_supp
        exact (e3F_contDiff S.C θ₀ m s hcut (e3_chiu_smooth S hw) hsupp).comp
          (contDiff_const.prodMk contDiff_id)
      exact e5_B_lin S hB (hs F hF.contDiffOn) (fun k => hs (Uf k) (hU k)) (c p.1) p.2
    · simp only [hb0, mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, hlin, tailTest, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by simp only [u, e3β]; ring

theorem tailTest_support (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0)
    {φ F g : E n → ℂ} (hF : ContDiff ℝ ∞ F) {q : ℕ} {Uf : Fin q → E n → ℂ}
    (hUc : ∀ k, ContinuousOn (Uf k) S.C.Ω)
    (hbr : (∀ k, ContDiffOn ℝ ∞ (Uf k) S.C.Ω) ∨ ∃ b0 : E n → ℂ, ∀ f y, S.B f y = b0 y * f y)
    (hg0 : ∀ x ∉ tsupport φ, g x = 0)
    (c : E n → Fin q → ℂ) (p : P n) (hp : tailTest S θ₀ m s g F Uf c p ≠ 0) :
    p.1 ∈ tsupport φ ∧ p.2 ∈ interior S.C.Y ∧ S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2) := by
  obtain ⟨Kc, hKc, hKcΩc, hnear⟩ := S.C.near_collar
  have hdata (u : E n → ℂ) (hu : ContinuousOn u S.C.Ω)
      (hub : ContDiffOn ℝ ∞ u S.C.Ω ∨ ∃ b0 : E n → ℂ, ∀ f y, S.B f y = b0 y * f y) :
      e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * u y) p ≠ 0 →
        p.2 ∈ interior S.C.Y ∧ S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2) := by
    have hzero := (e3_beta_chiu S hB θ₀ m s hcut hsmall hKc (hKcΩc.trans S.C.Ωc_sub)
      (fun y hy x hx => (hnear y hy x hx).1) hu hub).1
    intro hβ
    have hZ : p ∈ e3Z S.C m s Kc (tsupport (fun y => (S.C.χ y : ℂ) * u y)) :=
      not_not.mp (fun h => hβ (hzero p h))
    exact ⟨(e3_chiu S hu).2.2.trans S.C.χ_supp hZ.1.2, hZ.2⟩
  refine ⟨?_, ?_⟩
  · by_contra hx
    exact hp (by simp [tailTest, hg0 _ hx])
  · by_contra hy
    have hF0 := not_ne_iff.mp (mt (hdata F hF.continuous.continuousOn (.inl hF.contDiffOn)) hy)
    have hU0 (k : Fin q) := not_ne_iff.mp (mt (hdata (Uf k) (hUc k) (hbr.imp (fun H => H k) id)) hy)
    exact hp (by simp [tailTest, hF0, hU0])

theorem tailTest_bounded {K : ℕ → ℝ} (S : Setting n) (hC : S.C.Bounded K)
    (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    (Cj : ℕ → ℝ) (hbd : ∀ k : ℕ, ∀ p : P n, p.2 ∈ interior S.C.Y →
      ‖iteratedFDeriv ℝ k (S.C.cut θ₀ m s) p‖ ≤ Cj k * S.C.r m s p.2 ^ (-(k : ℝ)))
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) {CJ : ℝ} {J : E n → ℂ}
    (hCJ : ∀ y ∈ S.C.Y, e3cn c2 c1 c0 y ≤ CJ * ‖J y‖)
    {φ F g : E n → ℂ} (hφY : tsupport φ ⊆ S.C.Y₀)
    (hF : ContDiff ℝ ∞ F) {q : ℕ} {Uf : Fin q → E n → ℂ}
    {l : ℕ} (hl : l ≤ 1) {Cf : ℝ} (hU : S.C.JetFamily l Cf Uf)
    {θ : ℝ}
    (hbr : ((∀ k, ContDiffOn ℝ ∞ (Uf k) S.C.Ω) ∧ l = 1 ∧ θ ≤ 0) ∨
      ((∃ b0 : E n → ℂ, ∀ f y, S.B f y = b0 y * f y) ∧ θ ≤ 2))
    (c : E n → Fin q → ℂ)
    (hv : ∀ x ∈ S.C.Ω, ∑ k, c x k * Uf k x = F x)
    (hd : ∀ x ∈ S.C.Ω, l = 1 → fderiv ℝ (fun z => ∑ k, c x k * Uf k z) x = fderiv ℝ F x)
    {BC BF : ℝ} (hBC : 0 ≤ BC) (hBF : 0 ≤ BF)
    (hc : ∀ x ∈ S.C.Ω, ∑ k, ‖c x k‖ ≤ BC)
    (hF1 : ∀ z ∈ S.C.Ω, ‖fderiv ℝ F z‖ ≤ BF)
    (hF2 : ∀ z ∈ S.C.Ω, ‖iteratedFDeriv ℝ 2 F z‖ ≤ BF)
    (hg0 : ∀ x ∉ tsupport φ, g x = 0) {Bg : ℝ} (hBg : 0 ≤ Bg) (hg : ∀ x, ‖g x‖ ≤ Bg) :
  let A := (BF + BC * Cf) * (EC n K ^ 2 + EC n K + 1)
    let Ct := 3 * (1 + |Cj 0|) + 3 * |Cj 1| + |Cj 2|
    ∃ e : ℝ, (n : ℝ) / 2 + l ≤ e + 2 * alphaN n - (θ - n) / 2 ∧
      ∀ p, tailTest S θ₀ m s g F Uf c p ≠ 0 →
        ‖tailTest S θ₀ m s g F Uf c p‖ₑ ≤ ENNReal.ofReal (Bg * (A * Ct) * |CJ|) *
          ENNReal.ofReal (S.C.r m s p.2 ^ e) * ‖J p.2‖ₑ := by
  classical
  let A := (BF + BC * Cf) * (EC n K ^ 2 + EC n K + 1)
  let D0 := 1 + |Cj 0|
  let D1 := |Cj 1|
  let D2 := |Cj 2|
  let Ct := 3 * D0 + 3 * D1 + D2
  have hcf := e5_Cf_nonneg S.C hU
  have hEC := EC_pos (n := n) K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hCt : 0 ≤ Ct := by dsimp [Ct, D0, D1, D2]; positivity
  have hD0 : 0 ≤ D0 := by dsimp [D0]; positivity
  have hCt0 : D0 ≤ Ct := by dsimp [Ct, D0, D1, D2]; linarith [abs_nonneg (Cj 0), abs_nonneg (Cj 1), abs_nonneg (Cj 2)]
  have ha : (1 : ℝ) ≤ 2 * alphaN n := by unfold alphaN; split <;> norm_num
  have hb : (∀ k, ContDiffOn ℝ ∞ (Uf k) S.C.Ω) ∨ ∃ b0 : E n → ℂ, ∀ f y, S.B f y = b0 y * f y :=
    hbr.imp And.left And.left
  let e : ℝ := if (∀ k, ContDiffOn ℝ ∞ (Uf k) S.C.Ω) ∧ l = 1 ∧ θ ≤ 0 then 0 else l + 1
  have he : (n : ℝ) / 2 + l ≤ e + 2 * alphaN n - (θ - n) / 2 := by
    dsimp [e]
    split_ifs with hguard
    · rw [hguard.2.1]; push_cast; linarith [hguard.2.2]
    · obtain ⟨_, hθ⟩ := hbr.resolve_left hguard
      linarith
  refine ⟨e, he, fun p hp => ?_⟩
  obtain ⟨hx, hy, hed⟩ := tailTest_support S θ₀ m s hcut hsmall hB hF
    (fun k => (hU.1 k).1.continuousOn) hb hg0 c p hp
  let y := p.2
  let x := p.1
  let r := S.C.r m s y
  have hr : 0 < r := BG.Collar_r_pos S.C (m := m) hs.1 y
  have hr1 : r ≤ 1 := (r_le_W0pow S.C hs (interior_subset hy)).trans
    (pow_le_one₀ BG.W0_pos.le BG.W0_lt_one.le)
  have hyY : y ∈ S.C.Y := interior_subset hy
  have hxΩ := S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hφY hx)))
  have hed4 := hed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 4 * r)).2 (by linarith))
  have hed2 := e3_lt_two_R S.C m s hsmall hyY hed
  let w := jetErr Uf (c x) F
  let b := fun z => 1 - (S.C.cut θ₀ m s (x,z) : ℂ)
  let z := fun t => b t * ((S.C.χ t : ℂ) * w t)
  have hR := remainder_near S.C hC hs h1 h2 hyY hed4 hl hU hF (hv x hxΩ) (hd x hxΩ) hBF hF1 hF2
  have hAA : (BF + (∑ k, ‖c x k‖) * Cf) * (EC n K ^ 2 + EC n K + 1) ≤ A :=
    mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hc x hxΩ) hcf)) (by positivity)
  have hW0 : ‖w y‖ ≤ A * r ^ (1+l) :=
    hR.1.trans (mul_le_mul_of_nonneg_right hAA (by positivity))
  have hW1 : ‖fderiv ℝ w y‖ ≤ A * r ^ l :=
    hR.2.1.trans (mul_le_mul_of_nonneg_right hAA (by positivity))
  have hev : z =ᶠ[𝓝 y] fun t => b t * w t := by
    filter_upwards [χ_eventually_one S.C (hφY hx) hed2] with t ht
    simp [z, ht]
  have hjet := cut_slice_bounds S.C θ₀ m s hs.1 hcut Cj hbd (x := x) hy
  have hB0 : ‖b y‖ ≤ D0 := hjet.1
  have hB1 : ‖fderiv ℝ b y‖ ≤ D1 * r⁻¹ := hjet.2.1
  have hB2 : ‖iteratedFDeriv ℝ 2 b y‖ ≤ D2 * (r ^ 2)⁻¹ := hjet.2.2
  have hval : ‖z y‖ ≤ (D0 * A) * r ^ (1 + l) := by
    rw [hev.eq_of_nhds, norm_mul]
    exact (mul_le_mul hB0 hW0 (norm_nonneg _) hD0).trans_eq (by ring)
  have hQeq : tailTest S θ₀ m s g F Uf c p = g x * S.B z y :=
    tailTest_point S θ₀ m s hcut hB hF hb c p
  have hQbd : ‖S.B z y‖ ≤ A * Ct * |CJ| * r ^ e * ‖J y‖ := by
    dsimp [e]
    split_ifs with hguard
    · obtain ⟨hUs, hl1, _⟩ := hguard
      have hW2 := (hR.2.2 hl1).trans hAA
      have hwcd : ContDiffOn ℝ ∞ w S.C.Ω := hF.contDiffOn.sub
        (ContDiffOn.sum fun k _ => contDiffOn_const.mul (hUs k))
      have hZcd : ContDiff ℝ ∞ z :=
        (e3F_contDiff S.C θ₀ m s hcut (e3_chiu_smooth S hwcd)
          ((e3_chiu S hwcd.continuousOn).2.2.trans S.C.χ_supp)).comp (contDiff_const.prodMk contDiff_id)
      have hbcd : ContDiffOn ℝ ∞ b (interior S.C.Y) :=
        contDiffOn_const.sub ((Complex.ofRealCLM.contDiff.comp_contDiffOn hcut).comp
          (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht => ht))
      have hwcd' : ContDiffOn ℝ ∞ w (interior S.C.Y) :=
        hwcd.mono (fun _ ht => S.C.Y_sub_Ω (interior_subset ht))
      have hz1 := e5_leib1 isOpen_interior (hbcd.of_le (by simp)) (hwcd'.of_le (by simp)) hy
      have hz2 := e5_leib2 isOpen_interior (hbcd.of_le (by simp)) (hwcd'.of_le (by simp)) hy
      rw [hl1] at hval hW1
      rw [hl1] at hW0
      have hz0' : ‖z y‖ ≤ D0 * A := by
        refine hval.trans ?_
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr.le hr1)
      have hz1' : ‖fderiv ℝ z y‖ ≤ (D0 + D1) * A := by
        rw [hev.fderiv_eq]
        refine hz1.trans ((add_le_add
          (mul_le_mul hB0 hW1 (norm_nonneg _) hD0)
          (mul_le_mul hB1 hW0 (norm_nonneg _) (by dsimp [D1]; positivity))).trans ?_)
        have hEq : D0 * (A * r ^ 1) + D1 * r⁻¹ * (A * r ^ (1 + 1)) = (D0 + D1) * A * r := by
          field_simp
          ring
        rw [hEq]
        exact mul_le_of_le_one_right (by dsimp [D0, D1]; positivity) hr1
      have hz2' : ‖iteratedFDeriv ℝ 2 z y‖ ≤ (D0 + 2 * D1 + D2) * A := by
        rw [(hev.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
        refine hz2.trans ((add_le_add (add_le_add
          (mul_le_mul hB0 hW2 (norm_nonneg _) hD0)
          (mul_le_mul_of_nonneg_left (mul_le_mul hB1 hW1 (norm_nonneg _) (by dsimp [D1]; positivity))
            (by norm_num)))
          (mul_le_mul hB2 hW0 (norm_nonneg _) (by dsimp [D2]; positivity))).trans_eq ?_)
        field_simp
        ring
      have hzsum : ‖z y‖ + ‖fderiv ℝ z y‖ + ‖iteratedFDeriv ℝ 2 z y‖ ≤ A * Ct := by
        dsimp [Ct]
        linarith
      have hcn := e3_cn_nonneg (c2 := c2) (c1 := c1) (c0 := c0) y
      have hj := (hCJ y hyY).trans (mul_le_mul_of_nonneg_right (le_abs_self CJ) (norm_nonneg _))
      have htop := (e5_B_le S hB hZcd y).trans (mul_le_mul hj hzsum (by positivity) (by positivity))
      simpa only [Real.rpow_zero, mul_one] using htop.trans_eq (by ring)
    · obtain ⟨⟨b0, hb0⟩, _⟩ := hbr.resolve_left hguard
      have hb0eq := e3_b0_eq S hB hb0 y
      have hc0 : ‖b0 y‖ ≤ |CJ| * ‖J y‖ := by
        rw [hb0eq]
        have hcn : ‖c0 y‖ ≤ e3cn c2 c1 c0 y := by
          unfold e3cn
          have hh : 0 ≤ (∑ i, ∑ k, ‖c2 y i k‖) + (∑ i, ‖c1 y i‖) := by positivity
          linarith
        exact (hcn.trans (hCJ y hyY)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      rw [hb0, norm_mul]
      have hval' := hval.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCt0 hA) (by positivity : 0 ≤ r ^ (1+l)))
      refine (mul_le_mul hc0 hval' (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast]
      push_cast
      ring
  change ‖tailTest S θ₀ m s g F Uf c p‖ₑ ≤ ENNReal.ofReal (Bg * (A * Ct) * |CJ|) *
    ENNReal.ofReal (r ^ e) * ‖J y‖ₑ
  rw [hQeq, ← ofReal_norm, norm_mul, ← ofReal_norm (J y),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ Bg * (A * Ct) * |CJ|),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ Bg * (A * Ct) * |CJ| * r ^ e)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul (hg x) hQbd (norm_nonneg _) hBg).trans_eq (by ring))

end LocalCalderon.Thm21.Geom.E5
