module
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.ENodeE5Identity
import Proof.LocalCalderon.ENodeE5TailPt
import Proof.LocalCalderon.ENodeE5TailInt
import Proof.LocalCalderon.ENodeE5R2Comm
import Proof.LocalCalderon.ENodeE5TestsData
import Proof.LocalCalderon.ENodeE3Support
import Proof.LocalCalderon.ENodeE3Green
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.CutReg
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal

theorem lemma_tests (n : ℕ) : TestsStmt n := by
  classical
  intro hn K Kc θ₀ hθ l hl θ q
  obtain ⟨m₁, _, hgeo⟩ := exists_m0 (n := n) K
  obtain ⟨m₂, hsize⟩ := e3_radius_small (n := n) K
  obtain ⟨m₃, Cj, hcut⟩ := cutReg n hn K θ₀ hθ
  obtain ⟨BF, hBF, hmono⟩ := mono_uniform n |K 0|
  refine ⟨max m₁ (max m₂ m₃), fun m hm CJ Cf CG Cc Cm => ?_⟩
  let p : ℝ := n / 2 + l
  let E0 := EC n K
  let M := E0 ^ 2 + E0 + 1
  let G0 := (2 * (n : ℝ) ^ 2 + n + 1) * |Kc|
  let Ba := ((n : ℝ) ^ 2 + n + 1) * |Kc| * ((|K 0| + 2 * |K 1| + |K 2|) * BF)
  let BC := Real.sqrt q * |Cf| * ((n + 1) * BF)
  let B0 := (BF + BC * |Cf|) * M
  let Ct := 3 * (1 + |Cj 0|) + 3 * |Cj 1| + |Cj 2|
  let V1 := volume (ball (0 : E n) 1) ^ (1 / 2 : ℝ)
  let VK := volume (ball (0 : E n) (|K 0| + 1)) ^ (1 / 2 : ℝ)
  let VR := ∫⁻ x in ball (0 : E n) 1, ENNReal.ofReal (‖x‖ ^ (2 * alphaN n - n))
  let W := ENNReal.ofReal (2 ^ p)
  let k1 := ENNReal.ofReal Ba * ENNReal.ofReal Cc *
    ENNReal.ofReal (2 * ((1 + 2 * |Cf| ^ 2) * M) * E0 ^ ((n : ℝ) / 2)) *
    V1 * ENNReal.ofReal |Cm| * W * VK
  let k2 := ENNReal.ofReal Cc * ENNReal.ofReal (2 * (G0 * B0) * E0 ^ ((n : ℝ) / 2)) *
    V1 * ENNReal.ofReal |Cm| * W * VK
  let k3 := ENNReal.ofReal (G0 * (B0 * Ct) * |CJ|) * ENNReal.ofReal CG *
    ENNReal.ofReal (E0 ^ (2 * alphaN n)) * VR * W * VK
  have hVK : VK ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (measure_ball_lt_top (μ := (volume : Measure (E n))) (x := (0 : E n)) (r := |K 0| + 1)).ne
  have hV1 : V1 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (measure_ball_lt_top (μ := (volume : Measure (E n))) (x := (0 : E n)) (r := 1)).ne
  have hVR : VR ≠ ⊤ := by
    simpa [VR] using (e3_rpow_ball_finite (C := 1) (ρ := 1) (β := 2 * alphaN n - n)
      (show 1 ≤ n by omega) (by linarith [alphaN_pos n])).ne
  have hfin : k1 + k2 + k3 ≠ ⊤ := by
    dsimp only [k1, k2, k3, W]
    repeat' first | apply ENNReal.add_ne_top.mpr; constructor
                  | apply ENNReal.mul_ne_top
                  | exact ENNReal.ofReal_ne_top
                  | exact hV1
                  | exact hVK
                  | exact hVR
  refine ⟨(k1 + k2 + k3).toReal, fun s hs S hStd hC2 hG T Sop hT hSop Vf Uf hV hU hguard
    Adom J a hAdom _ hBS N H R₁ R₂ _ hE hI hmom₁ hmom₂ hM2 => ?_⟩
  intro φ hφ hφc hφY ν hν
  have hCf := e5_Cf_nonneg S.C hU
  have hE0 : 0 < E0 := EC_pos (n := n) K
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hG0 : 0 ≤ G0 := by dsimp [G0]; positivity
  have hB0 : 0 ≤ B0 := by dsimp [B0, BC]; positivity
  have hBC : 0 ≤ BC := by dsimp [BC]; positivity
  have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have ⟨hgeo₁, hgeo₂, _, _⟩ := hgeo m (by omega)
  have hsmall := hsize m (by omega) s hs S.C hStd.bounded
  obtain ⟨hcutC, hcutB⟩ := hcut m (by omega) s hs S.C hStd.bounded
  let F := mono ν
  have hF : ContDiff ℝ ∞ F := mono_smooth ν
  have hFB (x : E n) (hx : x ∈ S.C.Ω) :
      ‖F x‖ + ‖fderiv ℝ F x‖ + ‖iteratedFDeriv ℝ 2 F x‖ ≤ BF := by
    have hb := hStd.bounded.2.2.2.2.2.1 hx
    rw [mem_ball, dist_zero_right] at hb
    exact hmono ν hν x (by rw [mem_closedBall, dist_zero_right]; exact hb.le.trans (le_abs_self _))
  have hF1 (x) (hx : x ∈ S.C.Ω) : ‖fderiv ℝ F x‖ ≤ BF :=
    (by linarith [norm_nonneg (F x), norm_nonneg (iteratedFDeriv ℝ 2 F x), hFB x hx])
  have hF2 (x) (hx : x ∈ S.C.Ω) : ‖iteratedFDeriv ℝ 2 F x‖ ≤ BF :=
    (by linarith [norm_nonneg (F x), norm_nonneg (fderiv ℝ F x), hFB x hx])
  obtain ⟨c, hcm, hcv⟩ := jet_coef S.C hU (hF.of_le (by simp))
  have hCB (x) (hx : x ∈ S.C.Ω) : ∑ k, ‖c x k‖ ≤ BC := by
    refine (hcv x hx).2.2.trans ?_
    dsimp [BC]
    rw [abs_of_nonneg hCf]
    gcongr
    linarith [hFB x hx, norm_nonneg (iteratedFDeriv ℝ 2 F x)]
  let Bφ := (c2norm φ).toReal
  have hBφ : 0 ≤ Bφ := ENNReal.toReal_nonneg
  obtain ⟨hφeq, hφB⟩ := smooth_test_bound hφ hφc
  have hφ₀ (x) : ‖φ x‖ ≤ Bφ := by linarith [hφB x, norm_nonneg (fderiv ℝ φ x), norm_nonneg (iteratedFDeriv ℝ 2 φ x)]
  have hφ₁ (x) : ‖fderiv ℝ φ x‖ ≤ Bφ := by linarith [hφB x, norm_nonneg (φ x), norm_nonneg (iteratedFDeriv ℝ 2 φ x)]
  have hφ₂ (x) : ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Bφ := by linarith [hφB x, norm_nonneg (φ x), norm_nonneg (fderiv ℝ φ x)]
  obtain ⟨g, hgm, hga, hg0, hgb⟩ := appT_test_data S hStd hC2 hφ hφc hφY hBφ hφB
  have hg := memLp_bounded_supported hφc hgm.aestronglyMeasurable hg0 (ae_of_all _ hgb)
  have hφΩ (x) (hx : x ∈ tsupport φ) := S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hφY hx)))
  have hc (k) : MemLp (fun x => g x * c x k) 2 volume := by
    refine memLp_bounded_supported hφc (hgm.mul (hcm k)).aestronglyMeasurable
      (fun x hx => by simp [hg0 x hx]) (B := G0 * Bφ * BC) ?_
    filter_upwards [ae_restrict_mem hφc.measurableSet] with x hx
    rw [norm_mul]
    refine mul_le_mul (hgb x) ((Finset.single_le_sum (f := fun k => ‖c x k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (hCB x (hφΩ x hx))) (norm_nonneg _) (by positivity)
  obtain ⟨c2, c1, c0, hB, hCJ⟩ := hBS
  have hbr := hguard.imp And.left And.left
  obtain ⟨ha0, haB⟩ := app_cut_test_data S hStd hC2 hF hBF hFB
  have hId := tests_identity hn S θ₀ m s Cc H R₁ R₂ hE hI hsmall hcutC hB hF hφ hφc hφY
    hl hV hU hbr T Sop hT hSop hmom₁ hmom₂ g hga hg0 hg c hc
    (fun x hx => (hcv x (hφΩ x hx)).1) (fun x hx => (hcv x (hφΩ x hx)).2.1) haB
  let ρ := (S.C.rsup m s φ).toReal
  let V := volume (D2 S.C m s ρ) ^ (1 / 2 : ℝ)
  let X := S.C.As2 m s θ Adom J a
  let Y := ENNReal.ofReal (Cm ^ 2) * X
  have hVol : V ≤ VK := by
    dsimp [V, VK]
    gcongr
    exact ((D2_sub_Y S.C m s ρ).trans (fun x hx => hStd.bounded.2.2.2.2.2.1 (S.C.Y_sub_Ω hx))).trans
      (ball_subset_ball (by linarith [le_abs_self (K 0)]))
  have hRs : S.C.rsup m s φ ≠ ⊤ :=
    rsup_ne_top S.C hs (hφY.trans (S.C.Y₀_sub_int.trans interior_subset))
  have hρ : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hpow : ENNReal.ofReal ((2 * ρ) ^ p) = W * S.C.rsup m s φ ^ p := by
    rw [Real.mul_rpow (by norm_num) hρ, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg hρ hp, ENNReal.ofReal_toReal hRs]
  have hY : Y ^ (1 / 2 : ℝ) = ENNReal.ofReal |Cm| * X ^ (1 / 2 : ℝ) := by
    change (ENNReal.ofReal (Cm ^ 2) * X) ^ (1 / 2 : ℝ) = _
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg Cm) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  let Z := S.C.rsup m s φ ^ p * (X ^ (1 / 2 : ℝ) * c2norm φ)
  have hRf := r1_integral S hStd hs hE hgeo₁ hgeo₂ hsmall hl hCf hV hSop hφ hφY hBφ
    hφ₀ hφ₁ hφ₂ hmom₁ (ae_restrict_of_ae haB) ha0 hM2
  have hCs := remTest_data S hStd.bounded hs hgeo₁ hgeo₂ hsmall hφY hl hU hF hcm
    (fun x hx => (hcv x hx).1) (fun x hx => (hcv x hx).2.1) hBC hBF hCB hF1 hF2 hgm hg0
    (by positivity : 0 ≤ G0 * Bφ) hgb
  obtain ⟨hΦm, hΦQ, hΦcd, hΦj, hΦd⟩ := hCs
  have hA2 : 0 ≤ G0 * Bφ * ((BF + BC * Cf) * M) := by positivity
  have hR2 := r2_comm_bound S hStd hs hE hgeo₁ hgeo₂ hΦm hΦQ hΦcd hA2 hρ hΦj hΦd hM2
  obtain ⟨e, he, htail⟩ := tailTest_bounded S hStd.bounded θ₀ m s hs hgeo₁ hgeo₂ hsmall
    hcutC Cj hcutB hB hCJ hφY hF hl hU hguard c (fun x hx => (hcv x hx).1)
    (fun x hx => (hcv x hx).2.1) hBC hBF hCB hF1 hF2 hg0 (by positivity : 0 ≤ G0 * Bφ) hgb
  have hRt := tail_integral hn S.C hStd.bounded hG hs hgeo₁ hgeo₂ hsmall hφY hAdom (a := a)
    hp he (fun z hz => tailTest_support S θ₀ m s hcutC hsmall hB hF
      (fun k => (hU.1 k).1.continuousOn) hbr hg0 c z hz) htail
  have hL1 : ENNReal.ofReal (2 * (Msz Bφ Cf * M) * E0 ^ ((n : ℝ) / 2) * (2 * ρ) ^ p) =
      ENNReal.ofReal (2 * ((1 + 2 * |Cf| ^ 2) * M) * E0 ^ ((n : ℝ) / 2)) *
      (c2norm φ * (W * S.C.rsup m s φ ^ p)) := by
    have eq : 2 * (Msz Bφ Cf * M) * E0 ^ ((n : ℝ) / 2) * (2 * ρ) ^ p =
      (2 * ((1 + 2 * |Cf| ^ 2) * M) * E0 ^ ((n : ℝ) / 2)) * (Bφ * (2 * ρ) ^ p) := by
      unfold Msz
      rw [abs_of_nonneg hCf]
      ring
    rw [eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hBφ, hφeq, hpow]
  have hL2 : ENNReal.ofReal (2 * (G0 * Bφ * ((BF + BC * Cf) * M)) * E0 ^ ((n : ℝ) / 2) * (2 * ρ) ^ p) =
      ENNReal.ofReal (2 * (G0 * B0) * E0 ^ ((n : ℝ) / 2)) *
      (c2norm φ * (W * S.C.rsup m s φ ^ p)) := by
    have eq : 2 * (G0 * Bφ * ((BF + BC * Cf) * M)) * E0 ^ ((n : ℝ) / 2) * (2 * ρ) ^ p =
      (2 * (G0 * B0) * E0 ^ ((n : ℝ) / 2)) * (Bφ * (2 * ρ) ^ p) := by
      dsimp [B0]
      rw [abs_of_nonneg hCf]
      ring
    rw [eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hBφ, hφeq, hpow]
  have hL3 : ENNReal.ofReal (G0 * Bφ * (((BF + BC * Cf) * M) * Ct) * |CJ|) =
      ENNReal.ofReal (G0 * (B0 * Ct) * |CJ|) * c2norm φ := by
    have eq : G0 * Bφ * (((BF + BC * Cf) * M) * Ct) * |CJ| =
      (G0 * (B0 * Ct) * |CJ|) * Bφ := by dsimp [B0]; rw [abs_of_nonneg hCf]; ring
    rw [eq, ENNReal.ofReal_mul (by positivity), hφeq]
  rw [mul_assoc, mul_assoc (ENNReal.ofReal (k1 + k2 + k3).toReal)]
  change ‖S.Epair T Sop F φ‖ₑ ≤ ENNReal.ofReal (k1 + k2 + k3).toReal * Z
  rw [hId, ENNReal.ofReal_toReal hfin]
  refine (eNorm_add_le _ _).trans ((add_le_add (eNorm_sub_le) le_rfl).trans ?_)
  rw [add_mul, add_mul]
  refine add_le_add (add_le_add (hRf.trans ?_) (hR2.trans ?_)) (hRt.trans ?_)
  · change ENNReal.ofReal Ba * ENNReal.ofReal Cc *
      (ENNReal.ofReal (2 * (Msz Bφ Cf * M) * E0 ^ ((n : ℝ) / 2) * (2 * ρ) ^ p) *
        V1 * (V * Y ^ (1 / 2 : ℝ))) ≤ k1 * Z
    rw [hL1, hY]
    dsimp [k1, Z]
    grw [hVol]
    exact le_of_eq (by ring)
  · change ENNReal.ofReal Cc *
      (ENNReal.ofReal (2 * (G0 * Bφ * ((BF + BC * Cf) * M)) * E0 ^ ((n : ℝ) / 2) *
        (2 * ρ) ^ p) * V1 * (V * Y ^ (1 / 2 : ℝ))) ≤ k2 * Z
    rw [hL2, hY]
    dsimp [k2, Z]
    grw [hVol]
    exact le_of_eq (by ring)
  · change ENNReal.ofReal (G0 * Bφ * (((BF + BC * Cf) * M) * Ct) * |CJ|) *
      ENNReal.ofReal CG * ENNReal.ofReal (E0 ^ (2 * alphaN n)) * VR *
        (ENNReal.ofReal ((2 * ρ) ^ p) * (V * X ^ (1 / 2 : ℝ))) ≤ k3 * Z
    rw [hL3, hpow]
    dsimp [k3, Z]
    grw [hVol]
    exact le_of_eq (by ring)

end LocalCalderon.Thm21.Geom.E5
