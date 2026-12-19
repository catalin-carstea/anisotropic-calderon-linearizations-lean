module
public import Proof.LocalCalderon.ENodeE5TailWeight
public import Proof.LocalCalderon.ENodeE5Radial
import Proof.LocalCalderon.ENodeE3Green
import Proof.LocalCalderon.CutRegGeom
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.ENodeGlue
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem tail_integral (hn : 2 ≤ n) {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K)
    {CG : ℝ} {G : P n → ℂ} (hG : C.GreenBd CG G)
    {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {φ : E n → ℂ} (hφY : tsupport φ ⊆ C.Y₀)
    {Adom : Set (E n)} (hAdom : tsupport C.χ ⊆ Adom)
    {Q : P n → ℂ} {J a : E n → ℂ} {A e p θ : ℝ}
    (hp : 0 ≤ p) (he : p ≤ e + 2 * alphaN n - (θ - n) / 2)
    (hQ0 : ∀ z, Q z ≠ 0 → z.1 ∈ tsupport φ ∧ z.2 ∈ interior C.Y ∧
      C.ed z.1 z.2 ≤ ENNReal.ofReal (3 * C.r m s z.2))
    (hQ : ∀ z, Q z ≠ 0 → ‖Q z‖ₑ ≤ ENNReal.ofReal A *
      ENNReal.ofReal (C.r m s z.2 ^ e) * ‖J z.2‖ₑ) :
    let ρ := (C.rsup m s φ).toReal
    let V := ∫⁻ x in ball (0 : E n) 1, ENNReal.ofReal (‖x‖ ^ (2 * alphaN n - n))
    ‖∫ z, G z * Q z‖ₑ ≤ ENNReal.ofReal A * ENNReal.ofReal CG *
      ENNReal.ofReal (EC n K ^ (2 * alphaN n)) * V * (ENNReal.ofReal ((2 * ρ) ^ p) *
        (volume (D2 C m s ρ) ^ (1 / 2 : ℝ) * C.As2 m s θ Adom J a ^ (1 / 2 : ℝ))) := by
  let ρ := (C.rsup m s φ).toReal
  let D := D2 C m s ρ
  let V := ∫⁻ x in ball (0 : E n) 1, ENNReal.ofReal (‖x‖ ^ (2 * alphaN n - n))
  let b := fun y => ENNReal.ofReal A * ENNReal.ofReal (C.r m s y ^ e) * ‖J y‖ₑ
  let W : P n → ℝ≥0∞ := fun z => D.indicator (fun y =>
    (ball y (EC n K * C.r m s y)).indicator (fun x => ‖G (x,y)‖ₑ * b y) z.1) z.2
  have hDm : MeasurableSet D := D2_meas _ _ _ _
  have hpos := EC_pos (n := n) K
  have hle : ∀ z, ‖G z * Q z‖ₑ ≤ W z := by
    intro z
    by_cases hz : Q z = 0
    · simp [hz]
    obtain ⟨hx, hy, hed⟩ := hQ0 z hz
    have hyY := interior_subset hy
    have hr := BG.Collar_r_pos C (m := m) hs.1 z.2
    have hed4 := hed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      (show 0 < 4 * C.r m s z.2 by positivity)).2 (by linarith))
    have hD := (mem_D2 C hC hs h1 h2 hsmall hφY hx hyY hed4).1
    have heuc : z.1 ∈ ball z.2 (EC n K * C.r m s z.2) := by
      -- Use the strict lower-distance bound with a slightly smaller radius.
      have hed' : C.ed z.1 z.2 < ENNReal.ofReal (4 * (7/8 * C.r m s z.2)) :=
        hed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
      have hb := norm_le_of_ed_lt C hC hed'
      rw [mem_ball, dist_eq_norm]
      exact hb.trans_lt (by nlinarith)
    dsimp only [W]
    rw [indicator_of_mem hD, indicator_of_mem heuc]
    simpa only [eNorm_mul, b] using
      mul_le_mul' (le_refl ‖G z‖ₑ) (hQ z hz)
  have hw : (fun y => ∫⁻ x, W (x,y)) =
      D.indicator (fun y => ∫⁻ x in ball y (EC n K * C.r m s y), ‖G (x,y)‖ₑ * b y) := by
    funext y
    by_cases hy : y ∈ D
    · simp only [W, indicator_of_mem hy]
      exact lintegral_indicator isOpen_ball.measurableSet _
    · simp [W, hy]
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono hle).trans ((lintegral_swap_le W).trans ?_))
  rw [hw, lintegral_indicator hDm]
  let L := ENNReal.ofReal A * ENNReal.ofReal CG * ENNReal.ofReal (EC n K ^ (2 * alphaN n)) * V
  let w := fun y => ENNReal.ofReal (C.r m s y ^ (e + 2 * alphaN n)) * ‖J y‖ₑ
  have hV : V ≠ ⊤ := by
    simpa [V] using (e3_rpow_ball_finite (C := 1) (ρ := 1) (β := 2 * alphaN n - n)
      (show 1 ≤ n by omega) (by linarith [alphaN_pos n])).ne
  have hL : L ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top) hV
  have hcol (y : E n) (hy : y ∈ D) :
      ∫⁻ x in ball y (EC n K * C.r m s y), ‖G (x,y)‖ₑ * b y ≤ L * w y := by
    have hr := BG.Collar_r_pos C (m := m) hs.1 y
    have hyY := D2_sub_Y _ _ _ _ hy
    have hsub : ball y (EC n K * C.r m s y) ⊆ C.Ω := by
      have hR : EC n K * C.r m s y ≤ RhoE n K :=
        ((mul_le_mul_of_nonneg_left (r_le_W0pow C hs hyY) hpos.le).trans h2.le)
      intro x hx
      simpa using ball_in_Omega C hC hyY (mul_pos hpos hr) hR x hx 1 ⟨zero_le_one, le_rfl⟩
    have hbc := green_column_ball hn C hG (C.Y_sub_Ω hyY) (mul_pos hpos hr) hsub
    calc
      _ ≤ b y * ∫⁻ x in ball y (EC n K * C.r m s y), ‖G (x,y)‖ₑ := by
        simp_rw [mul_comm _ (b y)]
        rw [lintegral_const_mul' _ _]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          eNorm_ne_top
      _ ≤ b y * (ENNReal.ofReal CG *
          ENNReal.ofReal ((EC n K * C.r m s y) ^ (2 * alphaN n)) * V) :=
        mul_le_mul' le_rfl hbc
      _ = L * w y := by
        rw [Real.mul_rpow hpos.le hr.le,
          ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _)]
        dsimp [L, w, b]
        rw [Real.rpow_add hr, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
        ring
  refine (setLIntegral_mono' hDm hcol).trans ?_
  rw [lintegral_const_mul' _ _ hL]
  exact mul_le_mul' le_rfl (tail_weight C hs hp he hAdom J a)

end LocalCalderon.Thm21.Geom.E5
