module

public import Proof.LocalCalderon.ENodeE7Seg
public import Proof.LocalCalderon.ENodeE7Pair
public import Proof.LocalCalderon.ENodeE7Point
import Proof.LocalCalderon.Thm21LeavesRadius
import Mathlib

/-! # E7: the tests `∂^α η_ε` at the point of contact

The quadratic bound of Lemma 4.3 (`TestBound`), applied to `∂^q (η_ε(· - y))` with `|q| ≤ 3`,
together with the Taylor estimate `jet_bound`, gives `|∂^k ℰ(x^ν)(y)| ≲ ε r(y)^p` when
`ε = w_s(t(y))` and `m ≥ 2n + 12`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

variable {n : ℕ}

theorem wS_le_add {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≤ b) :
    wS s b ≤ wS s a + (b - a) := by
  have hanti : StrictAnti (fun u => wS s u - u) := strictAnti_of_hasDerivAt_neg
    (fun u => by
      have := (RadiusAux.hasDerivAt_wS s u hs.ne').fun_sub (hasDerivAt_id u)
      simpa using this)
    (fun u => by have := RadiusAux.wS_derivative_lt_one s u; linarith)
  have := hanti.antitone hab
  linarith

/-- `sup_{supp φ} r ≤ ((1 + K₁) ε)^m` for tests supported in `B(y, ε)`, `ε ≥ w_s(t(y))`. -/
theorem rsup_le (C : Collar n) {K : ℕ → ℝ} (hB : C.Bounded K) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {y : E n} {ε ρ : ℝ} (hε : 0 ≤ ε) (hερ : ε < ρ) (hball : ball y ρ ⊆ C.Ωc)
    (hwε : wS s (C.ψ y - C.t₀) ≤ ε) {φ : E n → ℂ} (hφ : tsupport φ ⊆ closedBall y ε) :
    C.rsup m s φ ≤ ENNReal.ofReal (((1 + max (K 1) 0) * ε) ^ m) := by
  unfold Collar.rsup
  refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
  have hxb : x ∈ ball y ρ := closedBall_subset_ball hερ (hφ hx)
  have hρ : 0 < ρ := lt_of_le_of_lt hε hερ
  have hψ : |C.ψ x - C.ψ y| ≤ max (K 1) 0 * ε := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := C.ψ) (s := ball y ρ)
      (C := max (K 1) 0)
      (fun z hz => (C.ψ_smooth.contDiffAt (C.Ωc.isOpen.mem_nhds (hball hz))).differentiableAt
        (by simp))
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        exact (hB.2.2.1 1 z (hball hz)).trans (le_max_left _ _))
      (convex_ball y ρ) (mem_ball_self hρ) hxb
    rw [← Real.norm_eq_abs]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    have := hφ hx; rwa [mem_closedBall, dist_eq_norm] at this
  rw [r_eq_wS C m hs.ne']
  refine pow_le_pow_left₀ (RadiusAux.wS_pos s _ hs).le ?_ m
  have h1 : C.ψ x - C.t₀ ≤ (C.ψ y - C.t₀) + max (K 1) 0 * ε := by
    have := (abs_le.1 hψ).2; linarith
  calc wS s (C.ψ x - C.t₀) ≤ wS s ((C.ψ y - C.t₀) + max (K 1) 0 * ε) :=
        (RadiusAux.strictMono_wS s hs).monotone h1
    _ ≤ wS s (C.ψ y - C.t₀) + max (K 1) 0 * ε := by
        have := wS_le_add hs (le_add_of_nonneg_right
          (mul_nonneg (le_max_right (K 1) 0) hε) : C.ψ y - C.t₀ ≤ _)
        linarith
    _ ≤ (1 + max (K 1) 0) * ε := by linarith

/-- The constant bounding `r` on `Y`. -/
def Rmax (m : ℕ) : ℝ := Real.log (1 + Real.exp 1) ^ m

theorem r_le_Rmax (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {z : E n}
    (hz : z ∈ C.Y) : C.r m s z ≤ Rmax m := by
  rw [r_eq_wS C m hs.ne']
  have hz' := C.Y_def ▸ hz
  have ht : C.ψ z - C.t₀ ≤ 1 := by
    have := (abs_le.1 hz'.2.2).2; linarith [C.t₀_small, C.t₀_pos]
  exact pow_le_pow_left₀ (RadiusAux.wS_pos s _ hs).le
    (RadiusAux.wS_le_log_exp_upper s _ 1 hs hs1 ht) m

theorem r_pos (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (z : E n) : 0 < C.r m s z := by
  rw [r_eq_wS C m hs.ne']; exact pow_pos (RadiusAux.wS_pos s _ hs) m

/-- `A_s ≤ 1 + R vol(B(0, K₀))`. -/
theorem As2_le (F : CaseI n) {K : ℕ → ℝ} (hB : F.S.C.Bounded K) (m : ℕ) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (hadm : ∀ z ∈ F.S.C.Y, F.Jr z ≤ F.S.C.r m s z ^ pe n) :
    F.S.C.As2 m s 0 F.S.C.Y F.Jc 0 ≤
      ENNReal.ofReal (1 + Rmax m * (volume (ball (0 : E n) (K 0))).toReal) := by
  unfold Collar.As2
  have hYm : MeasurableSet F.S.C.Y := F.S.C.Y_compact.isClosed.measurableSet
  have hpt : ∀ z ∈ F.S.C.Y, ENNReal.ofReal (F.S.C.r m s z ^ ((0 : ℝ) - n)) *
      (‖F.Jc z‖ₑ ^ 2 + ‖(0 : E n → ℂ) z‖ₑ ^ 2) ≤ ENNReal.ofReal (Rmax m) := by
    intro z hz
    have hr := r_pos F.S.C m hs z
    have hJ0 := Jr_nonneg F z
    have hJc : ‖F.Jc z‖ₑ = ENNReal.ofReal (F.Jr z) := by
      rw [← ofReal_norm, CaseI.Jc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ0]
    rw [hJc, Pi.zero_apply, eNorm_zero, zero_pow two_ne_zero, add_zero, ← ENNReal.ofReal_pow hJ0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : F.Jr z ^ 2 ≤ (F.S.C.r m s z ^ pe n) ^ 2 := pow_le_pow_left₀ hJ0 (hadm z hz) 2
    have e : F.S.C.r m s z ^ ((0 : ℝ) - n) * (F.S.C.r m s z ^ pe n) ^ 2 = F.S.C.r m s z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      unfold pe; push_cast; ring_nf; exact Real.rpow_one _
    calc F.S.C.r m s z ^ ((0 : ℝ) - n) * F.Jr z ^ 2
        ≤ F.S.C.r m s z ^ ((0 : ℝ) - n) * (F.S.C.r m s z ^ pe n) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hr.le _)
      _ = F.S.C.r m s z := e
      _ ≤ Rmax m := r_le_Rmax F.S.C m hs hs1 hz
  have hsub : F.S.C.Y ⊆ ball (0 : E n) (K 0) := fun z hz =>
    hB.2.2.2.2.2.1 (F.S.C.Ωc_sub (Y_sub_Ωc F.S.C hz))
  have hRm : 0 ≤ Rmax m := pow_nonneg (Real.log_nonneg (by linarith [Real.add_one_le_exp 1])) _
  calc 1 + ∫⁻ z in F.S.C.Y, ENNReal.ofReal (F.S.C.r m s z ^ ((0 : ℝ) - n)) *
        (‖F.Jc z‖ₑ ^ 2 + ‖(0 : E n → ℂ) z‖ₑ ^ 2)
      ≤ 1 + ∫⁻ z in F.S.C.Y, ENNReal.ofReal (Rmax m) := add_le_add_right (setLIntegral_mono' hYm hpt) 1
    _ = 1 + ENNReal.ofReal (Rmax m) * volume F.S.C.Y := by rw [setLIntegral_const]
    _ ≤ 1 + ENNReal.ofReal (Rmax m) * volume (ball (0 : E n) (K 0)) := by
        gcongr
    _ = ENNReal.ofReal (1 + Rmax m * (volume (ball (0 : E n) (K 0))).toReal) := by
        rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hRm ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul hRm, ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.ofReal_one]

end LocalCalderon.Thm21.Geom.E7
