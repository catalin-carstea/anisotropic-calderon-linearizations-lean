module

public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.CollarD4Jets
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open LocalCalderon.Thm21
open Set

variable {n : ℕ}

/-- Uniform radius smallness over positive sweep parameters and all bounded collars. -/
theorem radius_small (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), ∀ y ∈ C.Y, C.r m s y < ε := by
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hε BG.W0_lt_one
  refine ⟨m₀, fun m hm s hs C y hy => ?_⟩
  rw [BG.Collar_r_eq C hs.1]
  calc
    _ ≤ BG.W0 ^ m := pow_le_pow_left₀ (RadiusAux.wS_pos s _ hs.1).le
      (BG.wS_le_W0 hs.1 hs.2 (D4Local.t_le_of_mem_Y C hy)) _
    _ ≤ BG.W0 ^ m₀ := pow_le_pow_of_le_one BG.W0_pos.le BG.W0_lt_one.le hm
    _ < ε := hm₀

/-- The inner annulus lies well inside the common normal radius once the dilation
power exceeds a threshold depending on the collar bounds. -/
theorem inner_radius_small (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → ∀ y ∈ C.Y, 3 * C.r m s y < C.R := by
  by_cases hK : 0 < K 0
  · obtain ⟨m₀, hm₀⟩ := radius_small (n := n) ((K 0)⁻¹ / 3) (by positivity)
    refine ⟨m₀, fun m hm s hs C hC y hy => ?_⟩
    have hR := hC.2.2.2.2.2.2.2.2.2.2.1
    linarith [hm₀ m hm s hs C y hy]
  · exact ⟨0, fun _ _ _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩

/-- Uniform smallness of (D r^{1/4}) in the uniform trace regime. -/
theorem absorption_radius_small (D : ℝ) (hD : 0 ≤ D) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), ∀ y ∈ C.Y,
        D * C.r m s y ^ (1 / 4 : ℝ) ≤ (2 : ℝ)⁻¹ := by
  let ρ : ℝ := (2 * (1 + D))⁻¹
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨m₀, hm₀⟩ := radius_small (n := n) (ρ ^ 4) (by positivity)
  refine ⟨m₀, fun m hm s hs C y hy => ?_⟩
  have hpow := Real.rpow_le_rpow (BG.Collar_r_pos C hs.1 y).le
    (hm₀ m hm s hs C y hy).le (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have hsimp : (ρ ^ 4) ^ (1 / 4 : ℝ) = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  rw [hsimp] at hpow
  calc
    _ ≤ D * ρ := mul_le_mul_of_nonneg_left hpow hD
    _ ≤ (2 : ℝ)⁻¹ := by
      rw [show D * ρ = D / (2 * (1 + D)) from rfl, div_le_iff₀ (by positivity)]
      linarith

/-- The smoothed radius is bounded below by the limiting radius. -/
theorem limiting_radius_le (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (y : E n) :
    C.r m 0 y ≤ C.r m s y := by
  rw [BG.Collar_r_eq C hs]
  simp [Collar.r, rS]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le
    (RadiusAux.le_wS s _ hs) (RadiusAux.wS_pos s _ hs).le) m

/-- One positive parameter puts every annulus with radius at least `ρ` strictly
above the lower tube face when its distance also exceeds twice the limiting radius. -/
theorem exists_radius_near_limit (C : Collar n) (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y, C.r m s y ≤ C.r m 0 y + ρ := by
  let s := min 1 (ρ / (m + 1 : ℝ))
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩
  refine ⟨s, hs, fun y hy => ?_⟩
  have hw : 0 < wS s (C.t y) := RadiusAux.wS_pos s _ hs.1
  have hb : wS s (C.t y) ≤ 1 :=
    (BG.wS_le_W0 hs.1 hs.2 (D4Local.t_le_of_mem_Y C hy)).trans BG.W0_lt_one.le
  have ha : 0 ≤ max (C.t y) 0 := le_max_right _ _
  have hab : max (C.t y) 0 ≤ wS s (C.t y) :=
    max_le (RadiusAux.le_wS s _ hs.1) hw.le
  have hws : wS s (C.t y) - max (C.t y) 0 ≤ s := by
    have hzero : wS s 0 ≤ s := by
      have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
      have h := mul_le_mul_of_nonneg_left hlog hs.1.le
      convert h using 1 <;> norm_num [wS]
    by_cases ht : C.t y ≤ 0
    · rw [max_eq_right ht]
      linarith [BG.wS_mono hs.1 ht]
    · rw [max_eq_left (le_of_not_ge ht)]
      linarith [BG.wS_sub_le hs.1 (le_of_not_ge ht)]
  have hpow : wS s (C.t y) ^ m - max (C.t y) 0 ^ m ≤
      (m : ℝ) * (wS s (C.t y) - max (C.t y) 0) := by
    let a := max (C.t y) 0
    let b := wS s (C.t y)
    generalize m = l
    change b ^ l - a ^ l ≤ (l : ℝ) * (b - a)
    induction l with
    | zero => simp
    | succ l ih =>
      have hab' : 0 ≤ b - a := sub_nonneg.2 hab
      have h1 : (b - a) * b ^ l ≤ (b - a) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hw.le hb) hab'
      have h2 : a * (b ^ l - a ^ l) ≤ 1 * ((l : ℝ) * (b - a)) :=
        mul_le_mul (hab.trans hb) ih (sub_nonneg.2 (pow_le_pow_left₀ ha hab l)) zero_le_one
      rw [show b ^ (l + 1) - a ^ (l + 1) =
        (b - a) * b ^ l + a * (b ^ l - a ^ l) by ring, Nat.cast_succ]
      linarith

  rw [BG.Collar_r_eq C hs.1]
  simp [Collar.r, rS]
  have hstep : (m : ℝ) * s ≤ ρ := by
    have hle : s ≤ ρ / (m + 1 : ℝ) := min_le_right _ _
    have := (le_div_iff₀ (by positivity)).1 hle
    nlinarith [hs.1]
  linarith [mul_le_mul_of_nonneg_left hws (Nat.cast_nonneg (α := ℝ) m)]

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.inner_radius_small
#print axioms LocalCalderon.Thm21.Geom.Trace.absorption_radius_small

#print axioms LocalCalderon.Thm21.Geom.Trace.exists_radius_near_limit
