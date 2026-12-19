module

public import Proof.LocalCalderon.CollarD5Seed
import Mathlib

/-! Increasing dependence of the moving front radius and the separated starting face. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set LocalCalderon.Thm21 D4X D4Local D1
open scoped ENNReal
variable {n : ℕ}

/-- Monotonicity of the short-ray domains under an increase of the slice parameter. -/
theorem ray_domain_mono (C : Collar n) (m : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (y : E n) :
    Ioc 0 (10 * C.z m s y) ∩ Iio (2 * C.R) ⊆ Ioc 0 (10 * C.z m t y) ∩ Iio (2 * C.R) := by
  have hr := cc_r_pos C m hs y
  have hz : C.z m s y ≤ C.z m t y :=
    Real.rpow_le_rpow hr.le (cc_r_mono C m hs hst y) (by norm_num)
  exact inter_subset_inter (Ioc_subset_Ioc_right (by linarith)) Subset.rfl

/-- The level radii increase when the positive scale increases. -/
theorem front_radius_lt (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, s < t →
      ∀ (C : Collar n), C.Bounded K → ∀ y ∈ C.Y, ∀ u, gIn C.g y u u = 1 →
      ∀ a ∈ Ioc 0 (10 * C.z m s y) ∩ Iio (2 * C.R),
      ∀ b ∈ Ioc 0 (10 * C.z m t y) ∩ Iio (2 * C.R),
      C.ell m s (ray C y u a, y) = 1 / 2 → C.ell m t (ray C y u b, y) = 1 / 2 →
      a < b := by
  obtain ⟨mp, hP⟩ := distance_param_strict_near (n := n) K
  obtain ⟨mr, hR⟩ := ray_ell_strict_mono (n := n) K
  refine ⟨1 + mp + mr, fun m hm s hs t ht hst C hC y hy u hu a ha b hb he₁ he₂ => ?_⟩
  have he := hP m (by omega) s hs C hC (by omega) (ray C y u a, y)
    (ray_pair_near hy hu ha.1.1 ha.2 ha.1.2) t hst
  rw [he₁, ← he₂] at he
  exact (hR m (by omega) t ht C hC y hy u hu).lt_iff_lt
    (ray_domain_mono C m hs.1 hst.le y ha) hb |>.1 he

/-- Softplus is strictly above the positive part of its argument on positive slices. -/
theorem t_lt_softplus {s t : ℝ} (hs : 0 < s) : t < wS s t := by
  have hlog : t / s < Real.log (1 + Real.exp (t / s)) := by
    have hh := Real.log_lt_log (Real.exp_pos (t / s)) (lt_one_add (Real.exp (t / s)))
    rwa [Real.log_exp] at hh
  rw [wS, mul_comm]
  exact (div_lt_iff₀ hs).1 hlog

theorem half_lt_initial_softplus {t : ℝ} (ht : -1 / 16 ≤ t) : 1 / 2 < wS 1 t := by
  rw [wS, one_mul, div_one]
  by_cases h : t ≤ 0
  · have he := (Real.exp_le_one_iff.mpr h : Real.exp t ≤ 1)
    have hlog := Real.log_le_log (show 0 < 2 * Real.exp t by positivity)
      (show 2 * Real.exp t ≤ 1 + Real.exp t by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith only [hlog, ht, Real.log_two_gt_d9]
  · have he := Real.one_le_exp_iff.mpr (le_of_not_ge h)
    have hlog := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
      (show 2 ≤ 1 + Real.exp t by linarith)
    linarith only [hlog, Real.log_two_gt_d9]

/-- The starting face and the positive-depth lateral region both lie in the
already prescribed separation zone. -/
theorem front_radius_above_dstar {C : Collar n} {m : ℕ} {s : ℝ} (hs : 0 < s)
    {y : E n} (hy : y ∈ C.Y) (hseed : s = 1 ∨ C.t₀ / 2 ≤ C.t y)
    {τ : ℝ} (hτ : C.r m s y / 3 < τ) : C.dstar m < τ := by
  have ht₀ := C.t₀_pos
  have hw : C.t₀ / 2 ≤ wS s (C.t y) := by
    rcases hseed with rfl | hypos
    · have ht := (abs_le.mp ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).2.2).1
      have hty : -1 / 16 ≤ C.t y := by unfold Collar.t; linarith [C.t₀_small]
      linarith [half_lt_initial_softplus hty, C.t₀_small]
    · exact hypos.trans (t_lt_softplus hs).le
  have hp : (C.t₀ / 2) ^ m ≤ C.r m s y := by
    rw [BG.Collar_r_eq C hs]
    exact pow_le_pow_left₀ (by positivity) hw _
  have hpos : 0 < (C.t₀ / 2) ^ m := by positivity
  unfold Collar.dstar
  linarith

end LocalCalderon.Thm21.Geom
