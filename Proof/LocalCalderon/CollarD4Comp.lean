module

public import Proof.LocalCalderon.CollarD4Euclid
import Proof.LocalCalderon.CollarD1Radius
import Mathlib

/-! # D4: comparison of `r`, `β`, `t` on Euclidean balls about points of `Y` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set Metric MeasureTheory
open scoped ContDiff ENNReal
variable {n : ℕ}

/-- The upper ellipticity constant of the convexified metric, `1 ≤ Lg`. -/
def Lg (n : ℕ) (K : ℕ → ℝ) : ℝ := (n : ℝ) ^ 2 * |K 0| * Real.exp (2 * K 0 ^ 2) + 1

/-- The lower constant `β ≥ m c₁` on the band. -/
def cβ : ℝ := 1 / (1 + Real.log (1 + Real.exp (1 / 16)))

theorem cβ_pos : 0 < cβ := by
  have := RadiusAux.log_exp_add_one_pos (1 / 16 : ℝ)
  unfold cβ; positivity

theorem K0_pos (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) : 0 < K 0 :=
  lt_of_lt_of_le C.ε_pos hC.2.2.2.2.2.2.1

theorem one_le_Lg' (K : ℕ → ℝ) : 1 ≤ Lg n K := by
  unfold Lg
  have : 0 ≤ (n : ℝ) ^ 2 * |K 0| * Real.exp (2 * K 0 ^ 2) := by positivity
  linarith

theorem one_le_Lg {K : ℕ → ℝ} (_hK : 0 < K 0) : 1 ≤ Lg n K := one_le_Lg' K

theorem g_upper (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {x : E n} (hx : x ∈ C.Ω)
    (v : E n) : gIn C.g x v v ≤ Lg n K * ‖v‖ ^ 2 := by
  have h := (collar_metric_elliptic K (K0_pos C hC) C hC hx v).2
  unfold Lg
  have h2 : (n : ℝ) ^ 2 * K 0 * Real.exp (2 * K 0 ^ 2) ≤
      (n : ℝ) ^ 2 * |K 0| * Real.exp (2 * K 0 ^ 2) := by
    gcongr; exact le_abs_self _
  nlinarith [sq_nonneg ‖v‖, mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖)]

theorem beta_ge (C : Collar n) {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {x : E n}
    (ht : C.t x ≤ 1 / 16) : (m : ℝ) * cβ ≤ C.β m s x := by
  rw [D1.β_eq C m hs]
  have h := RadiusAux.logSlope_uniform_lower_bound s (C.ψ x - C.t₀) (1 / 16) hs hs1 ht
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)

theorem psi_fderiv_le (C : Collar n) {Λ : ℝ} (hΛ : 0 < Λ) {x : E n} (hx : x ∈ (C.Ωc : Set (E n)))
    (hup : ∀ v : E n, gIn C.g x v v ≤ Λ * ‖v‖ ^ 2) : ‖fderiv ℝ C.ψ x‖ ≤ Real.sqrt Λ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have he : gInner C.g x (gradVec C.g C.ψ x) (gradVec C.g C.ψ x) = 1 := C.eikonal _ hx
  have hh : (fderiv ℝ C.ψ x v) ^ 2 ≤ Λ * ‖v‖ ^ 2 := by
    have := BG.sq_fderiv_le C.g C.ψ x (D1.posDef_g C hx) v
    rw [he, one_mul] at this
    exact this.trans (hup v)
  have hroot := Real.sqrt_le_sqrt hh
  simpa only [Real.sqrt_mul hΛ.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs,
    Real.norm_eq_abs] using hroot

/-- `ψ` is `√Λ`-Lipschitz on a Euclidean ball about a point of `Y`. -/
theorem t_diff_le (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K) {y : E n} (hy : y ∈ C.Y)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : Real.sqrt (Lg n K) * ρ < 2 * C.R) {x : E n}
    (hx : x ∈ Metric.ball y ρ) : |C.t x - C.t y| ≤ Real.sqrt (Lg n K) * ‖x - y‖ := by
  have hΛ : 0 < Lg n K := lt_of_lt_of_le one_pos (one_le_Lg (K0_pos C hC))
  have hball := euclid_ball_in_collar C hΛ (fun x hx v => g_upper C hC hx v) hy hρ0 hρ
  have hyc : y ∈ (C.Ωc : Set (E n)) := by rw [C.Y_def] at hy; exact hy.1
  have hMVT := (convex_ball y ρ).norm_image_sub_le_of_norm_fderiv_le
    (f := C.ψ) (C := Real.sqrt (Lg n K))
    (fun z hz => (D1.contDiffAt_ψ C (hball z hz).1).differentiableAt (by simp))
    (fun z hz => psi_fderiv_le C hΛ (hball z hz).1
      (fun v => g_upper C hC (C.Ωc_sub (hball z hz).1) v))
    (mem_ball_self hρ0) hx
  simpa [Collar.t, Real.norm_eq_abs] using hMVT

end LocalCalderon.Thm21.Geom.D4Local
