module

public import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.CarlemanCalculus
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set
open scoped ContDiff
open LocalCalderon.Carleman

private theorem poincare_real {n : ℕ} (i : Fin n) (y : E n) {r : ℝ} (hr : 0 ≤ r)
    {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ Metric.closedBall y r) :
    (∫ x, u x ^ 2) ≤ 4 * r ^ 2 * ∫ x, pd i u x ^ 2 := by
  let a : E n → ℝ := fun x => (EuclideanSpace.proj i : E n →L[ℝ] ℝ) x - y i
  have ha : ContDiff ℝ ∞ a := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff.sub contDiff_const
  have had : ∀ x, pd i a x = 1 := by
    intro x
    have hd := ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (y i)
    rw [pd, hd.fderiv]
    change EuclideanSpace.single i (1 : ℝ) i = 1
    simp
  have hab : ∀ x ∈ Metric.closedBall y r, |a x| ≤ r := by
    intro x hx
    calc
      |a x| = ‖(x - y) i‖ := rfl
      _ ≤ ‖x - y‖ := PiLp.norm_apply_le _ _
      _ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  let v : E n → ℝ := pd i u
  have hv : ContDiff ℝ ∞ v := contDiff_pd hu
  have hvc : HasCompactSupport v := hasCompactSupport_pd hc
  have hu2 : Integrable (fun x => u x ^ 2) :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hc.mul_left (f := u))
  have hv2 : Integrable (fun x => v x ^ 2) :=
    (hv.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hvc.mul_left (f := v))
  have huv : Integrable (fun x => 2 * a x * u x * v x) :=
    (((continuous_const.mul ha.continuous).mul hu.continuous).mul hv.continuous).integrable_of_hasCompactSupport
      hvc.mul_left
  have hz : (∫ x, u x ^ 2 + 2 * a x * u x * v x) = 0 := by
    have he : (fun x => u x ^ 2 + 2 * a x * u x * v x) =
        pd i (fun x => a x * (u x * u x)) := by
      funext x
      rw [pd_mul ha (hu.mul hu), had, pd_mul hu hu]
      dsimp [v]
      ring
    rw [he]
    exact integral_pd_eq_zero (ha.mul (hu.mul hu)) hc.mul_left.mul_left
  rw [integral_add hu2 huv] at hz
  have hpt : ∀ x, -(2 * a x * u x * v x) ≤ (1 / 2 : ℝ) * u x ^ 2 + 2 * r ^ 2 * v x ^ 2 := by
    intro x
    by_cases h : u x = 0
    · simp only [h, mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, neg_zero]
      positivity
    have habx := hab x (hs (subset_tsupport u h))
    have hh : |a x| * (|u x| * |v x|) ≤ r * (|u x| * |v x|) :=
      mul_le_mul_of_nonneg_right habx (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    calc
      -(2 * a x * u x * v x) ≤ |2 * a x * u x * v x| := neg_le_abs _
      _ ≤ 2 * r * |u x| * |v x| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith
      _ ≤ _ := by
        nlinarith [sq_nonneg (|u x| - 2 * r * |v x|), sq_abs (u x), sq_abs (v x)]
  have hh := integral_mono huv.neg ((hu2.const_mul _).add (hv2.const_mul _)) hpt
  change (∫ x, -(2 * a x * u x * v x)) ≤
    (∫ x, (1 / 2 : ℝ) * u x ^ 2 + 2 * r ^ 2 * v x ^ 2) at hh
  rw [integral_neg, integral_add (hu2.const_mul _) (hv2.const_mul _),
    integral_const_mul, integral_const_mul] at hh
  linarith

/-- Poincaré estimate in a single coordinate, obtained by integrating the derivative of
`(xᵢ - yᵢ) ‖u(x)‖²`. -/
theorem poincare_ball_coordinate {n : ℕ} (i : Fin n) (y : E n) {r : ℝ} (hr : 0 ≤ r)
    {u : E n → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ Metric.closedBall y r) :
    (∫ x, ‖u x‖ ^ 2) ≤ 4 * r ^ 2 * ∫ x, ‖d1 u i x‖ ^ 2 := by
  let re : E n → ℝ := fun x => (u x).re
  let im : E n → ℝ := fun x => (u x).im
  have hRe : ContDiff ℝ ∞ re := Complex.reCLM.contDiff.comp hu
  have hIm : ContDiff ℝ ∞ im := Complex.imCLM.contDiff.comp hu
  have hcRe : HasCompactSupport re := hc.comp_left Complex.zero_re
  have hcIm : HasCompactSupport im := hc.comp_left Complex.zero_im
  have hsr : tsupport re ⊆ Metric.closedBall y r :=
    (tsupport_comp_subset Complex.zero_re u).trans hs
  have hsi : tsupport im ⊆ Metric.closedBall y r :=
    (tsupport_comp_subset Complex.zero_im u).trans hs
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdr : ∀ x, (d1 u i x).re = pd i re x := by
    intro x
    have h := (Complex.reCLM.hasFDerivAt.comp x
      ((hu.differentiable (by simp)) x).hasFDerivAt).fderiv
    exact (congrArg (fun a : E n →L[ℝ] ℝ => a (axis i)) h).symm
  have hdi : ∀ x, (d1 u i x).im = pd i im x := by
    intro x
    have h := (Complex.imCLM.hasFDerivAt.comp x
      ((hu.differentiable (by simp)) x).hasFDerivAt).fderiv
    exact (congrArg (fun a : E n →L[ℝ] ℝ => a (axis i)) h).symm
  have integrable_sq {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      Integrable (fun x => f x ^ 2) :=
    (hf.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [pow_two] using hfc.mul_left (f := f))
  simp only [hnorm, hdr, hdi]
  change (∫ x, re x ^ 2 + im x ^ 2) ≤ _
  rw [integral_add (integrable_sq hRe hcRe) (integrable_sq hIm hcIm),
    integral_add (integrable_sq (contDiff_pd hRe) (hasCompactSupport_pd hcRe))
      (integrable_sq (contDiff_pd hIm) (hasCompactSupport_pd hcIm)), mul_add]
  exact add_le_add (poincare_real i y hr hRe hcRe hsr) (poincare_real i y hr hIm hcIm hsi)

end LocalCalderon.Thm21.Inhom
