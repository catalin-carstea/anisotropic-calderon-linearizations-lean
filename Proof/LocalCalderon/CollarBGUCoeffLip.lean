module

public import Proof.LocalCalderon.CollarBGUChristoffel
import Proof.LocalCalderon.CollarBridge
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open Set
open scoped ContDiff
open LocalCalderon.Thm21
variable {n : ℕ}

/-- A coordinate derivative bound gives an operator norm bound on Euclidean space. -/
theorem operator_norm_le_of_axis_bound (L : E n →L[ℝ] ℝ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ i, |L (axis i)| ≤ D) : ‖L‖ ≤ (n : ℝ) * D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hD)
  intro v
  rw [LocalCalderon.Thm21.Geom.BG.apply_eq_sum_axis]
  rw [Real.norm_eq_abs]
  calc
    |∑ i, v i * L (axis i)| ≤ (n : ℝ) * (‖v‖ * D) := by
      apply D1.cc_abs_sum_le
      intro i
      exact D1.cc_abs_mul_le (D1.cc_abs_apply_le v i) (h i)
    _ = ((n : ℝ) * D) * ‖v‖ := by ring

/-- A directional derivative bound controls changes on the unit ball. -/
theorem coeff_difference_bound (f : E n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hdiff : ∀ x ∈ Metric.ball (0 : E n) 1, DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Metric.ball (0 : E n) 1, ∀ i, |d1 f i x| ≤ D)
    {x y : E n} (hx : x ∈ Metric.ball (0 : E n) 1) (hy : y ∈ Metric.ball (0 : E n) 1) :
    |f y - f x| ≤ ((n : ℝ) * D) * ‖y - x‖ := by
  have h := (convex_ball (0 : E n) 1).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz => operator_norm_le_of_axis_bound (fderiv ℝ f z) D hD (hderiv z hz)) hx hy
  simpa [Real.norm_eq_abs] using h

/-- Uniform variation of the Christoffel coefficients in the base point. -/
theorem christoffel_difference_bound (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ)
    (k : MetricField n)
    (hsmooth : ∀ a b, ContDiffOn ℝ ∞ (fun ξ => k ξ a b) (Metric.ball 0 1))
    (hsymm : ∀ ξ ∈ Metric.ball (0 : E n) 1, (k ξ).IsSymm)
    (hell : ∀ ξ ∈ Metric.ball (0 : E n) 1, ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k ξ v v)
    (hbound : ∀ j a b, ∀ ξ ∈ Metric.ball (0 : E n) 1,
      ‖iteratedFDeriv ℝ j (fun ξ => k ξ a b) ξ‖ ≤ B j)
    {x y : E n} (hx : x ∈ Metric.ball (0 : E n) 1) (hy : y ∈ Metric.ball (0 : E n) 1)
    (i j l : Fin n) :
    |christoffel k y i j l - christoffel k x i j l| ≤
      ((n : ℝ) * (1 + |D1.ccDΓB n (jetConstant Λ B)|)) * ‖y - x‖ := by
  let D : ℝ := 1 + |D1.ccDΓB n (jetConstant Λ B)|
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply coeff_difference_bound _ D hD _ _ hx hy
  · intro z hz
    have h := metric_jet_bound Λ B hΛ k hsmooth hsymm hell hbound hz
    exact D1.cc_christoffel_differentiableAt k z h.1 h.2.1 i j l
  · intro z hz a
    have h := (christoffel_bounds Λ B hΛ k hsmooth hsymm hell hbound hz i j l a).2
    apply h.trans
    dsimp [D]
    linarith [le_abs_self (D1.ccDΓB n (jetConstant Λ B))]

end LocalCalderon.Thm21.Geom.BG
