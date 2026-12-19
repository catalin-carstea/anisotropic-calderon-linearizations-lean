module

public import Proof.LocalCalderon.CollarCurv
import Mathlib

/-! # D4 support for `metric_error`: generic tensor-norm and Christoffel-difference bounds -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {n : ℕ}

namespace D1

theorem cc_tn2_le {h : Matrix (Fin n) (Fin n) ℝ} {D : Fin n → Fin n → ℝ} {a τ : ℝ}
    (ha : ∀ i j, |h i j| ≤ a) (hD : ∀ i j, |D i j| ≤ τ) (ha0 : 0 ≤ a) (hτ0 : 0 ≤ τ) :
    tn2 h D ≤ n ^ 2 * a * τ := by
  unfold tn2
  have hS : |∑ i, ∑ j, ∑ a', ∑ b, h i a' * h j b * D i j * D a' b| ≤
      n * (n * (n * (n * (a * a * τ * τ)))) :=
    cc_abs_sum_le fun i => cc_abs_sum_le fun j => cc_abs_sum_le fun _ => cc_abs_sum_le fun _ =>
      cc_abs_mul_le (cc_abs_mul_le (cc_abs_mul_le (ha _ _) (ha _ _)) (hD _ _)) (hD _ _)
  have e : (n : ℝ) * (n * (n * (n * (a * a * τ * τ)))) = (n ^ 2 * a * τ) ^ 2 := by ring
  rw [e] at hS
  calc Real.sqrt _ ≤ Real.sqrt ((n ^ 2 * a * τ) ^ 2) :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans hS)
    _ = _ := Real.sqrt_sq (by positivity)

theorem cc_tn3_le {A B C : Matrix (Fin n) (Fin n) ℝ} {T : Fin n → Fin n → Fin n → ℝ}
    {a b c M τ : ℝ} (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b)
    (hC : ∀ i j, |C i j| ≤ c) (hT : ∀ i j k, |T i j k| ≤ τ) (hM : a * b * c ≤ M ^ 2)
    (hM0 : 0 ≤ M) (hτ0 : 0 ≤ τ) : tn3 A B C T ≤ n ^ 3 * M * τ := by
  unfold tn3
  have hS : |∑ i, ∑ j, ∑ k, ∑ i', ∑ j', ∑ k',
      A i i' * B j j' * C k k' * T i j k * T i' j' k'| ≤
      n * (n * (n * (n * (n * (n * (a * b * c * τ * τ)))))) :=
    cc_abs_sum_le fun _ => cc_abs_sum_le fun _ => cc_abs_sum_le fun _ =>
      cc_abs_sum_le fun _ => cc_abs_sum_le fun _ => cc_abs_sum_le fun _ =>
      cc_abs_mul_le (cc_abs_mul_le (cc_abs_mul_le (cc_abs_mul_le (hA _ _) (hB _ _)) (hC _ _))
        (hT _ _ _)) (hT _ _ _)
  have h2 : (n : ℝ) * (n * (n * (n * (n * (n * (a * b * c * τ * τ)))))) ≤ (n ^ 3 * M * τ) ^ 2 := by
    have : a * b * c * τ * τ ≤ M ^ 2 * τ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hM (sq_nonneg τ)
      nlinarith
    have hn : (0 : ℝ) ≤ (n : ℝ) ^ 6 := by positivity
    have e : (n : ℝ) * (n * (n * (n * (n * (n * (a * b * c * τ * τ)))))) =
        (n : ℝ) ^ 6 * (a * b * c * τ * τ) := by ring
    rw [e]
    calc (n : ℝ) ^ 6 * (a * b * c * τ * τ) ≤ (n : ℝ) ^ 6 * (M ^ 2 * τ ^ 2) :=
          mul_le_mul_of_nonneg_left this hn
      _ = _ := by ring
  calc Real.sqrt _ ≤ Real.sqrt ((n ^ 3 * M * τ) ^ 2) :=
        Real.sqrt_le_sqrt ((le_abs_self _).trans (hS.trans h2))
    _ = _ := Real.sqrt_sq (by positivity)

/-- Difference of Christoffel symbols from bounds on the inverse difference and on the
derivative difference. -/
theorem cc_christoffel_diff_bound {G₀ G₁ : MetricField n} {x : E n} {B u Dd : ℝ}
    (hΔ : ∀ k l, |(G₁ x)⁻¹ k l - (G₀ x)⁻¹ k l| ≤ u)
    (hD1 : ∀ a b c, |d1 (fun z => G₁ z a b) c x| ≤ B) (hI0 : ∀ a b, |(G₀ x)⁻¹ a b| ≤ B)
    (hDd : ∀ a b c, |d1 (fun z => G₁ z a b) c x - d1 (fun z => G₀ z a b) c x| ≤ Dd)
    (k i j : Fin n) :
    |christoffel G₁ x k i j - christoffel G₀ x k i j| ≤ n * (u * (3 * B) + B * (3 * Dd)) := by
  unfold christoffel
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine cc_abs_half_le (cc_abs_sum_le fun l => ?_)
  set S1 := d1 (fun z => G₁ z j l) i x + d1 (fun z => G₁ z i l) j x - d1 (fun z => G₁ z i j) l x
  set S0 := d1 (fun z => G₀ z j l) i x + d1 (fun z => G₀ z i l) j x - d1 (fun z => G₀ z i j) l x
  have e : (G₁ x)⁻¹ k l * S1 - (G₀ x)⁻¹ k l * S0 =
      ((G₁ x)⁻¹ k l - (G₀ x)⁻¹ k l) * S1 + (G₀ x)⁻¹ k l * (S1 - S0) := by ring
  rw [e]
  have hS1 : |S1| ≤ 3 * B := cc_abs3_le (hD1 _ _ _) (hD1 _ _ _) (hD1 _ _ _)
  have hS : |S1 - S0| ≤ 3 * Dd := by
    have e2 : S1 - S0 = (d1 (fun z => G₁ z j l) i x - d1 (fun z => G₀ z j l) i x) +
        (d1 (fun z => G₁ z i l) j x - d1 (fun z => G₀ z i l) j x) -
        (d1 (fun z => G₁ z i j) l x - d1 (fun z => G₀ z i j) l x) := by
      simp only [S1, S0]; ring
    rw [e2]; exact cc_abs3_le (hDd _ _ _) (hDd _ _ _) (hDd _ _ _)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (cc_abs_mul_le (hΔ k l) hS1) (cc_abs_mul_le (hI0 k l) hS)

theorem cc_d1_mul3_bound {f g h : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) {F G H : ℝ}
    (hf0 : |f x| ≤ F) (hf1 : ∀ c, |d1 f c x| ≤ F) (hg0 : |g x| ≤ G) (hg1 : ∀ c, |d1 g c x| ≤ G)
    (hh0 : |h x| ≤ H) (hh1 : ∀ c, |d1 h c x| ≤ H) (c : Fin n) :
    |d1 (fun z => f z * g z * h z) c x| ≤ 3 * (F * G * H) := by
  have hfg : DifferentiableAt ℝ (fun z => f z * g z) x := hf.mul hg
  rw [cc_d1_mul hfg hh, cc_d1_mul hf hg]
  have t1 := cc_abs_mul_le (cc_abs_mul_le (hf1 c) hg0) hh0
  have t2 := cc_abs_mul_le (cc_abs_mul_le hf0 (hg1 c)) hh0
  have t3 := cc_abs_mul_le (cc_abs_mul_le hf0 hg0) (hh1 c)
  have e : (d1 f c x * g x + f x * d1 g c x) * h x + f x * g x * d1 h c x =
      d1 f c x * g x * h x + f x * d1 g c x * h x + f x * g x * d1 h c x := by ring
  rw [e]
  rw [abs_le] at t1 t2 t3 ⊢
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2]

end D1
end LocalCalderon.Thm21.Geom
