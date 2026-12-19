module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open MeasureTheory

/-- Pointwise estimate from the real part of the transition test. The variables
`P` and `j` represent `χ √w₀` and `√w₀ |Dχ|`. The tested cutoff
`ψ = χ √w₀ ξ₁` satisfies `0 ≤ ψ ≤ P`. -/
theorem caccioppoli_transition_pointwise {lam Λ L B C ψ P j z G U F T : ℝ}
    (hlam : 0 < lam) (_hΛ : 0 ≤ Λ) (_hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hψ : 0 ≤ ψ) (hψP : ψ ≤ P) (hz : 0 < z) (hz₁ : z ≤ 1)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hF : 0 ≤ F)
    (hT : T ≤ 2 * Λ * ψ * G * (L * (P / z) + j) * U +
      ψ ^ 2 * (F * U + B * G * U + C * U ^ 2)) :
    T ≤ lam / 2 * (ψ * G) ^ 2 +
      (8 * Λ ^ 2 * L ^ 2 / lam + 2 * B ^ 2 / lam + C + 1 / 2) * (P / z * U) ^ 2 +
      (8 * Λ ^ 2 / lam) * (j * U) ^ 2 + (1 / 2 : ℝ) * (P * z * F) ^ 2 := by
  let x := ψ * G
  let y := P / z * U
  let w := j * U
  let v := P * z * F
  have hP : 0 ≤ P := hψ.trans hψP
  have hY : 0 ≤ y := by dsimp [y]; positivity
  have hψz : ψ ≤ P / z := by
    apply hψP.trans
    rw [le_div_iff₀ hz]
    exact mul_le_of_le_one_right hP hz₁
  have hψU : ψ * U ≤ y := mul_le_mul_of_nonneg_right hψz hU
  have hsqY : (ψ * U) ^ 2 ≤ y ^ 2 :=
    pow_le_pow_left₀ (by positivity) hψU _
  have hyoung (a b : ℝ) : a * b ≤ lam / 8 * a ^ 2 + 2 / lam * b ^ 2 := by
    apply (mul_le_mul_iff_right₀ hlam).mp
    have h : lam * (lam / 8 * a ^ 2 + 2 / lam * b ^ 2) =
        (lam * a) ^ 2 / 8 + 2 * b ^ 2 := by
      field_simp
    rw [h]
    nlinarith only [sq_nonneg (lam * a - 4 * b)]
  have h₁ := hyoung x (2 * Λ * L * y)
  have h₂ := hyoung x (2 * Λ * w)
  have h₃ := hyoung x (B * y)
  have hforce : ψ ^ 2 * (F * U) ≤ (y ^ 2 + v ^ 2) / 2 := by
    have hψ₂ := pow_le_pow_left₀ hψ hψP 2
    have hmul := mul_le_mul_of_nonneg_right hψ₂ (mul_nonneg hF hU)
    have he : P ^ 2 * (F * U) = y * v := by
      dsimp [y, v]
      field_simp
    rw [he] at hmul
    nlinarith only [hmul, sq_nonneg (y - v)]
  have hlower : ψ ^ 2 * (B * G * U) ≤ x * (B * y) := by
    calc
      _ = (x * B) * (ψ * U) := by dsimp [x]; ring
      _ ≤ (x * B) * y := mul_le_mul_of_nonneg_left hψU (by dsimp [x]; positivity)
      _ = _ := by ring
  have hmass : ψ ^ 2 * (C * U ^ 2) ≤ C * y ^ 2 := by
    calc
      _ = C * (ψ * U) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqY hC
  have hcross : 2 * Λ * ψ * G * (L * (P / z) + j) * U =
      x * (2 * Λ * L * y) + x * (2 * Λ * w) := by dsimp [x, y, w]; ring
  rw [hcross, mul_add, mul_add] at hT
  change T ≤ lam / 2 * x ^ 2 +
    (8 * Λ ^ 2 * L ^ 2 / lam + 2 * B ^ 2 / lam + C + 1 / 2) * y ^ 2 +
    (8 * Λ ^ 2 / lam) * w ^ 2 + (1 / 2 : ℝ) * v ^ 2
  have hx : 0 ≤ lam / 8 * x ^ 2 := by positivity
  linear_combination hT + h₁ + h₂ + h₃ + hforce + hlower + hmass + hx


/-- Integrate the transition test and absorb its gradient error. `E` is the real
principal energy density and `T` consists of the source, cutoff and lower-order
terms of the same test. Their integral equality is the weak PDE with test
`χ² w₀ ξ₁² conj H`. The variable scale `z` remains inside the integrals. -/
theorem caccioppoli_transition {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {lam Λ L B C : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    {ψ P j z G U F E T : X → ℝ}
    (hweights : ∀ᵐ x ∂μ, 0 ≤ ψ x ∧ ψ x ≤ P x ∧ 0 < z x ∧ z x ≤ 1 ∧
      0 ≤ G x ∧ 0 ≤ U x ∧ 0 ≤ F x)
    (hEll : ∀ᵐ x ∂μ, lam * (ψ x * G x) ^ 2 ≤ E x)
    (hterms : ∀ᵐ x ∂μ,
      T x ≤ 2 * Λ * ψ x * G x * (L * (P x / z x) + j x) * U x +
        ψ x ^ 2 * (F x * U x + B * G x * U x + C * U x ^ 2))
    (hE : Integrable E μ) (hT : Integrable T μ)
    (hG : Integrable (fun x => (ψ x * G x) ^ 2) μ)
    (hU : Integrable (fun x => (P x / z x * U x) ^ 2) μ)
    (hJ : Integrable (fun x => (j x * U x) ^ 2) μ)
    (hF : Integrable (fun x => (P x * z x * F x) ^ 2) μ)
    (htest : (∫ x, E x ∂μ) = (∫ x, T x ∂μ)) :
    ∫ x, (ψ x * G x) ^ 2 ∂μ ≤
      (2 / lam) * ((8 * Λ ^ 2 * L ^ 2 / lam + 2 * B ^ 2 / lam + C + 1 / 2) *
        (∫ x, (P x / z x * U x) ^ 2 ∂μ) +
        (8 * Λ ^ 2 / lam) * (∫ x, (j x * U x) ^ 2 ∂μ) +
        (1 / 2 : ℝ) * ∫ x, (P x * z x * F x) ^ 2 ∂μ) := by
  let c₁ := 8 * Λ ^ 2 * L ^ 2 / lam + 2 * B ^ 2 / lam + C + 1 / 2
  let c₂ := 8 * Λ ^ 2 / lam
  have hpoint : ∀ᵐ x ∂μ, T x ≤ lam / 2 * (ψ x * G x) ^ 2 +
      c₁ * (P x / z x * U x) ^ 2 + c₂ * (j x * U x) ^ 2 +
      (1 / 2 : ℝ) * (P x * z x * F x) ^ 2 := by
    filter_upwards [hweights, hterms] with x hx ht
    exact caccioppoli_transition_pointwise hlam hΛ hL hB hC
      hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2 ht
  let f₁ := fun x => lam / 2 * (ψ x * G x) ^ 2
  let f₂ := fun x => c₁ * (P x / z x * U x) ^ 2
  let f₃ := fun x => c₂ * (j x * U x) ^ 2
  let f₄ := fun x => (1 / 2 : ℝ) * (P x * z x * F x) ^ 2
  have hi₁ : Integrable f₁ μ := hG.const_mul _
  have hi₂ : Integrable f₂ μ := hU.const_mul _
  have hi₃ : Integrable f₃ μ := hJ.const_mul _
  have hi₄ : Integrable f₄ μ := hF.const_mul _
  have hsub : (∫ x, T x ∂μ) ≤ ∫ x, (f₁ + f₂ + f₃ + f₄) x ∂μ :=
    integral_mono_ae hT (((hi₁.add hi₂).add hi₃).add hi₄) hpoint
  have hlow := integral_mono_ae (hG.const_mul lam) hE hEll
  simp only [integral_const_mul] at hlow
  have hsum₁ := integral_add ((hi₁.add hi₂).add hi₃) hi₄
  have hsum₂ := integral_add (hi₁.add hi₂) hi₃
  have hsum₃ := integral_add hi₁ hi₂
  simp only [Pi.add_apply] at hsum₁ hsum₂ hsum₃ hsub
  rw [hsum₁, hsum₂, hsum₃] at hsub
  dsimp [f₁, f₂, f₃, f₄] at hsub
  simp only [integral_const_mul] at hsub
  unfold c₁ c₂ at hsub
  rw [htest] at hlow
  apply (mul_le_mul_iff_right₀ hlam).mp
  have hmul : lam * (2 / lam) = 2 := by field_simp
  rw [← mul_assoc, hmul]
  linarith

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.caccioppoli_transition_pointwise
#print axioms LocalCalderon.Thm21.Geom.Trace.caccioppoli_transition
