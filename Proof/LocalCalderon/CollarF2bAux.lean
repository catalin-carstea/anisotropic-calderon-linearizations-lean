module
public import Mathlib

/-! # F2b: measure-theoretic and scalar auxiliaries -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.F2b
open Set MeasureTheory Filter
open scoped ENNReal

/-- Cauchy–Schwarz for lower Lebesgue integrals of arbitrary (not necessarily measurable)
functions: `∫⁻ f ≤ μ(univ)^{1/2} (∫⁻ f²)^{1/2}`. -/
theorem lintegral_le_sqrt_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂μ ≤ μ univ ^ (1 / 2 : ℝ) * (∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  obtain ⟨g, hgm, hgf, heq⟩ := exists_measurable_le_lintegral_eq μ f
  rw [heq]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two)
    (f := fun _ => (1 : ℝ≥0∞)) (g := g) aemeasurable_const hgm.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const, one_mul, mul_one] at h
  have h2 : ∫⁻ a, g a ^ (2 : ℝ) ∂μ ≤ ∫⁻ a, f a ^ 2 ∂μ := by
    refine lintegral_mono fun a => ?_
    rw [ENNReal.rpow_two]
    exact pow_le_pow_left' (hgf a) 2
  refine h.trans ?_
  gcongr
  
/-- Scalar form of the Green bounds at distance `≥ z/(4b)`. -/
theorem green_scalar {z b p nn CG t g dg : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hb : 0 < b)
    (hp1 : 1 ≤ p) (hpn : p + 1 ≤ nn) (hCG : 0 ≤ CG)
    (ht : z / (4 * b) ≤ t) (hg0 : 0 ≤ g) (hdg0 : 0 ≤ dg)
    (hG : g + t * dg ≤ CG * t ^ (-p)) :
    g ≤ CG * (4 * b) ^ p * z ^ (-nn) ∧ dg ≤ CG * ((4 * b) ^ p * (4 * b)) * z ^ (-nn) := by
  have hb4 : 0 < 4 * b := by positivity
  have hσ : 0 < z / (4 * b) := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le hσ ht
  have h1 : t ^ (-p) ≤ (4 * b) ^ p * z ^ (-p) := by
    have h := Real.rpow_le_rpow_of_nonpos hσ ht (show -p ≤ 0 by linarith)
    refine h.trans (le_of_eq ?_)
    rw [Real.div_rpow hz.le hb4.le, Real.rpow_neg hb4.le, div_inv_eq_mul, mul_comm]
  have h2 : z ^ (-p) ≤ z ^ (-nn) := Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)
  have h3 : z ^ (-p - 1) ≤ z ^ (-nn) := Real.rpow_le_rpow_of_exponent_ge hz hz1 (by linarith)
  have hB : g + t * dg ≤ CG * ((4 * b) ^ p * z ^ (-p)) :=
    hG.trans (mul_le_mul_of_nonneg_left h1 hCG)
  have hpos : 0 ≤ (4 * b) ^ p := Real.rpow_nonneg hb4.le _
  constructor
  · calc g ≤ g + t * dg := by nlinarith [mul_nonneg ht0.le hdg0]
      _ ≤ CG * ((4 * b) ^ p * z ^ (-p)) := hB
      _ ≤ CG * ((4 * b) ^ p * z ^ (-nn)) := by gcongr
      _ = _ := by ring
  · set B := CG * ((4 * b) ^ p * z ^ (-p)) with hBdef
    have hdgt : dg * (z / (4 * b)) ≤ B := by
      have : dg * (z / (4 * b)) ≤ t * dg := by nlinarith [mul_le_mul_of_nonneg_left ht hdg0]
      nlinarith [hB, hg0]
    have hdgz : dg * z ≤ B * (4 * b) := by
      calc dg * z = (dg * (z / (4 * b))) * (4 * b) := by field_simp
        _ ≤ B * (4 * b) := by gcongr
    have hdg : dg ≤ B * (4 * b) / z := (le_div_iff₀ hz).2 hdgz
    refine hdg.trans ?_
    have : B * (4 * b) / z = CG * ((4 * b) ^ p * (4 * b)) * z ^ (-p - 1) := by
      rw [Real.rpow_sub_one hz.ne']; simp only [hBdef]; field_simp
    rw [this]
    gcongr

end LocalCalderon.Thm21.Geom.F2b
