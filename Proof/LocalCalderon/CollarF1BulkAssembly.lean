module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib

/-! Combine the three currents before taking the integral. -/

public section
namespace LocalCalderon.Thm21.Geom.Energy

open MeasureTheory

/-- A positive combination of the three currents controls both the gradient
and the weighted zeroth-order term. The errors in the first two currents
are measured against the full gradient energy. -/
theorem combine_multiplier_bulk {c M : ℝ} (hc : 0 < c) (hM : 1 ≤ M) :
    ∃ a b q ε : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < q ∧ 0 < ε ∧
      ∀ {S R N H F T D J C : ℝ}, 0 ≤ S → 0 ≤ R → 0 ≤ N → 0 ≤ H → 0 ≤ F → 0 ≤ C →
        N ≤ M * (S + R) →
        c * S - ε * N - C * F ≤ T →
        R - M * S - ε * N - C * F ≤ D →
        H / 2 - 2 * R ≤ J →
        q * (N + H) ≤ T + a * D + b * J + (1 + a) * C * F := by
  let a := min 1 (c / (2 * M))
  let k := min (c / 2) (a / 2)
  let q := min (k / (2 * M)) (a / 8)
  let ε := q / 2
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have ha : 0 < a := lt_min zero_lt_one (by positivity)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  have hq : 0 < q := lt_min (by positivity) (by positivity)
  have haM : a * M ≤ c / 2 := by
    have h : a ≤ (c / 2) / M := by
      rw [div_div]
      exact min_le_right _ _
    exact (le_div_iff₀ hM0).1 h
  have hkM : k / (2 * M) * M = k / 2 := by field_simp
  have hqM : 2 * q * M ≤ k := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (k / (2 * M)) (a / 8)) hM0.le
    rw [hkM] at h
    linarith only [h]
  refine ⟨a, a / 4, q, ε, ha.le, by positivity, hq, by dsimp [ε]; positivity, ?_⟩
  intro S R N H F T D J C hS hR hN hH hF hC hNR hT hD hJ
  have hks : k * S ≤ (c - a * M) * S :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith)) hS
  have hkr : k * R ≤ (a / 2) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR
  have hkN : 2 * q * N ≤ k * (S + R) := by
    have h := mul_le_mul_of_nonneg_left hNR (show 0 ≤ 2 * q by positivity)
    have h' := mul_le_mul_of_nonneg_right hqM (add_nonneg hS hR)
    nlinarith only [h, h']
  have hqH : q * H ≤ (a / 8) * H := mul_le_mul_of_nonneg_right (min_le_right _ _) hH
  have hsmall : (1 + a) * ε * N ≤ q * N := by
    have h := mul_le_mul_of_nonneg_right ha1 (show 0 ≤ ε by dsimp [ε]; positivity)
    have h' : (1 + a) * ε ≤ q := by dsimp [ε] at h ⊢; nlinarith only [h]
    exact mul_le_mul_of_nonneg_right h' hN
  have hD' := mul_le_mul_of_nonneg_left hD ha.le
  have hJ' := mul_le_mul_of_nonneg_left hJ (show 0 ≤ a / 4 by positivity)
  nlinarith only [hT, hD', hJ', hks, hkr, hkN, hqH, hsmall]

/-- Integrate the combined pointwise inequality against the same measure. -/
theorem combined_current_energy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {N H F T D J : X → ℝ} (hN : Integrable N μ) (hH : Integrable H μ) (hF : Integrable F μ)
    (hT : Integrable T μ) (hD : Integrable D μ) (hJ : Integrable J μ)
    {a b q C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q)
    (hTi : (∫ x, T x ∂μ) ≤ 0) (hDi : (∫ x, D x ∂μ) ≤ 0) (hJi : (∫ x, J x ∂μ) ≤ 0)
    (h : ∀ᵐ x ∂μ, q * (N x + H x) ≤ T x + a * D x + b * J x + C * F x) :
    (∫ x, N x + H x ∂μ) ≤ (C / q) * ∫ x, F x ∂μ := by
  have hL : Integrable (fun x => q * (N x + H x)) μ := (hN.add hH).const_mul _
  have hR1 : Integrable (fun x => T x + a * D x) μ := hT.add (hD.const_mul _)
  have hR2 : Integrable (fun x => T x + a * D x + b * J x) μ := hR1.add (hJ.const_mul _)
  obtain hI := integral_mono_ae hL (hR2.add (hF.const_mul _)) h
  have he₁ := integral_add hT (hD.const_mul a)
  have he₂ := integral_add hR1 (hJ.const_mul b)
  have he₃ := integral_add hR2 (hF.const_mul C)
  simp only [Pi.add_apply, integral_const_mul] at he₁ he₂ he₃ hI
  rw [he₃, he₂, he₁] at hI
  have hDI := mul_nonpos_of_nonneg_of_nonpos ha hDi
  have hJI := mul_nonpos_of_nonneg_of_nonpos hb hJi
  have hh : q * (∫ x, N x + H x ∂μ) ≤ C * ∫ x, F x ∂μ := by linarith only [hTi, hDI, hJI, hI]
  apply le_of_mul_le_mul_left _ hq
  rw [show q * (C / q * ∫ x, F x ∂μ) = C * ∫ x, F x ∂μ by field_simp]
  exact hh

end LocalCalderon.Thm21.Geom.Energy
