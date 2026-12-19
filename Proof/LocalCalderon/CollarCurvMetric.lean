module

public import Proof.LocalCalderon.CollarCurvMetricEnt
import Mathlib

/-! # D4 (metricerror), TeX 988–1001 -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {n : ℕ}

open D1 in
/-- **D4 (metricerror)**, TeX 988–1001: with `D = h₂⁻¹ - h⁻¹`, in the `h` norm,
`|D| ≤ C₀ r²` and `|∇^h D| + |Γ^{h₂} - Γ^h| ≤ C₀ r³(1 + β)`, also for `r = r_σ`, `σ ≥ s`. -/
theorem metric_error (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ C₁ : ℝ, ∀ m : ℕ, 2 ≤ m → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      C.MetricBound C₀ m s → ∀ σ ∈ Icc s 1, ∀ y ∈ C.Y,
        let hh := C.h m σ 0
        let h₂ := C.h m σ 1
        let D : E n → Matrix (Fin n) (Fin n) ℝ := fun x => (h₂ x)⁻¹ - (hh x)⁻¹
        tn2 (hh y) (fun i j => D y i j) ≤ C₁ * C.r m σ y ^ 2 ∧
          tn3 (hh y)⁻¹ (hh y) (hh y) (covD2 hh D y) +
              tn3 (hh y) (hh y)⁻¹ (hh y)⁻¹
                (fun i j k => christoffel h₂ y i j k - christoffel hh y i j k) ≤
            C₁ * C.r m σ y ^ 3 * (1 + C.β m σ y) := by
  obtain ⟨C1, hC1⟩ := jet_bound (n := n) K 1 le_rfl
  set B : ℝ := ccBK K with hBdef
  set A1 : ℝ := |C1| with hA1
  set A0 : ℝ := |C₀| with hA0
  set Ycst : ℝ := 1 + 2 * A1 + 2 * n * ccΓh n K A1 with hY
  set Xcst : ℝ := n * (3 * B + B * (3 * (n * (n * (3 * (B * B)))))) +
    (n * (n * (B * B)) * (n * (B * A1)) + B * (n * A1)) with hX
  refine ⟨n ^ 2 * B * A0 + |n ^ 3 * B ^ 2 * (Ycst + Xcst) * A0|, ?_⟩
  intro m hm s hs C hB hMB σ hσ y hy
  dsimp only
  have hσ0 : 0 < σ := lt_of_lt_of_le hs.1 hσ.1
  have hy' := hy
  rw [C.Y_def] at hy'
  have hyc : y ∈ C.Ωc := hy'.1
  have ht : C.t y ≤ 1 / 16 := by
    have h1 := (abs_le.mp hy'.2.2).2
    have h2 := C.t₀_small
    have h3 := C.t₀_pos
    unfold Collar.t; linarith
  have hK := cc_K0_pos C hB (C.Ωc_sub hyc)
  have hB1 : 1 ≤ B := by
    have h1 : 0 ≤ ccP K * ccQ K := by unfold ccP ccQ ccE0; positivity
    have h2 : 0 ≤ ccΛ K := mul_nonneg hK.le (Real.exp_pos _).le
    rw [hBdef]; unfold ccBK; linarith
  have hB0 : 0 ≤ B := by linarith
  have hA1n : 0 ≤ A1 := abs_nonneg _
  have hA0n : 0 ≤ A0 := abs_nonneg _
  set r := C.r m σ y with hrdef
  have hr : 0 < r := cc_r_pos C m hσ0 y
  set β := C.β m σ y with hβdef
  have hβ0 : 0 ≤ β := by
    rw [hβdef, β_eq C m hσ0]
    exact mul_nonneg (Nat.cast_nonneg m) (RadiusAux.logSlope_pos σ _ hσ0).le
  set L : ℝ := 1 + β with hL
  have hL1 : 1 ≤ L := by linarith
  set u : ℝ := A0 * r ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hrs : C.r m s y ^ 2 ≤ r ^ 2 := by
    have h1 := cc_r_mono C m hs.1 hσ.1 y
    have h2 := cc_r_pos C m hs.1 y
    exact pow_le_pow_left₀ h2.le h1 2
  have hC0 : C₀ * C.r m s y ^ 2 ≤ u := by
    calc C₀ * C.r m s y ^ 2 ≤ A0 * C.r m s y ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ u := mul_le_mul_of_nonneg_left hrs hA0n
  have hΔ0 : ∀ i k, |((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) i k| ≤ u :=
    fun i k => (hMB y hy i k).1.trans hC0
  have hΔ1 : ∀ i k, ‖fderiv ℝ (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k) y‖ ≤ u :=
    fun i k => (hMB y hy i k).2.trans hC0
  have hβ1 : 0 ≤ A1 * L := by positivity
  have hdv : ∀ k, |d1 (C.vr m σ) k y| ≤ A1 * L := by
    intro k
    have h1 := hC1 m hm σ ⟨hσ0, hσ.2⟩ C hB y hyc ht
    rw [pow_one] at h1
    calc |d1 (C.vr m σ) k y| ≤ C1 * β := (cc_abs_d1_le_one _ y k).trans h1
      _ ≤ A1 * β := mul_le_mul_of_nonneg_right (le_abs_self _) hβ0
      _ ≤ A1 * L := mul_le_mul_of_nonneg_left (by linarith) hA1n
  have hext : 0 ≤ |(n : ℝ) ^ 3 * B ^ 2 * (Ycst + Xcst) * A0| := abs_nonneg _
  constructor
  · -- `|D|_h`
    have h := cc_tn2_le (cc_hh_entry C hB hσ0 hyc) (cc_D_entry C hB hσ0 hyc hΔ0)
      (by positivity) (by positivity)
    have e : (n : ℝ) ^ 2 * ((r ^ 2)⁻¹ * B) * (r ^ 2 * u) = n ^ 2 * B * A0 * r ^ 2 := by
      rw [hu]; field_simp
    rw [e] at h
    refine h.trans ?_
    have : 0 ≤ |(n : ℝ) ^ 3 * B ^ 2 * (Ycst + Xcst) * A0| * r ^ 2 := by positivity
    nlinarith
  · -- `|∇^h D| + |Γ^{h₂} - Γ^h|`
    set τ1 : ℝ := r ^ 2 * u * (1 + 2 * (A1 * L)) +
      n * (ccΓh n K (A1 * L) * (r ^ 2 * u) + ccΓh n K (A1 * L) * (r ^ 2 * u)) with hτ1
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    have hΓB : 0 ≤ ccΓB n B := by
      unfold ccΓB; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB0 (by linarith))
    have hΓh : 0 ≤ ccΓh n K (A1 * L) := by
      unfold ccΓh; rw [← hBdef]
      exact add_nonneg (add_nonneg hΓB (by linarith))
        (mul_nonneg hB0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB0 hβ1)))
    have hτ1n : 0 ≤ τ1 := by
      rw [hτ1]
      apply_rules [add_nonneg, mul_nonneg, Nat.cast_nonneg, hu0, hΓh, hβ1, hr.le, pow_nonneg,
        zero_le_one, zero_le_two]
    have hτ2n : 0 ≤ ccΓd n K u (A1 * L) := by
      unfold ccΓd ccDd; rw [← hBdef]
      apply_rules [add_nonneg, mul_nonneg, Nat.cast_nonneg, hu0, hB0, hβ1, h3]
    have hM1 : r ^ 2 * B * ((r ^ 2)⁻¹ * B) * ((r ^ 2)⁻¹ * B) ≤ (r⁻¹ * B ^ 2) ^ 2 := by
      have e1 : r ^ 2 * B * ((r ^ 2)⁻¹ * B) * ((r ^ 2)⁻¹ * B) = (r ^ 2)⁻¹ * B ^ 3 := by
        field_simp
      have e2 : (r⁻¹ * B ^ 2) ^ 2 = (r ^ 2)⁻¹ * B ^ 4 := by field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by norm_num)) (by positivity)
    have hM2 : (r ^ 2)⁻¹ * B * (r ^ 2 * B) * (r ^ 2 * B) ≤ (r * B ^ 2) ^ 2 := by
      have e1 : (r ^ 2)⁻¹ * B * (r ^ 2 * B) * (r ^ 2 * B) = r ^ 2 * B ^ 3 := by
        field_simp
      have e2 : (r * B ^ 2) ^ 2 = r ^ 2 * B ^ 4 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by norm_num)) (by positivity)
    have t1 := cc_tn3_le (cc_hh_inv_entry C hB hσ0 hyc) (cc_hh_entry C hB hσ0 hyc)
      (cc_hh_entry C hB hσ0 hyc)
      (fun i j k => cc_covD2_entry C hB hσ0 hyc hu0 hβ1 hΔ0 hΔ1 hdv i j k) hM1
      (by positivity) hτ1n
    have t2 := cc_tn3_le (cc_hh_entry C hB hσ0 hyc) (cc_hh_inv_entry C hB hσ0 hyc)
      (cc_hh_inv_entry C hB hσ0 hyc)
      (fun i j k => cc_Γdiff_entry C hB hσ0 hyc hΔ0 hΔ1 hdv i j k) hM2
      (by positivity) hτ2n
    have hτ1b : τ1 ≤ r ^ 2 * u * Ycst * L := by
      have e : r ^ 2 * u * Ycst * L - τ1 = r ^ 2 * u * (L - 1) * (1 + 2 * n * ccΓB n B) := by
        rw [hτ1, hY]; unfold ccΓh; rw [← hBdef]; ring
      have : 0 ≤ r ^ 2 * u * (L - 1) * (1 + 2 * n * ccΓB n B) := by
        have h1 := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hΓB
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hu0) (by linarith))
          (by nlinarith)
      linarith
    have hτ2b : ccΓd n K u (A1 * L) ≤ u * Xcst * L := by
      have e : u * Xcst * L - ccΓd n K u (A1 * L) =
          (L - 1) * u * (n * (3 * B + B * (3 * (n * (n * (3 * (B * B))))))) := by
        rw [hX]; unfold ccΓd ccDd; rw [← hBdef]; ring
      have : 0 ≤ (L - 1) * u * (n * (3 * B + B * (3 * (n * (n * (3 * (B * B))))))) := by
        refine mul_nonneg (mul_nonneg (by linarith) hu0) ?_
        apply_rules [mul_nonneg, add_nonneg, Nat.cast_nonneg, hB0, h3]
      linarith
    have hp : 0 ≤ r ^ 3 * L := by positivity
    have hX0 : 0 ≤ (n : ℝ) ^ 2 * B * A0 := mul_nonneg (mul_nonneg (by positivity) hB0) hA0n
    set X : ℝ := (n : ℝ) ^ 3 * B ^ 2 * (Ycst + Xcst) * A0 with hXdef
    calc _ ≤ n ^ 3 * (r⁻¹ * B ^ 2) * τ1 + n ^ 3 * (r * B ^ 2) * ccΓd n K u (A1 * L) :=
          add_le_add t1 t2
      _ ≤ n ^ 3 * (r⁻¹ * B ^ 2) * (r ^ 2 * u * Ycst * L) +
            n ^ 3 * (r * B ^ 2) * (u * Xcst * L) :=
          add_le_add (mul_le_mul_of_nonneg_left hτ1b (by positivity))
            (mul_le_mul_of_nonneg_left hτ2b (by positivity))
      _ = X * (r ^ 3 * L) := by
          rw [hXdef, hu]; field_simp
      _ ≤ (n ^ 2 * B * A0 + |X|) * (r ^ 3 * L) := by
          refine mul_le_mul_of_nonneg_right ?_ hp
          linarith [le_abs_self X]
      _ = _ := by ring

end LocalCalderon.Thm21.Geom
