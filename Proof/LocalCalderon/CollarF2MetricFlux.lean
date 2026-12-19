module

public import Proof.LocalCalderon.CollarF2SmoothTest
public import Proof.LocalCalderon.CollarDefs
public import Proof.LocalCalderon.CollarF2Density
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.ENodeE1Cut
import Proof.LocalCalderon.CollarD4Comp
public import Proof.LocalCalderon.ProductUCPEquiv
import Proof.LocalCalderon.ENodeE5Ops
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set MeasureTheory
open LocalCalderon.Thm21
open scoped ContDiff

variable {n : ℕ}

/-- Complex flux with real principal coefficient matrix. -/
@[expose] noncomputable def complexFlux (A : E n → Matrix (Fin n) (Fin n) ℝ)
    (H : E n → ℂ) (i : Fin n) (x : E n) : ℂ :=
  ∑ j, (A x i j : ℂ) * d1 H j x

/-- The Euclidean length of all complex first coordinate derivatives. -/
@[expose] noncomputable def coordinateGradientNorm (H : E n → ℂ) (x : E n) : ℝ :=
  Real.sqrt (∑ i, ‖d1 H i x‖ ^ 2)

theorem coordGradientNorm_ge (H : E n → ℂ) (x : E n) (i : Fin n) :
    ‖d1 H i x‖ ≤ coordinateGradientNorm H x := by
  apply (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).2
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖d1 H j x‖) (Finset.mem_univ _)

/-- A real quadratic-form lower bound gives the same lower bound for the
Hermitian part of the weighted conjugate test. -/
theorem complexFlux_principal (A : E n → Matrix (Fin n) (Fin n) ℝ)
    (H : E n → ℂ) (ψ : E n → ℝ) (x : E n) (lam : ℝ)
    (hA : ∀ v : Fin n → ℝ,
      lam * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, A x i j * v j * v i) :
    lam * (ψ x * coordinateGradientNorm H x) ^ 2 ≤
      (smoothTestParts (Q := complexFlux A H) H ψ x).1.re := by
  let u (i : Fin n) := (d1 H i x).re
  let v (i : Fin n) := (d1 H i x).im
  have hparts : (smoothTestParts (Q := complexFlux A H) H ψ x).1.re =
      ψ x ^ 2 * ((∑ i, ∑ j, A x i j * u j * u i) +
        ∑ i, ∑ j, A x i j * v j * v i) := by
    simp only [smoothTestParts, complexFlux, Finset.sum_mul, Complex.re_sum, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      ← Complex.ofReal_pow]
    simp only [zero_mul, sub_zero, add_zero]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [u, v]
    simp
    ring
  have hnorm : coordinateGradientNorm H x ^ 2 = (∑ i, u i ^ 2) + ∑ i, v i ^ 2 := by
    rw [coordinateGradientNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.sq_norm]
    simp [u, v, Complex.normSq_apply, pow_two]
  rw [hparts, mul_pow, hnorm]
  have h := mul_le_mul_of_nonneg_left (add_le_add (hA u) (hA v)) (sq_nonneg (ψ x))
  rw [← mul_add] at h
  simpa only [mul_left_comm] using h

/-- An entrywise bound controls the cutoff part of the same test. This version
uses the operator norm of the first derivative of the scalar cutoff. -/
theorem complexFlux_cutoff (A : E n → Matrix (Fin n) (Fin n) ℝ)
    (H : E n → ℂ) (ψ : E n → ℝ) (x : E n) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i j, |A x i j| ≤ M)
    (hψ : 0 ≤ ψ x) :
    ‖(smoothTestParts (Q := complexFlux A H) H ψ x).2‖ ≤
      2 * ((n : ℝ) ^ 2 * M) * ψ x * coordinateGradientNorm H x *
        ‖fderiv ℝ ψ x‖ * ‖H x‖ := by
  have hD (i : Fin n) : |d1 ψ i x| ≤ ‖fderiv ℝ ψ x‖ := by
    have h := (fderiv ℝ ψ x).le_opNorm (axis i)
    simpa [d1, E5.e5_norm_axis', Real.norm_eq_abs] using h
  have hterm (i j : Fin n) :
      ‖(A x i j : ℂ) * d1 H j x * (((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x))‖ ≤
        M * coordinateGradientNorm H x * (2 * ψ x * ‖fderiv ℝ ψ x‖ * ‖H x‖) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_star, abs_mul, abs_mul, abs_of_nonneg hψ]
    norm_num only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hA' := hA i j
    have hG := coordGradientNorm_ge H x j
    have hGc : 0 ≤ coordinateGradientNorm H x := Real.sqrt_nonneg _
    gcongr
    exact hD i
  simp only [smoothTestParts, complexFlux, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => hterm i j)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


/-- On the transition chart, the normalized product density satisfies the
principal and cutoff bounds of the Caccioppoli caller. The matrix field may
be any smooth extension of the normalized coefficients off the test support. -/
theorem normalizedFlux_test_bounds (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    {A : E (n + n) → Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    {H : E (n + n) → ℂ} {ψ : E (n + n) → ℝ} {x : E (n + n)}
    (hΩ : ψ x ≠ 0 → (PU.peInv x).1 ∈ C.Ω ∧ (PU.peInv x).2 ∈ C.Ω)
    (hA : ψ x ≠ 0 → A x = normalizedProductMatrix C (PU.peInv x)) (hψ : 0 ≤ ψ x) :
    let u := 1 + (n : ℝ) ^ 2 * K 0
    let lo := (K 0)⁻¹ ^ n / u
    let up := ((n + n : ℕ) : ℝ) ^ 2 * (u ^ n * K 0)
    lo * (ψ x * coordinateGradientNorm H x) ^ 2 ≤
      (smoothTestParts (Q := complexFlux A H) H ψ x).1.re ∧
    ‖(smoothTestParts (Q := complexFlux A H) H ψ x).2‖ ≤
      2 * up * ψ x * coordinateGradientNorm H x * ‖fderiv ℝ ψ x‖ * ‖H x‖ := by
  dsimp only
  by_cases hψz : ψ x = 0
  · simp [hψz, smoothTestParts]
  obtain ⟨hx, hy⟩ := hΩ hψz
  have h := normalizedProductMatrix_bounds C hC hx hy
  dsimp only at h
  refine ⟨complexFlux_principal A H ψ x _ (fun v => ?_),
    complexFlux_cutoff A H ψ x h.2.1 (fun i j => ?_) hψ⟩
  · rw [hA hψz]
    exact h.2.2.2 v
  · rw [hA hψz]
    exact h.2.2.1 i j


/-- Caccioppoli on the actual collar intermediate annulus in the Euclidean
product chart. The smooth flux agrees with the normalized original metric
density on the nonzero support of the cutoff. -/
theorem normalized_transition_caccioppoli (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    (m : ℕ) (s : ℝ)
    {A : E (n + n) → Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    {H R : E (n + n) → ℂ} {ψ P j z F : E (n + n) → ℝ} {L B C₀ : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hH : ContDiff ℝ 1 H) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hQ : ∀ i, ContDiff ℝ 1 (complexFlux A H i))
    (hPDE : ∀ x ∈ tsupport ψ, -(∑ i, d1 (complexFlux A H i) i x) = R x)
    (hAnn : ∀ x, ψ x ≠ 0 → PU.peInv x ∈ C.midP m s)
    (hA : ∀ x, ψ x ≠ 0 → A x = normalizedProductMatrix C (PU.peInv x))
    (hweights : ∀ᵐ x, 0 ≤ ψ x ∧ ψ x ≤ P x ∧ 0 < z x ∧ z x ≤ 1 ∧ 0 ≤ F x)
    (hDψ : ∀ᵐ x, ‖fderiv ℝ ψ x‖ ≤ L * (P x / z x) + j x)
    (hR : ∀ᵐ x, ‖R x‖ ≤ F x + B * coordinateGradientNorm H x + C₀ * ‖H x‖)
    (hEi : Integrable (fun x => (smoothTestParts (Q := complexFlux A H) H ψ x).1.re))
    (hTi : Integrable (fun x => (R x * ((ψ x : ℂ) ^ 2 * star (H x)) -
      (smoothTestParts (Q := complexFlux A H) H ψ x).2).re))
    (hGi : Integrable (fun x => (ψ x * coordinateGradientNorm H x) ^ 2))
    (hUi : Integrable (fun x => (P x / z x * ‖H x‖) ^ 2))
    (hJi : Integrable (fun x => (j x * ‖H x‖) ^ 2))
    (hFi : Integrable (fun x => (P x * z x * F x) ^ 2)) :
    let u := 1 + (n : ℝ) ^ 2 * K 0
    let lo := (K 0)⁻¹ ^ n / u
    let up := ((n + n : ℕ) : ℝ) ^ 2 * (u ^ n * K 0)
    ∫ x, (ψ x * coordinateGradientNorm H x) ^ 2 ≤
      (2 / lo) * ((8 * up ^ 2 * L ^ 2 / lo + 2 * B ^ 2 / lo + C₀ + 1 / 2) *
        (∫ x, (P x / z x * ‖H x‖) ^ 2) +
        (8 * up ^ 2 / lo) * (∫ x, (j x * ‖H x‖) ^ 2) +
        (1 / 2 : ℝ) * ∫ x, (P x * z x * F x) ^ 2) := by
  dsimp only
  have hK := D4Local.K0_pos C hC
  let u := 1 + (n : ℝ) ^ 2 * K 0
  let lo := (K 0)⁻¹ ^ n / u
  let up := ((n + n : ℕ) : ℝ) ^ 2 * (u ^ n * K 0)
  have hlo : 0 < lo := by dsimp [lo, u]; positivity
  have hup : 0 ≤ up := by dsimp [up, u]; positivity
  have hΩ (x : E (n + n)) (hψz : ψ x ≠ 0) :
      (PU.peInv x).1 ∈ C.Ω ∧ (PU.peInv x).2 ∈ C.Ω := by
    have hp := hAnn x hψz
    exact ⟨E12.e12_mem_Ω_of_ed_lt C (hp.2.2.trans ENNReal.ofReal_lt_top), C.Y_sub_Ω hp.1⟩
  refine smooth_transition_caccioppoli hlo hup hL hB hC₀ hQ hH hψ hψc hPDE ?_ ?_ ?_
    hR hEi hTi hGi hUi hJi hFi
  · exact hweights.mono fun x hx =>
      ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, Real.sqrt_nonneg _, hx.2.2.2.2⟩
  · exact hweights.mono fun x hx => (normalizedFlux_test_bounds C hC (hΩ x) (hA x) hx.1).1
  · filter_upwards [hweights, hDψ] with x hx hdx
    refine (normalizedFlux_test_bounds C hC (hΩ x) (hA x) hx.1).2.trans ?_
    have hnon : 0 ≤ 2 * up * ψ x * coordinateGradientNorm H x := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hup) hx.1) (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx hnon) (norm_nonneg _)

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.complexFlux_principal
#print axioms LocalCalderon.Thm21.Geom.Trace.complexFlux_cutoff

#print axioms LocalCalderon.Thm21.Geom.Trace.normalizedFlux_test_bounds

#print axioms LocalCalderon.Thm21.Geom.Trace.normalized_transition_caccioppoli
