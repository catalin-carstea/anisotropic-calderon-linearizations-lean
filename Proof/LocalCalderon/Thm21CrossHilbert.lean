module

public import Mathlib

/-! Abstract Hilbert-space core of `crossExtension` (TeX 2486–2541): the regularized
minimizer `(R*R + ε²)⁻¹ R* f` of `‖R w - f‖² + ε²‖w‖²`, its existence as a bounded linear map
and the three comparison estimates used in the proof. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open InnerProductSpace
open scoped InnerProductSpace ComplexInnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The regularized normal-equation operator `R*R + ε²` is invertible. -/
theorem isUnit_normal (R : H →L[ℂ] K) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (ContinuousLinearMap.adjoint R ∘L R + ((ε ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
    (c := Real.toNNReal (ε ^ 2)) (Real.toNNReal_pos.mpr (by positivity)) ?_
  intro x
  have h : ⟪(ContinuousLinearMap.adjoint R ∘L R + ((ε ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ
      = ((‖R x‖ ^ 2 + ε ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    simp [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [Real.coe_toNNReal _ (by positivity)]
  nlinarith [sq_nonneg ‖R x‖, sq_nonneg ‖x‖]

/-- Existence of the regularized solution operator: a bounded linear `A` with
`R*(R A f - f) + ε² A f = 0`. -/
theorem exists_resolvent (R : H →L[ℂ] K) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : K →L[ℂ] H, ∀ f, ContinuousLinearMap.adjoint R (R (A f) - f) +
      ((ε ^ 2 : ℝ) : ℂ) • A f = 0 := by
  obtain ⟨u, hu⟩ := isUnit_normal R hε
  refine ⟨(↑u⁻¹ : H →L[ℂ] H) ∘L ContinuousLinearMap.adjoint R, fun f => ?_⟩
  have h1 : (ContinuousLinearMap.adjoint R ∘L R + ((ε ^ 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H))
      ((↑u⁻¹ : H →L[ℂ] H) (ContinuousLinearMap.adjoint R f)) = ContinuousLinearMap.adjoint R f := by
    rw [← hu]
    exact congrArg (fun T : H →L[ℂ] H => T (ContinuousLinearMap.adjoint R f)) u.mul_inv
  simp at h1 ⊢
  rw [sub_add_eq_add_sub, sub_eq_zero]
  simpa [add_comm] using h1

/-- Energy identity for the normal equation. -/
theorem energy (R : H →L[ℂ] K) {ε : ℝ} {w : H} {f : K}
    (hw : ContinuousLinearMap.adjoint R (R w - f) + ((ε ^ 2 : ℝ) : ℂ) • w = 0) :
    ‖R w‖ ^ 2 + ε ^ 2 * ‖w‖ ^ 2 = RCLike.re ⟪f, R w⟫_ℂ := by
  have h := congrArg (fun v => ⟪v, w⟫_ℂ) hw
  simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_sub_left,
    inner_smul_left, inner_zero_left, inner_self_eq_norm_sq_to_K] at h
  have h2 := congrArg RCLike.re h
  simp only [map_add, map_sub, RCLike.re_to_complex] at h2
  simp [Complex.mul_re, pow_two] at h2 ⊢
  linarith

/-- Comparison with `w = 0`: `‖R w‖ ≤ ‖f‖` and `ε ‖w‖ ≤ ‖f‖`. -/
theorem bound_zero (R : H →L[ℂ] K) {ε : ℝ} (hε : 0 < ε) {w : H} {f : K}
    (hw : ContinuousLinearMap.adjoint R (R w - f) + ((ε ^ 2 : ℝ) : ℂ) • w = 0) :
    ‖R w‖ ≤ ‖f‖ ∧ ε * ‖w‖ ≤ ‖f‖ := by
  have h := energy R hw
  have hi : RCLike.re ⟪f, R w⟫_ℂ ≤ ‖f‖ * ‖R w‖ :=
    (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have ha := norm_nonneg (R w)
  have hb : 0 ≤ ε * ‖w‖ := by positivity
  have hf := norm_nonneg f
  have h' : ‖R w‖ ^ 2 + (ε * ‖w‖) ^ 2 ≤ ‖f‖ * ‖R w‖ := by nlinarith
  constructor <;> nlinarith [sq_nonneg (‖R w‖ - ‖f‖), sq_nonneg (ε * ‖w‖ - ‖f‖)]

/-- Comparison with `w₀` when `f = R w₀`: `‖w - w₀‖ ≤ ‖w₀‖` and `‖R w - f‖ ≤ ε ‖w₀‖`. -/
theorem bound_self (R : H →L[ℂ] K) {ε : ℝ} (hε : 0 < ε) {w w₀ : H}
    (hw : ContinuousLinearMap.adjoint R (R w - R w₀) + ((ε ^ 2 : ℝ) : ℂ) • w = 0) :
    ‖w - w₀‖ ≤ ‖w₀‖ ∧ ‖R w - R w₀‖ ≤ ε * ‖w₀‖ := by
  set v := w - w₀ with hvdef
  have hRv : R v = R w - R w₀ := map_sub _ _ _
  have h := congrArg (fun u => ⟪u, v⟫_ℂ) hw
  simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left, inner_smul_left,
    inner_zero_left] at h
  have hwv : w = v + w₀ := by simp [hvdef]
  have h3 : ⟪R w - R w₀, R v⟫_ℂ = ((‖R v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hRv, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h4 : ⟪w, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) + ⟪w₀, v⟫_ℂ := by
    rw [hwv, inner_add_left, inner_self_eq_norm_sq_to_K]; simp
  rw [h3, h4] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, Complex.add_im, zero_mul, sub_zero, neg_zero,
    mul_zero] at h2
  have hi : -(⟪w₀, v⟫_ℂ).re ≤ ‖w₀‖ * ‖v‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _))
  have ha := norm_nonneg (R v)
  have hb := norm_nonneg v
  have hf := norm_nonneg w₀
  have h' : ‖R v‖ ^ 2 + ε ^ 2 * ‖v‖ ^ 2 ≤ ε ^ 2 * (‖w₀‖ * ‖v‖) := by
    nlinarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hv1 : ‖v‖ ≤ ‖w₀‖ := by
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < ‖v‖ := lt_of_le_of_lt hf hlt
    nlinarith [sq_nonneg ‖R v‖, mul_pos (mul_pos hε2 hpos) (sub_pos.mpr hlt)]
  refine ⟨hv1, ?_⟩
  rw [← hRv]
  have hsq : ‖R v‖ ^ 2 ≤ (ε * ‖w₀‖) ^ 2 := by
    nlinarith [mul_nonneg hε2.le (sq_nonneg (‖v‖ - ‖w₀‖)), mul_nonneg hε2.le (mul_nonneg hf hb),
      mul_nonneg hε2.le (mul_nonneg hf hf)]
  exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).mp hsq

end LocalCalderon.Thm21.Cross
