module

public import Proof.LocalCalderon.CollarF2Caccioppoli
public import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.InteriorH2Calc
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set MeasureTheory
open LocalCalderon.Thm21
open scoped ContDiff

variable {n : ℕ}


private theorem weighted_test_d1 {H : E n → ℂ} {ψ : E n → ℝ}
    (hH : ContDiff ℝ 1 H) (hψ : ContDiff ℝ 1 ψ) (i : Fin n) (x : E n) :
    d1 (fun y => (ψ y : ℂ) ^ 2 * star (H y)) i x =
      (ψ x : ℂ) ^ 2 * star (d1 H i x) +
        ((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x) := by
  have hR : ContDiff ℝ 1 (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hZ : ContDiff ℝ 1 (fun x => star (H x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hH
  have hψ' := hψ.differentiable one_ne_zero x
  have hH' := hH.differentiable one_ne_zero x
  have hR' := hR.differentiable one_ne_zero x
  have hZ' := hZ.differentiable one_ne_zero x
  have hpw : DifferentiableAt ℝ (fun y => (ψ y : ℂ) ^ 2) x := by
    fun_prop
  have hstar : d1 (fun y => star (H y)) i x = star (d1 H i x) := IH.d1_conj hH' i
  rw [IH.d1_mul hpw hZ', hstar]
  have hsq : (fun y => (ψ y : ℂ) ^ 2) = (fun y => (ψ y : ℂ) * (ψ y : ℂ)) := by
    funext y
    rw [pow_two]
  rw [hsq, IH.d1_mul hR' hR', IH.d1_ofReal hψ']
  push_cast
  ring


/-- The divergence term tested against the weighted conjugate in smooth
coordinates. The flux component can include the product volume density. -/
theorem smooth_weighted_test_direction
    {Q H : E n → ℂ} {ψ : E n → ℝ}
    (hQ : ContDiff ℝ 1 Q) (hH : ContDiff ℝ 1 H) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (i : Fin n) :
    (∫ x, -(d1 Q i x * ((ψ x : ℂ) ^ 2 * star (H x)))) =
      ∫ x, Q x * (((ψ x : ℂ) ^ 2 * star (d1 H i x)) +
        ((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x)) := by
  let φ (x : E n) := (ψ x : ℂ) ^ 2 * star (H x)
  have hR : ContDiff ℝ 1 (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hZ : ContDiff ℝ 1 (fun x => star (H x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hH
  have hφ : ContDiff ℝ 1 φ := (hR.pow 2).mul hZ
  have hφc : HasCompactSupport φ :=
    (hψc.comp_left (g := fun t : ℝ => (t : ℂ) ^ 2) (by simp)).mul_right
  rw [integral_neg, ← IH.ibp hQ hφ hφc i]
  apply integral_congr_ae
  filter_upwards with x
  congr 1
  exact weighted_test_d1 hH hψ i x

/-- Smooth weak testing for a coordinate divergence equation. One may put a
smooth density in the flux and absorb the lower-order terms into `R`. -/
theorem smooth_weighted_test {Q : Fin n → E n → ℂ} {H R : E n → ℂ} {ψ : E n → ℝ}
    (hQ : ∀ i, ContDiff ℝ 1 (Q i)) (hH : ContDiff ℝ 1 H) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hPDE : ∀ x ∈ tsupport ψ, -(∑ i, d1 (Q i) i x) = R x) :
    (∫ x, R x * ((ψ x : ℂ) ^ 2 * star (H x))) =
      ∫ x, ∑ i, Q i x * ((ψ x : ℂ) ^ 2 * star (d1 H i x) +
        ((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x)) := by
  let φ (x : E n) := (ψ x : ℂ) ^ 2 * star (H x)
  have hRψ : ContDiff ℝ 1 (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hZ : ContDiff ℝ 1 (fun x => star (H x)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hH
  have hφ : ContDiff ℝ 1 φ := (hRψ.pow 2).mul hZ
  have hφc : HasCompactSupport φ :=
    (hψc.comp_left (g := fun t : ℝ => (t : ℂ) ^ 2) (by simp)).mul_right
  let G (i : Fin n) (x : E n) := -(d1 (Q i) i x * φ x)
  let T (i : Fin n) (x : E n) := Q i x * d1 φ i x
  have hG (i : Fin n) : Integrable (G i) := by
    have hQ' := (IH.contDiff_d1 (N := 0) (by simpa using hQ i) i).continuous
    exact ((hQ'.mul hφ.continuous).neg).integrable_of_hasCompactSupport
      (hφc.mul_left.neg)
  have hT (i : Fin n) : Integrable (T i) := by
    have hφ' := (IH.contDiff_d1 (N := 0) (by simpa using hφ) i).continuous
    exact ((hQ i).continuous.mul hφ').integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (axis i)).mul_left
  have hGT (i : Fin n) : (∫ x, G i x) = ∫ x, T i x := by
    dsimp [G, T]
    rw [integral_neg, IH.ibp (hQ i) hφ hφc i]
  calc
    _ = ∫ x, ∑ i, G i x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport ψ
      · rw [← hPDE x hx]
        dsimp only [φ, G]
        rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
      · simp [φ, G, image_eq_zero_of_notMem_tsupport hx]
    _ = ∑ i, ∫ x, G i x := integral_finsetSum _ (fun i _ => hG i)
    _ = ∑ i, ∫ x, T i x := Finset.sum_congr rfl fun i _ => hGT i
    _ = ∫ x, ∑ i, T i x := (integral_finsetSum _ (fun i _ => hT i)).symm
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hT i)]
      have hEq (i : Fin n) (x : E n) :
          T i x = Q i x * ((ψ x : ℂ) ^ 2 * star (d1 H i x) +
            ((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x)) := by
        dsimp [T]
        congr 1
        exact weighted_test_d1 hH hψ i x
      simp_rw [← hEq]
      exact (integral_finsetSum _ (fun i _ => hT i)).symm


/-- Principal and cutoff parts of the conjugated smooth test, before real parts. -/
@[expose] noncomputable def smoothTestParts {Q : Fin n → E n → ℂ} (H : E n → ℂ) (ψ : E n → ℝ)
    (x : E n) : ℂ × ℂ :=
  (∑ i, Q i x * ((ψ x : ℂ) ^ 2 * star (d1 H i x)),
   ∑ i, Q i x * (((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x)))

private theorem smooth_test_integrable_complex
    {Q : Fin n → E n → ℂ} {H R : E n → ℂ} {ψ : E n → ℝ}
    (hQ : ∀ i, ContDiff ℝ 1 (Q i)) (hH : ContDiff ℝ 1 H) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hPDE : ∀ x ∈ tsupport ψ, -(∑ i, d1 (Q i) i x) = R x) :
    Integrable (fun x => (smoothTestParts (Q := Q) H ψ x).1) ∧
    Integrable (fun x => (smoothTestParts (Q := Q) H ψ x).2) ∧
    Integrable (fun x => R x * ((ψ x : ℂ) ^ 2 * star (H x))) := by
  let φ (x : E n) := (ψ x : ℂ) ^ 2 * star (H x)
  let Eng (x : E n) := (smoothTestParts (Q := Q) H ψ x).1
  let W (x : E n) := (smoothTestParts (Q := Q) H ψ x).2
  let F (x : E n) := R x * φ x
  have hψC : Continuous (fun x => (ψ x : ℂ) ^ 2) :=
    (Complex.continuous_ofReal.comp hψ.continuous).pow _
  have hψCc : HasCompactSupport (fun x => (ψ x : ℂ) ^ 2) :=
    hψc.comp_left (g := fun t : ℝ => (t : ℂ) ^ 2) (by simp)
  have hconj : Continuous (fun x => star (H x)) := continuous_star.comp hH.continuous
  have hφc : HasCompactSupport φ := hψCc.mul_right
  have hEc : Integrable Eng := by
    dsimp [Eng, smoothTestParts]
    apply integrable_finsetSum
    intro i _
    have hDi := (IH.contDiff_d1 (N := 0) (by simpa using hH) i).continuous
    exact (((hQ i).continuous.mul (hψC.mul (continuous_star.comp hDi)))).integrable_of_hasCompactSupport
      (hψCc.mul_right.mul_left)
  have hWc : Integrable W := by
    dsimp [W, smoothTestParts]
    apply integrable_finsetSum
    intro i _
    have hDi := (IH.contDiff_d1 (N := 0) (by simpa using hψ) i).continuous
    have hc₀ : HasCompactSupport (fun x => (2 : ℝ) * ψ x) := hψc.mul_left
    have hc : HasCompactSupport (fun x => ((2 * ψ x * d1 ψ i x : ℝ) : ℂ)) :=
      (hc₀.mul_right (f' := d1 ψ i)).comp_left (g := Complex.ofReal) (by simp)
    have hcont : Continuous (fun x => Q i x *
        (((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x))) := by
      exact ((hQ i).continuous.mul
        ((Complex.continuous_ofReal.comp ((continuous_const.mul hψ.continuous).mul hDi)).mul hconj))
    exact hcont.integrable_of_hasCompactSupport hc.mul_right.mul_left
  have hFc : Integrable F := by
    have hi (i : Fin n) : Integrable (fun x => d1 (Q i) i x * φ x) := by
      have hi := (IH.contDiff_d1 (N := 0) (by simpa using hQ i) i).continuous
      exact (hi.mul (hψC.mul hconj)).integrable_of_hasCompactSupport hφc.mul_left
    have hs := (integrable_finsetSum Finset.univ (fun i _ => hi i)).neg
    apply hs.congr
    filter_upwards with x
    by_cases hx : x ∈ tsupport ψ
    · dsimp [F]
      rw [← hPDE x hx, neg_mul, Finset.sum_mul]
    · simp [F, φ, image_eq_zero_of_notMem_tsupport hx]
  exact ⟨hEc, hWc, hFc⟩

/-- Integrability of both sides of the real-part test follows from compact
support and the local divergence equation. -/
theorem smooth_weighted_test_integrable
    {Q : Fin n → E n → ℂ} {H R : E n → ℂ} {ψ : E n → ℝ}
    (hQ : ∀ i, ContDiff ℝ 1 (Q i)) (hH : ContDiff ℝ 1 H) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hPDE : ∀ x ∈ tsupport ψ, -(∑ i, d1 (Q i) i x) = R x) :
    Integrable (fun x => (smoothTestParts (Q := Q) H ψ x).1.re) ∧
    Integrable (fun x => (R x * ((ψ x : ℂ) ^ 2 * star (H x)) -
      (smoothTestParts (Q := Q) H ψ x).2).re) := by
  obtain ⟨hE, hW, hF⟩ := smooth_test_integrable_complex hQ hH hψ hψc hPDE
  exact ⟨Complex.reCLM.integrable_comp hE, Complex.reCLM.integrable_comp (hF.sub hW)⟩

/-- Real-part testing identity for the smooth divergence equation. -/
theorem smooth_weighted_test_real {Q : Fin n → E n → ℂ} {H R : E n → ℂ} {ψ : E n → ℝ}
    (hQ : ∀ i, ContDiff ℝ 1 (Q i)) (hH : ContDiff ℝ 1 H) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hPDE : ∀ x ∈ tsupport ψ, -(∑ i, d1 (Q i) i x) = R x) :
    (∫ x, (smoothTestParts (Q := Q) H ψ x).1.re) =
      ∫ x, (R x * ((ψ x : ℂ) ^ 2 * star (H x)) -
        (smoothTestParts (Q := Q) H ψ x).2).re := by
  let φ (x : E n) := (ψ x : ℂ) ^ 2 * star (H x)
  let Eng (x : E n) := (smoothTestParts (Q := Q) H ψ x).1
  let W (x : E n) := (smoothTestParts (Q := Q) H ψ x).2
  let F (x : E n) := R x * φ x
  obtain ⟨hEc, hWc, hFc⟩ := smooth_test_integrable_complex hQ hH hψ hψc hPDE
  change Integrable Eng at hEc
  change Integrable W at hWc
  change Integrable F at hFc
  have heq : (∫ x, F x) = (∫ x, Eng x) + ∫ x, W x := by
    have h := smooth_weighted_test hQ hH hψ hψc hPDE
    change (∫ x, F x) = _
    rw [← integral_add hEc hWc, h]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Eng, W, smoothTestParts, ← Finset.sum_add_distrib, mul_add]
  change (∫ x, Complex.reCLM (Eng x)) = ∫ x, Complex.reCLM ((F - W) x)
  rw [Complex.reCLM.integral_comp_comm hEc, Complex.reCLM.integral_comp_comm (hFc.sub hWc)]
  simp only [Pi.sub_apply]
  rw [integral_sub hFc hWc, heq, add_sub_cancel_right]


/-- Smooth Caccioppoli estimate with a variable annulus scale. The ellipticity
and flux bounds are stated for the actual principal and cutoff summands of the
weighted conjugate test. -/
theorem smooth_transition_caccioppoli {Q : Fin n → E n → ℂ} {H R : E n → ℂ}
    {ψ P j z G F : E n → ℝ} {lam Λ L B C : ℝ}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hQ : ∀ i, ContDiff ℝ 1 (Q i)) (hH : ContDiff ℝ 1 H) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ)
    (hPDE : ∀ x ∈ tsupport ψ, -(∑ i, d1 (Q i) i x) = R x)
    (hweights : ∀ᵐ x, 0 ≤ ψ x ∧ ψ x ≤ P x ∧ 0 < z x ∧ z x ≤ 1 ∧ 0 ≤ G x ∧ 0 ≤ F x)
    (hEll : ∀ᵐ x, lam * (ψ x * G x) ^ 2 ≤ (smoothTestParts (Q := Q) H ψ x).1.re)
    (hcross : ∀ᵐ x, ‖(smoothTestParts (Q := Q) H ψ x).2‖ ≤
      2 * Λ * ψ x * G x * (L * (P x / z x) + j x) * ‖H x‖)
    (hR : ∀ᵐ x, ‖R x‖ ≤ F x + B * G x + C * ‖H x‖)
    (hEi : Integrable (fun x => (smoothTestParts (Q := Q) H ψ x).1.re))
    (hTi : Integrable (fun x => (R x * ((ψ x : ℂ) ^ 2 * star (H x)) -
      (smoothTestParts (Q := Q) H ψ x).2).re))
    (hGi : Integrable (fun x => (ψ x * G x) ^ 2))
    (hUi : Integrable (fun x => (P x / z x * ‖H x‖) ^ 2))
    (hJi : Integrable (fun x => (j x * ‖H x‖) ^ 2))
    (hFi : Integrable (fun x => (P x * z x * F x) ^ 2)) :
    ∫ x, (ψ x * G x) ^ 2 ≤
      (2 / lam) * ((8 * Λ ^ 2 * L ^ 2 / lam + 2 * B ^ 2 / lam + C + 1 / 2) *
        (∫ x, (P x / z x * ‖H x‖) ^ 2) +
        (8 * Λ ^ 2 / lam) * (∫ x, (j x * ‖H x‖) ^ 2) +
        (1 / 2 : ℝ) * ∫ x, (P x * z x * F x) ^ 2) := by
  refine caccioppoli_transition hlam hΛ hL hB hC ?_ hEll ?_ hEi hTi hGi hUi hJi hFi
    (smooth_weighted_test_real hQ hH hψ hψc hPDE)
  · exact hweights.mono fun x hx =>
      ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, norm_nonneg _, hx.2.2.2.2.2⟩
  · filter_upwards [hweights, hcross, hR] with x hx hw hr
    let W := (smoothTestParts (Q := Q) H ψ x).2
    have hψnorm : ‖(ψ x : ℂ) ^ 2 * star (H x)‖ = ψ x ^ 2 * ‖H x‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1, norm_star]
    have hsrc : (R x * ((ψ x : ℂ) ^ 2 * star (H x))).re ≤
        ψ x ^ 2 * (F x * ‖H x‖ + B * G x * ‖H x‖ + C * ‖H x‖ ^ 2) := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hψnorm]
      refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq ?_
      ring
    have hnW : (-W).re ≤ ‖W‖ := (Complex.re_le_norm (-W)).trans_eq (norm_neg W)
    change (R x * ((ψ x : ℂ) ^ 2 * star (H x)) - W).re ≤ _
    rw [sub_eq_add_neg, Complex.add_re]
    linarith

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.smooth_weighted_test_direction

#print axioms LocalCalderon.Thm21.Geom.Trace.smooth_weighted_test

#print axioms LocalCalderon.Thm21.Geom.Trace.smooth_weighted_test_real

#print axioms LocalCalderon.Thm21.Geom.Trace.smooth_transition_caccioppoli

#print axioms LocalCalderon.Thm21.Geom.Trace.smooth_weighted_test_integrable
