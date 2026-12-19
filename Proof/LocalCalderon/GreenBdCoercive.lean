module
public import Proof.LocalCalderon.GreenBdOperator
public import Proof.LocalCalderon.InhomSolve
public import Proof.LocalCalderon.InhomEllipticity
import Proof.LocalCalderon.DirichletAbstract
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB
open MeasureTheory Set LocalCalderon.Thm21.Inhom LocalCalderon.Thm21.Cross
open scoped InnerProductSpace ComplexConjugate

/-- The inverse of a coercive form has norm at most the reciprocal coercivity constant. -/
theorem coercive_inverse_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hA : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re ⟪A u, u⟫_ℂ) :
    ∃ T : H →L[ℂ] H, (∀ u, A (T u) = u) ∧ ‖T‖ ≤ c⁻¹ := by
  obtain ⟨e, he⟩ := ContinuousLinearMap.isInvertible_of_coercive A hc hA
  let T := e.symm.toContinuousLinearMap
  have hright : ∀ u, A (T u) = u := by
    intro u
    rw [← he]
    exact e.apply_symm_apply u
  refine ⟨T, hright, ContinuousLinearMap.opNorm_le_bound T (inv_nonneg.mpr hc.le) ?_⟩
  intro v
  let u := T v
  have h : c * ‖u‖ ^ 2 ≤ ‖v‖ * ‖u‖ := calc
    _ ≤ RCLike.re ⟪A u, u⟫_ℂ := hA u
    _ ≤ ‖⟪A u, u⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖A u‖ * ‖u‖ := norm_inner_le_norm _ _
    _ = _ := by rw [show A u = v from hright v]
  by_cases hu : ‖u‖ = 0
  · simpa only [show ‖T v‖ = 0 from hu] using mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg v)
  · have hu' : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    have h' : c * ‖u‖ ≤ ‖v‖ := by nlinarith
    exact (le_inv_mul_iff₀ hc).mpr h'

set_option maxHeartbeats 1000000 in
/-- Poincaré gives a linear-in-radius bound on the value projection. -/
theorem value_projection_ball_norm {n : ℕ} (i : Fin n) (y : E n) {r : ℝ}
    (hr : 0 ≤ r) (hf : volume (Metric.ball y r) ≠ ⊤) :
    ‖euclidCoord hf none‖ ≤ 2 * r := by
  apply ContinuousLinearMap.opNorm_le_bound (euclidCoord hf none) (by positivity)
  intro u
  have hp := poincare_euclidH10 i y hr hf u
  have hpj : ‖(EuclideanSpace.proj (some i) : Jet n →L[ℂ] ℂ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro v
    simpa using PiLp.norm_apply_le v (some i)
  have hn : ‖euclidCoord hf (some i)‖ ≤ 1 := by
    unfold euclidCoord
    calc
      _ ≤ ‖(EuclideanSpace.proj (some i) : Jet n →L[ℂ] ℂ).compLpL 2 (volume.restrict _)‖ *
          ‖(euclidH10 _ hf).subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul (ContinuousLinearMap.norm_compLpL_le _ |>.trans hpj)
        (Submodule.norm_subtypeL_le _) (norm_nonneg ((euclidH10 _ hf).subtypeL)) (by norm_num)
      _ = 1 := one_mul _
  have hc : ‖euclidCoord hf (some i) u‖ ≤ ‖u‖ := by
    calc
      _ ≤ ‖euclidCoord hf (some i)‖ * ‖u‖ := (euclidCoord hf (some i)).le_opNorm u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg u)
      _ = _ := one_mul _
  have hs : ‖euclidCoord hf none u‖ ^ 2 ≤ (2 * r * ‖u‖) ^ 2 := by
    calc
      _ ≤ 4 * r ^ 2 * ‖euclidCoord hf (some i) u‖ ^ 2 := hp
      _ ≤ 4 * r ^ 2 * ‖u‖ ^ 2 := by gcongr
      _ = _ := by ring
  nlinarith [norm_nonneg (euclidCoord hf none u), mul_nonneg hr (norm_nonneg u)]

/-- Quantitative version of the coercive-form solver: the two value maps each
cost one factor of the ball radius. -/
theorem right_inverse_of_coercive_form_norm {n : ℕ} (i : Fin n) (y : E n)
    {r : ℝ} (hr : 0 ≤ r) (hf : volume (Metric.ball y r) ≠ ⊤) (L : Op n)
    (A : euclidH10 (Metric.ball y r) hf →L[ℂ] euclidH10 (Metric.ball y r) hf)
    {c : ℝ} (hc : 0 < c)
    (hA : ∀ u, c * ‖u‖ ^ 2 ≤ RCLike.re ⟪A u, u⟫_ℂ)
    (hpair : ∀ χ, TestFn (Metric.ball y r) χ → ∃ v : euclidH10 (Metric.ball y r) hf,
      (∀ u, ⟪v, A u⟫_ℂ = ∫ x in Metric.ball y r, euclidCoord hf none u x * L.app χ x) ∧
      (∀ f : Lp ℂ 2 (volume.restrict (Metric.ball y r)),
        ⟪euclidCoord hf none v, f⟫_ℂ = ∫ x in Metric.ball y r, f x * χ x)) :
    ∃ R : Lp ℂ 2 (volume.restrict (Metric.ball y r)) →L[ℂ]
          Lp ℂ 2 (volume.restrict (Metric.ball y r)),
      ‖R‖ ≤ (4 * c⁻¹) * r ^ 2 ∧
      ∀ f χ, TestFn (Metric.ball y r) χ →
        (∫ x in Metric.ball y r, R f x * L.app χ x) = ∫ x in Metric.ball y r, f x * χ x := by
  obtain ⟨T, hT, hTnorm⟩ := coercive_inverse_norm A hc hA
  let V := euclidCoord hf none
  have hV : ‖V‖ ≤ 2 * r := value_projection_ball_norm i y hr hf
  have hVadj : ‖V.adjoint‖ ≤ 2 * r := by simpa using hV
  refine ⟨V ∘L T ∘L V.adjoint, ?_, ?_⟩
  · calc
      _ ≤ ‖V‖ * (‖T‖ * ‖V.adjoint‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (2 * r) * (c⁻¹ * (2 * r)) :=
        mul_le_mul hV (mul_le_mul hTnorm hVadj (norm_nonneg _) (inv_nonneg.mpr hc.le))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  · intro f χ hχ
    obtain ⟨v, hv, hv'⟩ := hpair χ hχ
    let u := T (V.adjoint f)
    have heu : A u = V.adjoint f := hT _
    change (∫ x in Metric.ball y r, V u x * L.app χ x) = _
    rw [← hv u, heu, ContinuousLinearMap.adjoint_inner_right, hv']

end LocalCalderon.Thm21.GB
