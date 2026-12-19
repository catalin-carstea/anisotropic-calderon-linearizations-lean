module
public import Proof.LocalCalderon.CollarF2WeakCutoff
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open LocalCalderon.Thm21
open scoped ContDiff BigOperators
set_option maxSynthPendingDepth 4
variable {n : ℕ}

/-- The factor-wise commutator with a scalar cutoff, evaluated on the first
kernel jet. -/
@[expose] noncomputable def factorCutoffComm (L : Op n) (project : P n → E n)
    (directions : Fin n → P n) (φ : P n → ℝ) (H : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) (p : P n) : ℂ := by
  let D := fderiv ℝ φ p
  let DD := fderiv ℝ (fderiv ℝ φ) p
  exact -(∑ i, ∑ j, L.a (project p) i j *
    (D (directions i) • DH p (directions j) + D (directions j) • DH p (directions i) +
      DD (directions i) (directions j) • H p)) +
    (∑ i, L.b (project p) i * (D (directions i) • H p))

theorem cutoffJetFirst_apply (φ : P n → ℝ) (H : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) (p u : P n) :
    cutoffJetFirst φ H DH p u = φ p • DH p u + fderiv ℝ φ p u • H p := by
  simp [cutoffJetFirst, cutoffJetMap]

theorem cutoffJetSecond_apply {φ : P n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
    (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (p u v : P n) :
    cutoffJetSecond φ H DH D2H p u v =
      φ p • D2H p u v + (fderiv ℝ φ p u • DH p v + fderiv ℝ φ p v • DH p u +
        fderiv ℝ (fderiv ℝ φ) p u v • H p) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p
  have hDD : fderiv ℝ (cutoffJetMap φ) p =
      (StrongDual.smulRightL ℝ (P n) ℂ).comp (fderiv ℝ (fderiv ℝ φ) p) :=
    ((StrongDual.smulRightL ℝ (P n) ℂ).hasFDerivAt.comp p hD.hasFDerivAt).fderiv
  rw [cutoffJetSecond, hDD]
  simp [cutoffJetMap, add_assoc]

/-- The two-jet Leibniz formula directly in the factor operator interface. -/
theorem factorJet_cutoff (L : Op n) (project : P n → E n) (directions : Fin n → P n)
    {φ : P n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
    (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (p : P n) :
    factorJet L project directions (fun q => φ q • H q) (cutoffJetFirst φ H DH)
      (cutoffJetSecond φ H DH D2H) p =
      φ p • factorJet L project directions H DH D2H p +
        factorCutoffComm L project directions φ H DH p := by
  simp only [factorJet, factorCutoffComm, cutoffJetFirst_apply, cutoffJetSecond_apply hφ,
    Complex.real_smul, mul_neg, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]
  ring

/-- The commutator charges the first cutoff derivative against the first
kernel jet, and the first and second cutoff derivatives against the value. -/
theorem factorCutoffComm_norm (L : Op n) (project : P n → E n) (directions : Fin n → P n)
    (φ : P n → ℝ) (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (p : P n)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i j, ‖L.a (project p) i j‖ ≤ A) (hb : ∀ i, ‖L.b (project p) i‖ ≤ B)
    (hd : ∀ i, ‖directions i‖ ≤ 1) :
    let D := ‖fderiv ℝ φ p‖
    let DD := ‖fderiv ℝ (fderiv ℝ φ) p‖
    ‖factorCutoffComm L project directions φ H DH p‖ ≤
      2 * ((n : ℝ) ^ 2 * A) * D * ‖DH p‖ +
      (((n : ℝ) ^ 2 * A) * DD + (n : ℝ) * B * D) * ‖H p‖ := by
  let D := ‖fderiv ℝ φ p‖
  let DD := ‖fderiv ℝ (fderiv ℝ φ) p‖
  let U := ‖H p‖
  let G := ‖DH p‖
  have eval_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : P n →L[ℝ] F) (i : Fin n) : ‖T (directions i)‖ ≤ ‖T‖ := by
    have h := mul_le_mul_of_nonneg_left (hd i) (norm_nonneg T)
    exact (T.le_opNorm (directions i)).trans (by simpa only [mul_one] using h)
  have he (i j : Fin n) :
      ‖fderiv ℝ (fderiv ℝ φ) p (directions i) (directions j)‖ ≤ DD :=
    (eval_le ((fderiv ℝ (fderiv ℝ φ) p) (directions i)) j).trans
      (eval_le (fderiv ℝ (fderiv ℝ φ) p) i)
  have hp (i j : Fin n) :
      ‖L.a (project p) i j * (fderiv ℝ φ p (directions i) • DH p (directions j) +
        fderiv ℝ φ p (directions j) • DH p (directions i) +
        fderiv ℝ (fderiv ℝ φ) p (directions i) (directions j) • H p)‖ ≤
          A * (2 * D * G + DD * U) := by
    have hnorm := (norm_add_le
      (fderiv ℝ φ p (directions i) • DH p (directions j) +
        fderiv ℝ φ p (directions j) • DH p (directions i))
      (fderiv ℝ (fderiv ℝ φ) p (directions i) (directions j) • H p)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    simp only [norm_mul]
    refine mul_le_mul (ha i j) (hnorm.trans ?_) (norm_nonneg _) hA
    rw [norm_smul, norm_smul, norm_smul, two_mul, add_mul]
    exact add_le_add (add_le_add
      (mul_le_mul (eval_le _ i) (eval_le _ j) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (eval_le _ j) (eval_le _ i) (norm_nonneg _) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right (he i j) (norm_nonneg _))
  have hl (i : Fin n) :
      ‖L.b (project p) i * (fderiv ℝ φ p (directions i) • H p)‖ ≤ B * (D * U) := by
    rw [norm_mul, norm_smul]
    exact mul_le_mul (hb i) (mul_le_mul_of_nonneg_right (eval_le _ i) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB
  unfold factorCutoffComm
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have hsumP := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum
    (fun i _ => (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => hp i j)))
  have hsumL := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hl i)
  refine (add_le_add hsumP hsumL).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.factorJet_cutoff
#print axioms LocalCalderon.Thm21.Geom.Trace.factorCutoffComm_norm
