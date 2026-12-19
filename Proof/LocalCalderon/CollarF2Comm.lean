module

public import Proof.LocalCalderon.PropGermH2
import Proof.LocalCalderon.PropGermInterp
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open LocalCalderon.Thm21
open scoped ContDiff
variable {n : ℕ}

/-- For the cutoff commutator, only the first cutoff jet multiplies the
derivative of the kernel. Keeping this distinction yields precisely the
transition powers `z⁻² |DH|² + z⁻⁴ |H|²`. -/
theorem norm_comm_split (L : Op n) (χ : E n → ℝ) (H : E n → ℂ)
    (DH : E n → E n →L[ℝ] ℂ) (x : E n) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ i j, ‖L.a x i j‖ ≤ A)
    (hb : ∀ i, ‖L.b x i‖ ≤ B) :
    let d := ‖fderiv ℝ χ x‖
    let e := ‖fderiv ℝ (fderiv ℝ χ) x‖
    ‖PG.comm L χ H DH x‖ ≤ 2 * ((n : ℝ) ^ 2 * A) * d * ‖DH x‖ +
      (((n : ℝ) ^ 2 * A) * e + (n : ℝ) * B * d) * ‖H x‖ := by
  let d := ‖fderiv ℝ χ x‖
  let e := ‖fderiv ℝ (fderiv ℝ χ) x‖
  let U := ‖H x‖
  let G := ‖DH x‖
  have hd (i : Fin n) : ‖fderiv ℝ χ x (axis i)‖ ≤ d := by
    simpa [d, PG.norm_axis] using (fderiv ℝ χ x).le_opNorm (axis i)
  have he (i j : Fin n) : ‖fderiv ℝ (fderiv ℝ χ) x (axis i) (axis j)‖ ≤ e := by
    simpa [e, PG.norm_axis] using (fderiv ℝ (fderiv ℝ χ) x).le_opNorm₂ (axis i) (axis j)
  have hG (i : Fin n) : ‖DH x (axis i)‖ ≤ G := by
    simpa [G, PG.norm_axis] using (DH x).le_opNorm (axis i)
  have hp (i j : Fin n) :
      ‖L.a x i j * (fderiv ℝ χ x (axis i) • DH x (axis j) +
        fderiv ℝ χ x (axis j) • DH x (axis i) +
        fderiv ℝ (fderiv ℝ χ) x (axis i) (axis j) • H x)‖ ≤ A * (2 * d * G + e * U) := by
    have hnorm := (norm_add_le
      (fderiv ℝ χ x (axis i) • DH x (axis j) + fderiv ℝ χ x (axis j) • DH x (axis i))
      (fderiv ℝ (fderiv ℝ χ) x (axis i) (axis j) • H x)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    simp only [norm_mul]
    refine mul_le_mul (ha i j) (hnorm.trans ?_) (norm_nonneg _) hA
    rw [norm_smul, norm_smul, norm_smul, two_mul, add_mul]
    exact add_le_add (add_le_add
      (mul_le_mul (hd i) (hG j) (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul (hd j) (hG i) (norm_nonneg _) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_right (he i j) (norm_nonneg _))
  have hl (i : Fin n) : ‖L.b x i * (fderiv ℝ χ x (axis i) • H x)‖ ≤ B * (d * U) := by
    rw [norm_mul, norm_smul]
    exact mul_le_mul (hb i) (mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB
  unfold PG.comm
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have hsumP := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum
    (fun i _ => (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => hp i j)))
  have hsumL := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hl i)
  refine (add_le_add hsumP hsumL).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.norm_comm_split
