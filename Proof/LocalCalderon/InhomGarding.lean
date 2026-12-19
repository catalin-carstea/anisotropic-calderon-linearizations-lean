module

public import Proof.LocalCalderon.InhomForm
import Proof.LocalCalderon.InteriorH2Energy
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate

variable {n : ℕ}

theorem pointwise_garding {a : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℂ} {c : ℂ}
    {lam M Q : ℝ} (hlam : 0 < lam) (hM : ∀ i, ‖b i‖ ≤ M) (hQ : ‖c‖ ≤ Q)
    (ha : ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ ∑ i, ∑ k, ξ i * a i k * ξ k)
    (v : Jet n) :
    lam / 2 * (∑ i, ‖v (some i)‖ ^ 2) ≤
      ((∑ i, ∑ k, conj (v (some i)) * ((a i k : ℂ) * v (some k))) +
        (∑ i, conj (v (some i)) * (b i * v none)) +
        conj (v none) * (c * v none)).re +
        ((n : ℝ) * (M ^ 2 / (2 * lam)) + Q) * ‖v none‖ ^ 2 := by
  have hpos := IH.coerc_complex ha (fun k => v (some k))
  have he : (∑ i, (∑ k, (a i k : ℂ) * v (some k)) * conj (v (some i))) =
      ∑ i, ∑ k, conj (v (some i)) * ((a i k : ℂ) * v (some k)) := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [he] at hpos
  have hcross : ∀ i, -(conj (v (some i)) * (b i * v none)).re ≤
      lam / 2 * ‖v (some i)‖ ^ 2 + M ^ 2 / (2 * lam) * ‖v none‖ ^ 2 := by
    intro i
    have hbound : ‖conj (v (some i)) * (b i * v none)‖ ≤
        M * ‖v none‖ * ‖v (some i)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_conj]
      calc
        _ ≤ ‖v (some i)‖ * (M * ‖v none‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hbound.trans ?_))
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * lam by positivity)).1
    have hscale : (lam / 2 * ‖v (some i)‖ ^ 2 + M ^ 2 / (2 * lam) * ‖v none‖ ^ 2) * (2 * lam) =
        (lam * ‖v (some i)‖) ^ 2 + (M * ‖v none‖) ^ 2 := by
      field_simp
      <;> ring
    rw [mul_comm (2 * lam) (_ + _), hscale]
    nlinarith [sq_nonneg (lam * ‖v (some i)‖ - M * ‖v none‖)]
  have hbnd := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcross i
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hbnd
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbnd
  have hc : -(conj (v none) * (c * v none)).re ≤ Q * ‖v none‖ ^ 2 := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc
      _ ≤ ‖v none‖ * (Q * ‖v none‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  simp only [Complex.add_re, Complex.re_sum] at hpos hbnd ⊢
  linarith only [hpos, hbnd, hc]

end LocalCalderon.Thm21.Inhom
