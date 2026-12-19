module

public import Proof.LocalCalderon.InteriorH2Trunc
import Mathlib

/-! Pointwise bounds for the differentiated equation's data. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

/-- A continuous majorant of all coefficients. -/
def Phi (m : E n → Matrix (Fin n) (Fin n) ℝ) (zt : Fin n → E n → ℂ) (x : E n) : ℝ :=
  (∑ i, ‖zt i x‖) + (∑ i, ∑ l, ‖d1 (zt i) l x‖) +
    ∑ i, ∑ k, ∑ l, |d1 (fun y => m y i k) l x|

theorem continuous_Phi {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m)
    {zt : Fin n → E n → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (zt i)) : Continuous (Phi m zt) := by
  unfold Phi
  refine ((continuous_finsetSum _ fun i _ => (hz i).continuous.norm).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
      (contDiff_d1_top (hz i) l).continuous.norm)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun l _ => (contDiff_d1_top (hm.smooth i k) l).continuous.abs)

theorem Phi_nonneg (m : E n → Matrix (Fin n) (Fin n) ℝ) (zt : Fin n → E n → ℂ) (x : E n) :
    0 ≤ Phi m zt x := by
  unfold Phi
  positivity

theorem bound2 {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m)
    {zt : Fin n → E n → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (zt i)) {S : Set (E n)} (hS : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (l : Fin n) (w : Fin n → E n → ℂ) (g : E n → ℂ), ∀ x ∈ S,
      ‖w l x‖ ^ 2 + ‖G2 zt w l x‖ ^ 2 + ∑ k, ‖H2 m zt g w l k x‖ ^ 2 ≤
        B * ((∑ i, ‖w i x‖ ^ 2) + ‖g x‖ ^ 2) := by
  obtain ⟨B0, hB0⟩ := hS.exists_bound_of_continuousOn (continuous_Phi hm hz).continuousOn
  have hB0' : ∀ x ∈ S, Phi m zt x ≤ B0 := fun x hx =>
    (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hB0 x hx)
  set M : ℝ := max B0 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hPM : ∀ x ∈ S, Phi m zt x ≤ M := fun x hx => (hB0' x hx).trans (le_max_left _ _)
  refine ⟨(1 + 4 * M ^ 2 + 8 * n * M ^ 2) * n + 2 * n, by positivity, ?_⟩
  intro l w g x hx
  have hP := hPM x hx
  set Wn : ℝ := ∑ i, ‖w i x‖ with hWn
  have hWn0 : 0 ≤ Wn := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hwi : ∀ i, ‖w i x‖ ≤ Wn := fun i =>
    Finset.single_le_sum (f := fun i => ‖w i x‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  have hn1 : 0 ≤ ∑ i, ‖zt i x‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hn2 : 0 ≤ ∑ i, ∑ l, ‖d1 (zt i) l x‖ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  have hn3 : 0 ≤ ∑ i, ∑ k, ∑ l, |d1 (fun y => m y i k) l x| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hP' : (∑ i, ‖zt i x‖) + (∑ i, ∑ l, ‖d1 (zt i) l x‖) +
      ∑ i, ∑ k, ∑ l, |d1 (fun y => m y i k) l x| ≤ M := hP
  have hA1 : ∑ i, ‖zt i x‖ ≤ M := by linarith
  have hA2 : ∀ l, ∑ i, ‖d1 (zt i) l x‖ ≤ M := fun l => by
    have : ∑ i, ‖d1 (zt i) l x‖ ≤ ∑ i, ∑ l, ‖d1 (zt i) l x‖ :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun l => ‖d1 (zt i) l x‖)
        (fun l _ => norm_nonneg _) (Finset.mem_univ l)
    linarith
  have hA3 : ∀ k l, ∑ i, |d1 (fun y => m y i k) l x| ≤ M := fun k l => by
    have : ∑ i, |d1 (fun y => m y i k) l x| ≤ ∑ i, ∑ k, ∑ l, |d1 (fun y => m y i k) l x| :=
      Finset.sum_le_sum fun i _ => (Finset.single_le_sum (f := fun l => |d1 (fun y => m y i k) l x|)
        (fun l _ => abs_nonneg _) (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun k => ∑ l, |d1 (fun y => m y i k) l x|)
          (fun k _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ k))
    linarith
  have hzk : ∀ k, ‖zt k x‖ ≤ M := fun k =>
    (Finset.single_le_sum (f := fun i => ‖zt i x‖) (fun i _ => norm_nonneg _)
      (Finset.mem_univ k)).trans hA1
  have hG : ‖G2 zt w l x‖ ≤ 2 * M * Wn := by
    unfold G2
    have e1 : ‖(∑ i, d1 (zt i) i x) * w l x‖ ≤ M * Wn := by
      rw [norm_mul]
      refine mul_le_mul ?_ (hwi l) (norm_nonneg _) hM0
      refine (norm_sum_le _ _).trans ?_
      have : ∑ i, ‖d1 (zt i) i x‖ ≤ ∑ i, ∑ l, ‖d1 (zt i) l x‖ :=
        Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun l => ‖d1 (zt i) l x‖)
          (fun l _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    have e2 : ‖∑ i, w i x * d1 (zt i) l x‖ ≤ M * Wn := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖w i x * d1 (zt i) l x‖ ≤ ∑ i, Wn * ‖d1 (zt i) l x‖ :=
            Finset.sum_le_sum fun i _ => by
              rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hwi i) (norm_nonneg _)
        _ = Wn * ∑ i, ‖d1 (zt i) l x‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ Wn * M := mul_le_mul_of_nonneg_left (hA2 l) hWn0
        _ = M * Wn := mul_comm _ _
    calc _ ≤ ‖(∑ i, d1 (zt i) i x) * w l x‖ + ‖∑ i, w i x * d1 (zt i) l x‖ := norm_sub_le _ _
      _ ≤ 2 * M * Wn := by linarith
  have hH : ∀ k, ‖H2 m zt g w l k x‖ ≤ ‖g x‖ + 2 * M * Wn := fun k => by
    unfold H2
    have e1 : ‖(if k = l then g x else 0)‖ ≤ ‖g x‖ := by split_ifs <;> simp
    have e2 : ‖w l x * zt k x‖ ≤ M * Wn := by
      rw [norm_mul]
      calc ‖w l x‖ * ‖zt k x‖ ≤ Wn * M := mul_le_mul (hwi l) (hzk k) (norm_nonneg _) hWn0
        _ = M * Wn := mul_comm _ _
    have e3 : ‖∑ i, w i x * ((d1 (fun y => m y i k) l x : ℝ) : ℂ)‖ ≤ M * Wn := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖w i x * ((d1 (fun y => m y i k) l x : ℝ) : ℂ)‖
          ≤ ∑ i, Wn * |d1 (fun y => m y i k) l x| := Finset.sum_le_sum fun i _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hwi i) (abs_nonneg _)
        _ = Wn * ∑ i, |d1 (fun y => m y i k) l x| := (Finset.mul_sum _ _ _).symm
        _ ≤ Wn * M := mul_le_mul_of_nonneg_left (hA3 k l) hWn0
        _ = M * Wn := mul_comm _ _
    calc _ ≤ ‖(if k = l then g x else 0) - w l x * zt k x‖ +
          ‖∑ i, w i x * ((d1 (fun y => m y i k) l x : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(if k = l then g x else 0)‖ + ‖w l x * zt k x‖ +
          ‖∑ i, w i x * ((d1 (fun y => m y i k) l x : ℝ) : ℂ)‖ := by
          gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  have hsq : ‖w l x‖ ^ 2 ≤ Wn ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hwi l) 2
  have hG2 : ‖G2 zt w l x‖ ^ 2 ≤ (2 * M * Wn) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hG 2
  have hHs : ∑ k, ‖H2 m zt g w l k x‖ ^ 2 ≤ n * (‖g x‖ + 2 * M * Wn) ^ 2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun k => ‖H2 m zt g w l k x‖ ^ 2)
      ((‖g x‖ + 2 * M * Wn) ^ 2) (fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hH k) 2)
    simpa using this
  have hWn2 : Wn ^ 2 ≤ n * ∑ i, ‖w i x‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => ‖w i x‖)
    simpa using this
  have hSw : 0 ≤ ∑ i, ‖w i x‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  have hg2 : 0 ≤ ‖g x‖ ^ 2 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hT : (‖g x‖ + 2 * M * Wn) ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 8 * M ^ 2 * Wn ^ 2 := by
    nlinarith [sq_nonneg (‖g x‖ - 2 * M * Wn)]
  have hc : 0 ≤ 1 + 4 * M ^ 2 + 8 * n * M ^ 2 := by positivity
  calc ‖w l x‖ ^ 2 + ‖G2 zt w l x‖ ^ 2 + ∑ k, ‖H2 m zt g w l k x‖ ^ 2
      ≤ Wn ^ 2 + (2 * M * Wn) ^ 2 + n * (2 * ‖g x‖ ^ 2 + 8 * M ^ 2 * Wn ^ 2) := by
        have := mul_le_mul_of_nonneg_left hT hn0
        linarith
    _ = (1 + 4 * M ^ 2 + 8 * n * M ^ 2) * Wn ^ 2 + 2 * n * ‖g x‖ ^ 2 := by ring
    _ ≤ (1 + 4 * M ^ 2 + 8 * n * M ^ 2) * (n * ∑ i, ‖w i x‖ ^ 2) + 2 * n * ‖g x‖ ^ 2 := by
        gcongr
    _ ≤ ((1 + 4 * M ^ 2 + 8 * n * M ^ 2) * n + 2 * n) * (∑ i, ‖w i x‖ ^ 2 + ‖g x‖ ^ 2) := by
        have h1 : 0 ≤ (1 + 4 * M ^ 2 + 8 * n * M ^ 2) * n * ‖g x‖ ^ 2 := by positivity
        have h2 : 0 ≤ 2 * n * ∑ i, ‖w i x‖ ^ 2 := by positivity
        nlinarith

end LocalCalderon.Thm21.IH
