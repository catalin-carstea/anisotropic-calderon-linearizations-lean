module
public import Proof.LocalCalderon.ENodeE1SliceApp
public import Proof.LocalCalderon.ENodeE1Bound
import Mathlib

/-! # E1: the commutator bound on one slice

`e12_coef_bd`: on the band the commutator coefficients are `O(r⁻¹)` (first order) and `O(r⁻²)`
(zeroth order), from the cut regularity `‖∂ᵏθ‖ ≤ Cⱼ r⁻ᵏ`.
`e12_final_est`: the slice estimate in the form of `pair1`/`pair2`.
`e12_pair1_core`: the bound `pair1` for the masked commutator `R₁` on a good slice. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The constant of the commutator bounds. -/
def e12Cc (n : ℕ) (Kc : ℝ) (Cj : ℕ → ℝ) : ℝ :=
  n * (n * (2 * |Kc| * |Cj 1|)) +
    (n * (n * (|Kc| * |Cj 2|)) + n * ((2 * n + 1) * |Kc| * |Cj 1|))

theorem e12_Cc_nonneg (n : ℕ) (Kc : ℝ) (Cj : ℕ → ℝ) : 0 ≤ e12Cc n Kc Cj := by
  unfold e12Cc; positivity

theorem e12_coef_bd (C : Collar n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ}
    (hreg : ContDiffOn ℝ ∞ (C.cut θ₀ m s) (e12Z C)) {Cj : ℕ → ℝ}
    (hbd : ∀ k : ℕ, ∀ p : P n, p.2 ∈ interior C.Y →
      ‖iteratedFDeriv ℝ k (C.cut θ₀ m s) p‖ ≤ Cj k * C.r m s p.2 ^ (-(k : ℝ)))
    {p : P n} (hp : p ∈ e12Z C) (hr : 0 < C.r m s p.2) (hr1 : C.r m s p.2 ≤ 1)
    {A : P n → Matrix (Fin n) (Fin n) ℂ} {b : P n → Fin n → ℂ} {δ : Fin n → Fin n ⊕ Fin n}
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hA : ∀ i k, ‖A p i k‖ ≤ a₀)
    (hb : ∀ i, ‖b p i‖ ≤ b₀) :
    (∀ k, ‖e12W A (e12Th C θ₀ m s) δ k p‖ ≤ (n * (2 * a₀ * |Cj 1|)) * (C.r m s p.2)⁻¹) ∧
    ‖e12V A b (e12Th C θ₀ m s) δ p‖ ≤
      (n * (n * (a₀ * |Cj 2|)) + n * (b₀ * |Cj 1|)) * ((C.r m s p.2) ^ 2)⁻¹ := by
  set r := C.r m s p.2 with hrdef
  have hc : ContDiffAt ℝ ∞ (C.cut θ₀ m s) p := hreg.contDiffAt ((e12_Z_open C).mem_nhds hp)
  have hΘ2 : ContDiffAt ℝ 2 (e12Th C θ₀ m s) p :=
    ((Complex.ofRealCLM.contDiff.contDiffAt).comp p hc).of_le (by simp)
  have ht1 : ∀ i, ‖pd (e12Th C θ₀ m s) (δ i) p‖ ≤ |Cj 1| * r⁻¹ := fun i => by
    refine (e12_pd_le _ _ _).trans ((e12_Th_iter_le C hreg hp 1).trans ((hbd 1 p hp).trans ?_))
    rw [show (-((1 : ℕ) : ℝ)) = -1 by simp, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 hr.le)
  have ht2 : ∀ i k, ‖pd (pd (e12Th C θ₀ m s) (δ k)) (δ i) p‖ ≤ |Cj 2| * (r ^ 2)⁻¹ :=
    fun i k => by
    refine (e12_pd2_le hΘ2 _ _).trans ((e12_Th_iter_le C hreg hp 2).trans ((hbd 2 p hp).trans ?_))
    rw [show (-((2 : ℕ) : ℝ)) = -(2 : ℝ) by simp, Real.rpow_neg hr.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by simp, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  refine ⟨fun k => ?_, ?_⟩
  · refine (e12_W_bound hA ht1 k).trans (le_of_eq ?_)
    ring
  · refine (e12_V_bound hA hb ht1 ht2).trans ?_
    have hrr : r⁻¹ ≤ (r ^ 2)⁻¹ := by
      rw [inv_le_inv₀ hr (by positivity)]
      nlinarith
    have h1 : 0 ≤ |Cj 1| := abs_nonneg _
    have h2 : 0 ≤ |Cj 2| := abs_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have e : (n : ℝ) * (n * (a₀ * (|Cj 2| * (r ^ 2)⁻¹))) + n * (b₀ * (|Cj 1| * r⁻¹)) ≤
        n * (n * (a₀ * (|Cj 2| * (r ^ 2)⁻¹))) + n * (b₀ * (|Cj 1| * (r ^ 2)⁻¹)) := by
      gcongr
    refine e.trans (le_of_eq ?_)
    ring

theorem e12_pt_est {cw cv r S D Φ : ℝ} (hcw : 0 ≤ cw) (hcv : 0 ≤ cv) (hr : 0 < r)
    (hS : S ≤ n * D) (hD : 0 ≤ D) (hΦ : 0 ≤ Φ) :
    cw * r⁻¹ * S + cv * (r ^ 2)⁻¹ * Φ ≤ (n * cw + cv) * ((r ^ 2)⁻¹ * Φ + r⁻¹ * D) := by
  have hr1 : 0 < r⁻¹ := inv_pos.2 hr
  have hr2 : 0 < (r ^ 2)⁻¹ := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : cw * r⁻¹ * S ≤ cw * r⁻¹ * (n * D) :=
    mul_le_mul_of_nonneg_left hS (mul_nonneg hcw hr1.le)
  have e2 : 0 ≤ n * cw * ((r ^ 2)⁻¹ * Φ) := by positivity
  have e3 : 0 ≤ cv * (r⁻¹ * D) := by positivity
  nlinarith

theorem e12_norm_sum_axis_le (L : E n →L[ℝ] ℂ) : (∑ k, ‖L (axis k)‖) ≤ n * ‖L‖ := by
  calc (∑ k, ‖L (axis k)‖) ≤ ∑ _k : Fin n, ‖L‖ := Finset.sum_le_sum fun k _ => by
        simpa [e12_norm_axis] using L.le_opNorm (axis k)
    _ = n * ‖L‖ := by simp

/-- The slice estimate in the form of `pair1`/`pair2`. -/
theorem e12_final_est {u φ : E n → ℂ} {A : Set (E n)} {r : E n → ℝ} (hr : ∀ z, 0 < r z)
    {cw cv : ℝ} (hcw : 0 ≤ cw) (hcv : 0 ≤ cv) :
    (∫⁻ z, A.indicator (fun z => ‖u z‖ₑ * ENNReal.ofReal
        (cw * (r z)⁻¹ * (∑ k, ‖fderiv ℝ φ z (axis k)‖) + cv * ((r z) ^ 2)⁻¹ * ‖φ z‖)) z) ≤
      ENNReal.ofReal (n * cw + cv) * ∫⁻ z in A, ‖u z‖ₑ *
        ENNReal.ofReal (((r z) ^ 2)⁻¹ * ‖φ z‖ + (r z)⁻¹ * ‖fderiv ℝ φ z‖) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_indicator_le _ _).trans (lintegral_mono fun z => ?_)
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  exact e12_pt_est hcw hcv (hr z) (e12_norm_sum_axis_le _) (norm_nonneg _) (norm_nonneg _)

end LocalCalderon.Thm21.E12
