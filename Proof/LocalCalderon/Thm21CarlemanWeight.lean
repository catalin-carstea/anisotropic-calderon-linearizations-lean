module

public import Proof.LocalCalderon.Thm21CarlemanCore
import Mathlib

/-! Coefficients for the weight `τ ψ` and the pointwise-to-integral Carleman step.

Adapted from `Proof/LocalCalderon/CarlemanWeight.lean` and `CarlemanGain.lean`
(Leanflow-v2 paper `anisotropic-calderon-linearizations`). -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ContDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Carleman

variable {d : ℕ}

section
variable {a : Fin d → Fin d → (E d) → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i) {ψ : (E d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (τ : ℝ)

include ha hψ in
theorem tw_X_eq : (fun j y => ∑ k, a j k y * pd k (fun z => τ * ψ z) y) =
    fun j z => τ * bv a ψ j z := by
  funext j y
  simp (disch := fun_prop) only [pd_const_mul, bv_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

include ha hψ in
theorem tw_q_eq : (fun y => ∑ i, ∑ k, a i k y * pd i (fun z => τ * ψ z) y *
      pd k (fun z => τ * ψ z) y) = fun z => τ ^ 2 * Nf a ψ z := by
  funext y
  simp (disch := fun_prop) only [pd_const_mul]
  simp only [Nf_apply, bv_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

include ha hψ in
theorem tw_grad_coeff (x : E d) (ξ : Fin d → ℝ) :
    Mgrad a (fun j z => τ * bv a ψ j z) x ξ = τ * E1 a ψ x ξ := by
  have hB := contDiff_bv ha hψ
  have hD (i j : Fin d) : pd i (fun y => τ * bv a ψ j y) x = τ * pd i (bv a ψ j) x :=
    pd_const_mul τ (hB j) x
  simp only [Mgrad, E1, hD]
  have h1 : (∑ i, ∑ j, ∑ l, a i l x * ξ l * (τ * pd i (bv a ψ j) x) * ξ j) =
      τ * ∑ i, ∑ j, ∑ l, a i l x * ξ l * pd i (bv a ψ j) x * ξ j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have h2 : (∑ j, τ * bv a ψ j x * ∑ i, ∑ k, pd j (a i k) x * ξ i * ξ k) =
      τ * ∑ j, bv a ψ j x * ∑ i, ∑ k, pd j (a i k) x * ξ i * ξ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]; ring

include ha hψ in
theorem tw_zero_coeff (x : E d) :
    mzero a (fun j z => τ * bv a ψ j z) (fun z => τ ^ 2 * Nf a ψ z) x =
      2 * τ ^ 3 * Pf a ψ x - τ * Lop a (divV (bv a ψ)) x := by
  have hB := contDiff_bv ha hψ
  have hN := contDiff_Nf ha hψ
  have hD (j : Fin d) : pd j (fun z => τ ^ 2 * Nf a ψ z) x = τ ^ 2 * pd j (Nf a ψ) x :=
    pd_const_mul _ hN x
  simp only [mzero, hD, divV_smul hB, Lop_smul ha (contDiff_divV hB)]
  have : (∑ j, τ * bv a ψ j x * (τ ^ 2 * pd j (Nf a ψ) x)) = τ ^ 3 * Pf a ψ x := by
    simp only [Pf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

end

section
variable {a : Fin d → Fin d → (E d) → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i) {ψ : (E d) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {X : Fin d → (E d) → ℝ} (hX : ∀ j, ContDiff ℝ ∞ (X j))
    {q θ : (E d) → ℝ} (hq : ContDiff ℝ ∞ q) (hθ : ContDiff ℝ ∞ θ)

include ha hsymm hψ hX hq hθ in
/-- Pointwise-to-integral step for the weight `τ ψ`, keeping `ε ‖B v‖²`. -/
theorem carleman_of_pointwise_eps (τ κ ε m1 m0 : ℝ)
    (hXe : (fun j y => ∑ k, a j k y * pd k (fun z => τ * ψ z) y) = X)
    (hqe : (fun y => ∑ i, ∑ k, a i k y * pd i (fun z => τ * ψ z) y *
      pd k (fun z => τ * ψ z) y) = q)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {K : Set (E d)} (hK : IsCompact K)
    (hpt : ∀ x ∈ K, ∀ ξ : Fin d → ℝ, m1 * nsq ξ ≤ Mgrad a X x ξ +
      2 * κ * θ x * quad a x ξ + ε * (2 * (∑ j, X j x * ξ j) ^ 2))
    (hz : ∀ x ∈ K, m0 ≤ mzero a X q x - κ * Lop a θ x - 2 * κ * θ x * q x - κ * θ x ^ 2 -
      ε * divV X x ^ 2)
    {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (hws : tsupport w ⊆ K) :
    m1 * (∫ x, nsq (grad (fun y => Real.exp (τ * ψ y) * w y) x)) +
      m0 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) ≤
      ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2 := by
  have hΦ : ContDiff ℝ ∞ (fun z => τ * ψ z) := by fun_prop
  set v : E d → ℝ := fun z => Real.exp (τ * ψ z) * w z with hv_def
  have hv : ContDiff ℝ ∞ v := by fun_prop
  have hwc : HasCompactSupport w := IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hws
  have hvc : HasCompactSupport v := hwc.mul_left
  have hvK : tsupport v ⊆ K := (tsupport_mul_subset_right).trans hws
  have hwv : w = fun y => Real.exp (-(τ * ψ y)) * v y := by
    funext y; simp only [hv_def, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul]
  have hconj : ∀ x, Lop a w x = Real.exp (-(τ * ψ x)) * (Sop a q v x + Bop X v x) := by
    intro x
    rw [hwv, conj_identity ha hsymm hΦ hv x, hXe, hqe]
  obtain ⟨hQi, hBi, hQle⟩ := integral_Qfun_eps_le ha hsymm hX hq hθ hv hvc hκ0 hκ1 hε0 hε1
  have hvvi : Integrable (fun x => v x * v x) :=
    integrable_of_contDiff_hasCompactSupport (hv.mul hv) (hvc.mul_left)
  have hnsqi : Integrable (fun x => nsq (grad v x)) := by
    refine integrable_of_vanish (v := v) (contDiff_nsq_grad hv).continuous hvc ?_
    intro x hx
    obtain ⟨-, h1, -⟩ := vanish_outside hx
    have hg : grad v x = 0 := funext h1
    simp [hg, nsq]
  have hww : (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) = ∫ x, v x * v x := by
    congr 1; funext x
    simp only [hv_def]
    rw [show 2 * τ * ψ x = τ * ψ x + τ * ψ x by ring, Real.exp_add]
    ring
  calc m1 * (∫ x, nsq (grad v x)) + m0 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2)
      = ∫ x, (m1 * nsq (grad v x) + m0 * (v x * v x)) := by
        rw [hww, integral_add (hnsqi.const_mul _) (hvvi.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ (∫ x, Qfun a X q θ κ v x) + ε * ∫ x, (Bop X v x) ^ 2 := by
        rw [← integral_const_mul, ← integral_add hQi (hBi.const_mul ε)]
        apply integral_mono ((hnsqi.const_mul _).add (hvvi.const_mul _))
          (hQi.add (hBi.const_mul ε))
        intro x
        by_cases hx : x ∈ K
        · have h1 := hpt x hx (grad v x)
          have h2 := mul_le_mul_of_nonneg_right (hz x hx) (mul_self_nonneg (v x))
          simp only [Qfun, Pi.add_apply, Bop, grad] at h1 h2 ⊢
          nlinarith [mul_nonneg hε0 (sq_nonneg (∑ j, X j x * pd j v x + divV X x * v x))]
        · obtain ⟨h0, h1, -⟩ := vanish_outside (fun h => hx (hvK h))
          have hg : grad v x = 0 := funext h1
          simp [Qfun, Pi.add_apply, hg, h0, Mgrad, quad, nsq, Bop, h1]
    _ ≤ _ := hQle
    _ = ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2 := by
        congr 1; funext x
        rw [hconj x, mul_pow, ← mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add,
          show 2 * τ * ψ x + (-(τ * ψ x) + -(τ * ψ x)) = 0 by ring,
          Real.exp_zero, one_mul]

end

end LocalCalderon.Carleman
