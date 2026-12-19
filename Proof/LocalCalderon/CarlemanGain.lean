module

public import Proof.LocalCalderon.CarlemanWeight
public import Proof.LocalCalderon.CarlemanBounds
import Mathlib

/-! Carleman estimate with `τ³`/`τ` gains for the divergence-form operator `div(a∇·)`.

Adapted from `Proof/CalderonN/Carleman.lean` (calderon-theorem-1-1 project), itself adapted from
`Calderon/CollaboratorUCPCarlemanOct17.lean` at d6704c49395a38eb07e0249afeb8ea83d67971cc.
The earlier estimate only keeps the zero-order term with constant `1`; here we retain
`τ³ ∫ e^{2τφ} w²` and `τ ∫ e^{2τφ} |∇w|²`, which is what is needed to absorb first-order and
zero-order perturbations. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric
open scoped ContDiff Matrix.Norms.Elementwise
namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- Squared Euclidean length of a coordinate vector. -/
def nsq (ξ : Fin d → ℝ) : ℝ := ∑ i, ξ i ^ 2

theorem nsq_nonneg (ξ : Fin d → ℝ) : 0 ≤ nsq ξ := Finset.sum_nonneg fun i _ => sq_nonneg _

theorem sup_sq_le_nsq (ξ : Fin d → ℝ) : ‖ξ‖ ^ 2 ≤ nsq ξ := by
  have h : ‖ξ‖ ≤ Real.sqrt (nsq ξ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun j => ξ j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  calc ‖ξ‖ ^ 2 ≤ Real.sqrt (nsq ξ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = nsq ξ := Real.sq_sqrt (nsq_nonneg ξ)

theorem nsq_le (ξ : Fin d → ℝ) : nsq ξ ≤ d * ‖ξ‖ ^ 2 := by
  calc nsq ξ ≤ ∑ _i : Fin d, ‖ξ‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs (ξ i), ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ξ i) 2
    _ = d * ‖ξ‖ ^ 2 := by simp

theorem contDiff_nsq_grad {v : E d → ℝ} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => nsq (grad v x)) := by
  have : ∀ i, ContDiff ℝ ∞ (pd i v) := fun i => contDiff_pd hv
  simp only [nsq, grad]
  fun_prop

/-- Carleman estimate for a fixed weight with gains, given pointwise lower bounds. -/
theorem carleman_of_pointwise_gain {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i) {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (lam τ κ m1 m0 : ℝ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) {K : Set (E d)} (hK : IsCompact K)
    (hpt : ∀ x ∈ K, ∀ ξ : Fin d → ℝ, m1 * nsq ξ ≤ Mgrad a (fun j z => τ * Xs a ψ lam j z) x ξ +
      2 * κ * (τ * θs ψ lam x) * quad a x ξ)
    (hz : ∀ x ∈ K, m0 ≤ mzero a (fun j z => τ * Xs a ψ lam j z)
        (fun z => τ ^ 2 * (lam ^ 2 * phi ψ lam z ^ 2 * Nf a ψ z)) x -
      κ * Lop a (fun z => τ * θs ψ lam z) x -
      2 * κ * (τ * θs ψ lam x) * (τ ^ 2 * (lam ^ 2 * phi ψ lam x ^ 2 * Nf a ψ x)) -
      κ * (τ * θs ψ lam x) ^ 2)
    {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (hws : tsupport w ⊆ K) :
    m1 * (∫ x, nsq (grad (fun y => Real.exp (τ * phi ψ lam y) * w y) x)) +
      m0 * (∫ x, Real.exp (2 * τ * phi ψ lam x) * w x ^ 2) ≤
      ∫ x, Real.exp (2 * τ * phi ψ lam x) * Lop a w x ^ 2 := by
  have hφ := contDiff_phi hψ lam
  have hΦ : ContDiff ℝ ∞ (fun z => τ * phi ψ lam z) := by fun_prop
  set v : E d → ℝ := fun z => Real.exp (τ * phi ψ lam z) * w z with hv_def
  have hv : ContDiff ℝ ∞ v := by fun_prop
  have hwc : HasCompactSupport w := IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hws
  have hvc : HasCompactSupport v := hwc.mul_left
  have hvK : tsupport v ⊆ K := (tsupport_mul_subset_right).trans hws
  have hwv : w = fun y => Real.exp (-(τ * phi ψ lam y)) * v y := by
    funext y; simp only [hv_def, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul]
  have hconj : ∀ x, Lop a w x = Real.exp (-(τ * phi ψ lam x)) *
      (Sop a (fun z => τ ^ 2 * (lam ^ 2 * phi ψ lam z ^ 2 * Nf a ψ z)) v x +
        Bop (fun j z => τ * Xs a ψ lam j z) v x) := by
    intro x
    rw [hwv, conj_identity ha hsymm hΦ hv x, X_eq ha hψ lam τ, q_eq ha hψ lam τ]
  have hXs : ∀ j, ContDiff ℝ ∞ (fun z => τ * Xs a ψ lam j z) := by
    have := contDiff_bv ha hψ
    intro j; unfold Xs; fun_prop
  have hq : ContDiff ℝ ∞ (fun z => τ ^ 2 * (lam ^ 2 * phi ψ lam z ^ 2 * Nf a ψ z)) := by
    have := contDiff_Nf ha hψ
    fun_prop
  have hθ : ContDiff ℝ ∞ (fun z => τ * θs ψ lam z) := by unfold θs; fun_prop
  obtain ⟨hQi, hQle⟩ := integral_Qfun_le ha hXs hq hθ hv hsymm hvc hκ0 hκ1
  have hvvi : Integrable (fun x => v x * v x) :=
    integrable_of_contDiff_hasCompactSupport (hv.mul hv) (hvc.mul_left)
  have hnsqi : Integrable (fun x => nsq (grad v x)) := by
    refine integrable_of_vanish (v := v) (contDiff_nsq_grad hv).continuous hvc ?_
    intro x hx
    obtain ⟨-, h1, -⟩ := vanish_outside hx
    have hg : grad v x = 0 := funext h1
    simp [hg, nsq]
  have hww : (∫ x, Real.exp (2 * τ * phi ψ lam x) * w x ^ 2) = ∫ x, v x * v x := by
    congr 1; funext x
    simp only [hv_def]
    rw [show 2 * τ * phi ψ lam x = τ * phi ψ lam x + τ * phi ψ lam x by ring, Real.exp_add]
    ring
  calc m1 * (∫ x, nsq (grad v x)) + m0 * (∫ x, Real.exp (2 * τ * phi ψ lam x) * w x ^ 2)
      = ∫ x, (m1 * nsq (grad v x) + m0 * (v x * v x)) := by
        rw [hww, integral_add (hnsqi.const_mul _) (hvvi.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ ∫ x, Qfun a (fun j z => τ * Xs a ψ lam j z)
          (fun z => τ ^ 2 * (lam ^ 2 * phi ψ lam z ^ 2 * Nf a ψ z))
          (fun z => τ * θs ψ lam z) κ v x := by
        apply integral_mono ((hnsqi.const_mul _).add (hvvi.const_mul _)) hQi
        intro x
        by_cases hx : x ∈ K
        · have h1 := hpt x hx (grad v x)
          have h2 := mul_le_mul_of_nonneg_right (hz x hx) (mul_self_nonneg (v x))
          simp only [Qfun, Pi.add_apply]
          linarith
        · obtain ⟨h0, h1, -⟩ := vanish_outside (fun h => hx (hvK h))
          have hg : grad v x = 0 := funext h1
          simp [Qfun, Pi.add_apply, hg, h0, Mgrad, quad, nsq]
    _ ≤ _ := hQle
    _ = ∫ x, Real.exp (2 * τ * phi ψ lam x) * Lop a w x ^ 2 := by
        congr 1; funext x
        rw [hconj x, mul_pow, ← mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add,
          show 2 * τ * phi ψ lam x + (-(τ * phi ψ lam x) + -(τ * phi ψ lam x)) = 0 by ring,
          Real.exp_zero, one_mul]

theorem grad_part_ge {τ lam φ φ₀ bξ E Qd α C₁ κ n : ℝ} (hτ : 0 ≤ τ) (hlam : 1 ≤ lam)
    (hφ0 : φ₀ ≤ φ) (hφ₀ : 0 < φ₀) (hE : |E| ≤ C₁ * n) (hQ : α * n ≤ Qd) (hκ : 0 ≤ κ)
    (hlarge : C₁ + 1 ≤ 2 * κ * lam * α) (hn : 0 ≤ n) :
    τ * lam * φ₀ * n ≤ τ * lam * φ * (4 * lam * bξ ^ 2 + E + 2 * κ * lam * Qd) := by
  have h1 : 0 ≤ 4 * lam * bξ ^ 2 := by positivity
  have h2 : -(C₁ * n) ≤ E := (abs_le.1 hE).1
  have h3 : 2 * κ * lam * (α * n) ≤ 2 * κ * lam * Qd :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have h4 : (C₁ + 1) * n ≤ 2 * κ * lam * α * n := mul_le_mul_of_nonneg_right hlarge hn
  have h5 : n ≤ 4 * lam * bξ ^ 2 + E + 2 * κ * lam * Qd := by nlinarith
  have hφ : 0 ≤ φ := hφ₀.le.trans hφ0
  have h6 : τ * lam * φ₀ ≤ τ * lam * φ := by
    have : 0 ≤ τ * lam := by positivity
    exact mul_le_mul_of_nonneg_left hφ0 this
  calc τ * lam * φ₀ * n ≤ τ * lam * φ * n :=
        mul_le_mul_of_nonneg_right h6 hn
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

theorem zero_part_ge {τ lam φ φ₀ φ₁ B n₀ κ R D : ℝ} (hn₀ : 0 < n₀) (hB : 2 * n₀ ^ 2 ≤ B)
    (hlam : 1 ≤ lam) (hφ₀ : 0 < φ₀) (hφ0 : φ₀ ≤ φ) (hφ1 : φ ≤ φ₁) (hκ : 0 ≤ κ) (hR : R ≤ D)
    (hD : 0 ≤ D) (hτ : 1 ≤ τ)
    (hτ' : κ * lam ^ 4 * φ₁ ^ 2 + D ≤ τ * (n₀ ^ 2 * lam ^ 3 * φ₀ ^ 3)) :
    τ ^ 3 * (n₀ ^ 2 * lam ^ 3 * φ₀ ^ 3) ≤
      τ ^ 3 * (lam ^ 3 * φ ^ 3 * B) - τ ^ 2 * (κ * lam ^ 4 * φ ^ 2) - τ * R := by
  have hφ : 0 < φ := lt_of_lt_of_le hφ₀ hφ0
  have e1 : φ₀ ^ 3 ≤ φ ^ 3 := pow_le_pow_left₀ hφ₀.le hφ0 3
  have e2 : φ ^ 2 ≤ φ₁ ^ 2 := pow_le_pow_left₀ hφ.le hφ1 2
  have e3 : 2 * n₀ ^ 2 * lam ^ 3 * φ₀ ^ 3 ≤ lam ^ 3 * φ ^ 3 * B := by
    have : 2 * n₀ ^ 2 * lam ^ 3 * φ₀ ^ 3 = lam ^ 3 * φ₀ ^ 3 * (2 * n₀ ^ 2) := by ring
    rw [this]
    exact mul_le_mul (mul_le_mul_of_nonneg_left e1 (by positivity)) hB (by positivity)
      (by positivity)
  have e4 : κ * lam ^ 4 * φ ^ 2 ≤ κ * lam ^ 4 * φ₁ ^ 2 :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  have hτ0 : 0 ≤ τ := by linarith
  have hτ2 : τ ≤ τ ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left e3 (pow_nonneg hτ0 3)
  have h4 := mul_le_mul_of_nonneg_left e4 (pow_nonneg hτ0 2)
  have h5 : τ * R ≤ τ * D := mul_le_mul_of_nonneg_left hR hτ0
  have h6 := mul_le_mul_of_nonneg_left hτ' (pow_nonneg hτ0 2)
  have h7 : τ * D ≤ τ ^ 2 * D := mul_le_mul_of_nonneg_right hτ2 hD
  have h9 : τ ^ 2 * (τ * (n₀ ^ 2 * lam ^ 3 * φ₀ ^ 3)) =
      τ ^ 3 * (n₀ ^ 2 * lam ^ 3 * φ₀ ^ 3) := by ring
  nlinarith


/-- Passing from the conjugated function `v = e^{τφ} w` to `w`. -/
theorem nsq_exp_mul_grad_le {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {w : E d → ℝ} (hw : ContDiff ℝ ∞ w) (lam τ : ℝ) (x : E d) :
    Real.exp (2 * τ * phi ψ lam x) * nsq (grad w x) ≤
      2 * nsq (grad (fun y => Real.exp (τ * phi ψ lam y) * w y) x) +
        2 * τ ^ 2 * nsq (grad (phi ψ lam) x) * (Real.exp (2 * τ * phi ψ lam x) * w x ^ 2) := by
  have hφ := contDiff_phi hψ lam
  have hD : ∀ i, pd i (fun y => Real.exp (τ * phi ψ lam y) * w y) x =
      Real.exp (τ * phi ψ lam x) * (pd i w x + τ * pd i (phi ψ lam) x * w x) := by
    intro i
    have h1 : ContDiff ℝ ∞ (fun y => τ * phi ψ lam y) := by fun_prop
    rw [pd_mul h1.exp hw, pd_exp h1, pd_const_mul τ hφ]
    ring
  set e := Real.exp (τ * phi ψ lam x) with he
  have he2 : Real.exp (2 * τ * phi ψ lam x) = e ^ 2 := by
    rw [he, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  simp only [nsq, grad, hD, he2]
  have : ∀ i, e ^ 2 * pd i w x ^ 2 ≤
      2 * (e * (pd i w x + τ * pd i (phi ψ lam) x * w x)) ^ 2 +
        2 * τ ^ 2 * pd i (phi ψ lam) x ^ 2 * (e ^ 2 * w x ^ 2) := by
    intro i
    nlinarith [sq_nonneg (e * (pd i w x + τ * pd i (phi ψ lam) x * w x) +
      e * τ * pd i (phi ψ lam) x * w x)]
  calc e ^ 2 * ∑ i, pd i w x ^ 2 = ∑ i, e ^ 2 * pd i w x ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (2 * (e * (pd i w x + τ * pd i (phi ψ lam) x * w x)) ^ 2 +
        2 * τ ^ 2 * pd i (phi ψ lam) x ^ 2 * (e ^ 2 * w x ^ 2)) :=
        Finset.sum_le_sum fun i _ => this i
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.mul_sum, ← Finset.sum_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]


/-- **Carleman estimate with gains.** For `w` smooth and supported in `closedBall c r`, where
`∇ψ ≠ 0`, with `φ = e^{λψ}` and `λ` large, for all large `τ`
`τ³ ∫ e^{2τφ} w² + τ ∫ e^{2τφ} |∇w|² ≤ C ∫ e^{2τφ} (div(a∇w))²`. -/
theorem carleman_gain {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i)
    (hquad_pos : ∀ x (ξ : Fin d → ℝ), ξ ≠ 0 → 0 < quad a x ξ)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : E d) {r : ℝ}
    (hr : 0 < r) (hgrad : ∀ x ∈ closedBall c r, fderiv ℝ ψ x ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ τ₀ C : ℝ, 0 < C ∧ ∀ τ ≥ τ₀, ∀ w : E d → ℝ, ContDiff ℝ ∞ w →
      tsupport w ⊆ closedBall c r →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * phi ψ lam x) * w x ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * phi ψ lam x) * nsq (grad w x)) ≤
      C * ∫ x, Real.exp (2 * τ * phi ψ lam x) * Lop a w x ^ 2 := by
  classical
  set K := closedBall c r with hK_def
  have hK : IsCompact K := isCompact_closedBall c r
  have hac : ∀ i k, Continuous (a i k) := fun i k => (ha i k).continuous
  have hquad_hom : ∀ x (t : ℝ) (ξ : Fin d → ℝ), quad a x (t • ξ) = t ^ 2 * quad a x ξ := by
    intro x t ξ
    simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨α₀, hα₀, hαK₀⟩ := quad_lower hK (quad a) (by simp only [quad]; fun_prop) hquad_hom
    (fun x _ ξ hξ => hquad_pos x ξ hξ)
  set α := α₀ / (d + 1) with hαdef
  have hα : 0 < α := by positivity
  have hαK : ∀ x ∈ K, ∀ ξ, α * nsq ξ ≤ quad a x ξ := by
    intro x hx ξ
    have h1 := hαK₀ x hx ξ
    have h2 := nsq_le ξ
    have h3 : (d : ℝ) ≤ d + 1 := by linarith
    have h4 : nsq ξ ≤ (d + 1) * ‖ξ‖ ^ 2 :=
      h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
    calc α * nsq ξ ≤ α * ((d + 1) * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h4 hα.le
      _ = α₀ * ‖ξ‖ ^ 2 := by rw [hαdef]; field_simp
      _ ≤ _ := h1
  have hbc : ∀ j, ContDiff ℝ ∞ (bv a ψ j) := contDiff_bv ha hψ
  have hE1c : Continuous (fun p : E d × (Fin d → ℝ) => E1 a ψ p.1 p.2) := by
    have : ∀ i j, Continuous (pd i (bv a ψ j)) := fun i j => (contDiff_pd (hbc j)).continuous
    have : ∀ i j k, Continuous (pd j (a i k)) := fun i j k => (contDiff_pd (ha i k)).continuous
    have : ∀ j, Continuous (bv a ψ j) := fun j => (hbc j).continuous
    simp only [E1]; fun_prop
  obtain ⟨C₁₀, hC₁₀⟩ := quad_upper hK (E1 a ψ) hE1c (by
    intro x t ξ
    have h₁ : (∑ i, ∑ j, ∑ k, a i k x * (t * ξ k) * pd i (bv a ψ j) x * (t * ξ j)) =
        t ^ 2 * ∑ i, ∑ j, ∑ k, a i k x * ξ k * pd i (bv a ψ j) x * ξ j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have h₂ : (∑ j, bv a ψ j x * ∑ i, ∑ k, pd j (a i k) x * (t * ξ i) * (t * ξ k)) =
        t ^ 2 * ∑ j, bv a ψ j x * ∑ i, ∑ k, pd j (a i k) x * ξ i * ξ k := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun k _ => by ring
    simp only [E1, Pi.smul_apply, smul_eq_mul, h₁, h₂]
    ring)
  set C₁ := max C₁₀ 0 with hC₁def
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hC₁ : ∀ x ∈ K, ∀ ξ, |E1 a ψ x ξ| ≤ C₁ * nsq ξ := by
    intro x hx ξ
    calc |E1 a ψ x ξ| ≤ C₁₀ * ‖ξ‖ ^ 2 := hC₁₀ x hx ξ
      _ ≤ C₁ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C₁ * nsq ξ := mul_le_mul_of_nonneg_left (sup_sq_le_nsq ξ) hC₁0
  have hNc : ContDiff ℝ ∞ (Nf a ψ) := contDiff_Nf ha hψ
  have hNpos : ∀ x ∈ K, 0 < Nf a ψ x := by
    intro x hx
    have hne : grad ψ x ≠ 0 := by
      intro h
      apply hgrad x hx
      apply ContinuousLinearMap.coe_injective
      apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
      intro i
      have := congrFun h i
      simpa [grad, pd] using this
    have := hquad_pos x _ hne
    convert this using 1
    rw [quad_eq_flux]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨n₀, hn₀, hn₀K⟩ := exists_pos_lower_of_compact hK hNc.continuous.continuousOn hNpos
  obtain ⟨N₁, hN₁⟩ := exists_upper_of_compact hK hNc.continuous.continuousOn
  have hPc : Continuous (Pf a ψ) := by
    have : ∀ j, Continuous (bv a ψ j) := fun j => (hbc j).continuous
    have : ∀ j, Continuous (pd j (Nf a ψ)) := fun j => (contDiff_pd hNc).continuous
    unfold Pf; fun_prop
  obtain ⟨C₂, hC₂⟩ := exists_upper_of_compact hK hPc.continuousOn
  set M := max N₁ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  set κ := min 1 (n₀ ^ 2 / M) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκN : ∀ x ∈ K, κ * Nf a ψ x ≤ n₀ ^ 2 := by
    intro x hx
    have hN : Nf a ψ x ≤ M := (le_abs_self _).trans ((hN₁ x hx).trans (le_max_left _ _))
    have h1 : κ * Nf a ψ x ≤ n₀ ^ 2 / M * M :=
      mul_le_mul (min_le_right _ _) hN (hNpos x hx).le (by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  set lam := max 1 (max ((C₁ + 1) / (2 * κ * α)) ((C₂ + n₀ ^ 2) / n₀ ^ 2)) with hlam
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlamC₁ : C₁ + 1 ≤ 2 * κ * lam * α := by
    have h : (C₁ + 1) / (2 * κ * α) ≤ lam := (le_max_left _ _).trans (le_max_right _ _)
    have := (div_le_iff₀ (by positivity)).1 h
    linarith
  have hlamC₂ : (C₂ + n₀ ^ 2) / n₀ ^ 2 ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
  have hφc := contDiff_phi hψ lam
  obtain ⟨φ₀, hφ₀, hφ₀K⟩ := exists_pos_lower_of_compact hK hφc.continuous.continuousOn
    (fun x _ => Real.exp_pos _)
  obtain ⟨φ₁, hφ₁⟩ := exists_upper_of_compact hK hφc.continuous.continuousOn
  have hRc : Continuous (Rf a ψ lam κ) := by
    have hXs : ∀ j, ContDiff ℝ ∞ (Xs a ψ lam j) := by
      intro j; unfold Xs; fun_prop
    have h1 := contDiff_Lop ha (contDiff_divV hXs)
    have hθs : ContDiff ℝ ∞ (θs ψ lam) := by unfold θs; fun_prop
    have h2 := contDiff_Lop ha hθs
    unfold Rf; exact (h1.add (contDiff_const.mul h2)).continuous
  obtain ⟨D, hD⟩ := exists_upper_of_compact hK hRc.continuousOn
  have hgφc : Continuous (fun x => nsq (grad (phi ψ lam) x)) := (contDiff_nsq_grad hφc).continuous
  obtain ⟨G, hG⟩ := exists_upper_of_compact hK hgφc.continuousOn
  set μ₁ := lam * φ₀ with hμ₁
  set μ₀ := n₀ ^ 2 * lam ^ 3 * φ₀ ^ 3 with hμ₀
  have hμ₁p : 0 < μ₁ := by positivity
  have hμ₀p : 0 < μ₀ := by positivity
  refine ⟨lam, by linarith, max 1 ((κ * lam ^ 4 * φ₁ ^ 2 + |D|) / μ₀),
    max (2 / μ₁) ((1 + 2 * |G|) / μ₀), lt_max_of_lt_left (by positivity), ?_⟩
  intro τ hτ w hw hws
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτ
  have hτ0 : 0 ≤ τ := by linarith
  have hτ' : κ * lam ^ 4 * φ₁ ^ 2 + |D| ≤ τ * μ₀ := by
    have h := (le_max_right _ _).trans hτ
    have := (div_le_iff₀ hμ₀p).1 h
    linarith
  have key := carleman_of_pointwise_gain ha hsymm hψ lam τ κ (τ * μ₁) (τ ^ 3 * μ₀) hκ0.le hκ1 hK
    (fun x hx ξ => by
      rw [grad_coeff ha hsymm hψ lam τ κ x ξ]
      have := grad_part_ge (τ := τ) (lam := lam) (φ := phi ψ lam x) (φ₀ := φ₀)
        (bξ := ∑ j, bv a ψ j x * ξ j) (E := E1 a ψ x ξ) (Qd := quad a x ξ) (α := α) (C₁ := C₁)
        (κ := κ) (n := nsq ξ) hτ0 hlam1 (hφ₀K x hx) hφ₀ (hC₁ x hx ξ) (hαK x hx ξ) hκ0.le hlamC₁
        (nsq_nonneg ξ)
      calc τ * μ₁ * nsq ξ = τ * lam * φ₀ * nsq ξ := by rw [hμ₁]; ring
        _ ≤ _ := this)
    (fun x hx => by
      rw [zero_coeff ha hψ lam τ κ x]
      exact zero_part_ge hn₀
        (B_ge hn₀ (hn₀K x hx) (hκN x hx) (hC₂ x hx) hlamC₂ (by linarith))
        hlam1 hφ₀ (hφ₀K x hx) ((le_abs_self _).trans (hφ₁ x hx)) hκ0.le
        ((le_abs_self _).trans ((hD x hx).trans (le_abs_self _))) (abs_nonneg _) hτ1 hτ')
    hw hws
  -- Integrability and nonnegativity.
  have hwc : HasCompactSupport w := IsCompact.of_isClosed_subset hK (isClosed_tsupport _) hws
  have hwK : ∀ x ∉ K, w x = 0 ∧ ∀ i, pd i w x = 0 := fun x hx =>
    ⟨(vanish_outside (fun h => hx (hws h))).1, (vanish_outside (fun h => hx (hws h))).2.1⟩
  set v : E d → ℝ := fun y => Real.exp (τ * phi ψ lam y) * w y with hv_def
  have hv : ContDiff ℝ ∞ v := by
    have : ContDiff ℝ ∞ (fun y => τ * phi ψ lam y) := by fun_prop
    fun_prop
  have hvc : HasCompactSupport v := hwc.mul_left
  have hnsqi : Integrable (fun x => nsq (grad v x)) := by
    refine integrable_of_vanish (v := v) (contDiff_nsq_grad hv).continuous hvc ?_
    intro x hx
    obtain ⟨-, h1, -⟩ := vanish_outside hx
    have hg : grad v x = 0 := funext h1
    simp [hg, nsq]
  have hIg : 0 ≤ ∫ x, nsq (grad v x) := integral_nonneg fun x => nsq_nonneg _
  have hIw : 0 ≤ ∫ x, Real.exp (2 * τ * phi ψ lam x) * w x ^ 2 :=
    integral_nonneg fun x => by positivity
  have hwi : Integrable (fun x => Real.exp (2 * τ * phi ψ lam x) * w x ^ 2) := by
    refine integrable_of_vanish (v := w) ?_ hwc ?_
    · have : ContDiff ℝ ∞ (fun y => τ * phi ψ lam y) := by fun_prop
      fun_prop
    · intro x hx; simp [(vanish_outside hx).1]
  have hgwi : Integrable (fun x => Real.exp (2 * τ * phi ψ lam x) * nsq (grad w x)) := by
    refine integrable_of_vanish (v := w) ?_ hwc ?_
    · have : ContDiff ℝ ∞ (fun y => τ * phi ψ lam y) := by fun_prop
      have h2 := (contDiff_nsq_grad hw).continuous
      have h3 := hφc.continuous
      fun_prop
    · intro x hx
      have hg : grad w x = 0 := funext (vanish_outside hx).2.1
      simp [hg, nsq]
  have hpt : ∀ x, Real.exp (2 * τ * phi ψ lam x) * nsq (grad w x) ≤
      2 * nsq (grad v x) + 2 * τ ^ 2 * |G| * (Real.exp (2 * τ * phi ψ lam x) * w x ^ 2) := by
    intro x
    by_cases hx : x ∈ K
    · refine (nsq_exp_mul_grad_le hψ hw lam τ x).trans ?_
      have h1 : nsq (grad (phi ψ lam) x) ≤ |G| := (le_abs_self _).trans ((hG x hx).trans (le_abs_self _))
      have h2 : 0 ≤ Real.exp (2 * τ * phi ψ lam x) * w x ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity :
        (0:ℝ) ≤ 2 * τ ^ 2)) h2
      simp only [v]
      linarith
    · obtain ⟨hw0, hw1⟩ := hwK x hx
      have hg : grad w x = 0 := funext hw1
      simp [hg, nsq, hw0]
      positivity
  have hint : ∫ x, Real.exp (2 * τ * phi ψ lam x) * nsq (grad w x) ≤
      2 * (∫ x, nsq (grad v x)) + 2 * τ ^ 2 * |G| *
        (∫ x, Real.exp (2 * τ * phi ψ lam x) * w x ^ 2) := by
    calc _ ≤ ∫ x, (2 * nsq (grad v x) + 2 * τ ^ 2 * |G| *
          (Real.exp (2 * τ * phi ψ lam x) * w x ^ 2)) :=
          integral_mono hgwi ((hnsqi.const_mul _).add (hwi.const_mul _)) hpt
      _ = _ := by
          rw [integral_add (hnsqi.const_mul _) (hwi.const_mul _), integral_const_mul,
            integral_const_mul]
  -- Assemble.
  set Ig := ∫ x, nsq (grad v x)
  set Iw := ∫ x, Real.exp (2 * τ * phi ψ lam x) * w x ^ 2
  set Igw := ∫ x, Real.exp (2 * τ * phi ψ lam x) * nsq (grad w x)
  set R := ∫ x, Real.exp (2 * τ * phi ψ lam x) * Lop a w x ^ 2
  have hC1 : 2 / μ₁ ≤ max (2 / μ₁) ((1 + 2 * |G|) / μ₀) := le_max_left _ _
  have hC2 : (1 + 2 * |G|) / μ₀ ≤ max (2 / μ₁) ((1 + 2 * |G|) / μ₀) := le_max_right _ _
  set C := max (2 / μ₁) ((1 + 2 * |G|) / μ₀)
  have hC1' : 2 * τ ≤ C * (τ * μ₁) := by
    have := (div_le_iff₀ hμ₁p).1 hC1
    nlinarith
  have hC2' : (1 + 2 * |G|) * τ ^ 3 ≤ C * (τ ^ 3 * μ₀) := by
    have := (div_le_iff₀ hμ₀p).1 hC2
    have h3 : 0 ≤ τ ^ 3 := by positivity
    nlinarith
  have hτ2 : (0:ℝ) ≤ τ ^ 3 := by positivity
  have hG0 : 0 ≤ |G| := abs_nonneg _
  calc τ ^ 3 * Iw + τ * Igw ≤ τ ^ 3 * Iw + τ * (2 * Ig + 2 * τ ^ 2 * |G| * Iw) :=
        by gcongr
    _ = 2 * τ * Ig + (1 + 2 * |G|) * τ ^ 3 * Iw := by ring
    _ ≤ C * (τ * μ₁) * Ig + C * (τ ^ 3 * μ₀) * Iw := by
        gcongr
    _ = C * ((τ * μ₁) * Ig + (τ ^ 3 * μ₀) * Iw) := by ring
    _ ≤ C * R := mul_le_mul_of_nonneg_left key (le_trans (by positivity) hC1)

end LocalCalderon.Carleman
