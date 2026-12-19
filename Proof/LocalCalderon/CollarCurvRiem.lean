module

public import Proof.LocalCalderon.CollarCurvCalc
import Mathlib

/-! # D4 support: the Riemann tensor contracted with a frozen metric (step (b) of `curvature`)

`gIn G x (riem M x X Y Z) W` written through directional derivatives of the real functions
`z ↦ gIn G x (chr M z Y Z) W` (constant covector), and the derivative of the gradient term. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace D1

theorem cc_differentiableAt_chr_apply (M : MetricField n) (x : E n)
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun z => christoffel M z l j k) x) (Y Z : E n)
    (l : Fin n) : DifferentiableAt ℝ (fun z => chr M z Y Z l) x := by
  simp only [cc_chr_apply]
  exact DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
    ((hΓ l j k).mul_const _).mul_const _

theorem cc_fderiv_chr_apply (M : MetricField n) (x : E n)
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun z => christoffel M z l j k) x) (X Y Z : E n)
    (l : Fin n) : fderiv ℝ (fun z => chr M z Y Z l) x X =
      ∑ i, ∑ j, ∑ k, d1 (fun z => christoffel M z l j k) i x * X i * Y j * Z k := by
  have e : (fun z => chr M z Y Z l) = fun z => ∑ j, ∑ k, christoffel M z l j k * Y j * Z k := by
    funext z; exact cc_chr_apply M z Y Z l
  rw [e, cc_fderiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cc_d1_sum _ fun j _ => DifferentiableAt.fun_sum fun k _ =>
    ((hΓ l j k).mul_const _).mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cc_d1_sum _ fun k _ => ((hΓ l j k).mul_const _).mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cc_d1_mul_const ((hΓ l j k).mul_const _), cc_d1_mul_const (hΓ l j k)]
  ring

/-- Components of the coordinate Riemann tensor. -/
theorem cc_riem_apply (M : MetricField n) (x : E n)
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun z => christoffel M z l j k) x) (X Y Z : E n)
    (l : Fin n) :
    riem M x X Y Z l = fderiv ℝ (fun z => chr M z Y Z l) x X -
      fderiv ℝ (fun z => chr M z X Z l) x Y + chr M x X (chr M x Y Z) l -
      chr M x Y (chr M x X Z) l := by
  unfold riem
  rw [cc_vec_apply, cc_fderiv_chr_apply M x hΓ, cc_fderiv_chr_apply M x hΓ]
  have P2 : ∑ i, ∑ j, ∑ k, d1 (fun z => christoffel M z l j k) i x * Y i * X j * Z k =
      ∑ i, ∑ j, ∑ k, d1 (fun z => christoffel M z l i k) j x * X i * Y j * Z k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have P3 : chr M x X (chr M x Y Z) l = ∑ i, ∑ j, ∑ k,
      (∑ m, christoffel M x l i m * christoffel M x m j k) * X i * Y j * Z k := by
    simp only [cc_chr_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [← cc_sum_comm3]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have P4 : chr M x Y (chr M x X Z) l = ∑ i, ∑ j, ∑ k,
      (∑ m, christoffel M x l j m * christoffel M x m i k) * X i * Y j * Z k := by
    simp only [cc_chr_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← cc_sum_comm3]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [P2, P3, P4]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_sub_distrib, sub_mul, add_mul]
  ring

theorem cc_gIn_eq_left (G : MetricField n) (x V W : E n) :
    gIn G x V W = ∑ l, V l * ∑ m, G x l m * W m := by
  unfold gIn gInner
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => by ring

theorem cc_fderiv_frozen (M G : MetricField n) (x : E n)
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun z => christoffel M z l j k) x) (X Y Z W : E n) :
    fderiv ℝ (fun z => gIn G x (chr M z Y Z) W) x X =
      ∑ l, fderiv ℝ (fun z => chr M z Y Z l) x X * ∑ m, G x l m * W m := by
  have e : (fun z => gIn G x (chr M z Y Z) W) =
      fun z => ∑ l, chr M z Y Z l * ∑ m, G x l m * W m := by
    funext z; exact cc_gIn_eq_left G x _ W
  rw [e, cc_fderiv_sum_apply _ fun l _ =>
    (cc_differentiableAt_chr_apply M x hΓ Y Z l).mul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_mul_const (cc_differentiableAt_chr_apply M x hΓ Y Z l)]
  simp [mul_comm]

theorem cc_differentiableAt_frozen (M G : MetricField n) (x : E n)
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun z => christoffel M z l j k) x) (Y Z W : E n) :
    DifferentiableAt ℝ (fun z => gIn G x (chr M z Y Z) W) x := by
  have e : (fun z => gIn G x (chr M z Y Z) W) =
      fun z => ∑ l, chr M z Y Z l * ∑ m, G x l m * W m := by
    funext z; exact cc_gIn_eq_left G x _ W
  rw [e]
  exact DifferentiableAt.fun_sum fun l _ =>
    (cc_differentiableAt_chr_apply M x hΓ Y Z l).mul_const _

/-- Step (b), frozen form: the Riemann tensor of `M` contracted with the constant metric `G x`. -/
theorem cc_riem_frozen (M G : MetricField n) (x : E n)
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun z => christoffel M z l j k) x) (X Y Z W : E n) :
    gIn G x (riem M x X Y Z) W =
      fderiv ℝ (fun z => gIn G x (chr M z Y Z) W) x X -
        fderiv ℝ (fun z => gIn G x (chr M z X Z) W) x Y +
        gIn G x (chr M x X (chr M x Y Z)) W - gIn G x (chr M x Y (chr M x X Z)) W := by
  rw [cc_fderiv_frozen M G x hΓ, cc_fderiv_frozen M G x hΓ, cc_gIn_eq_left, cc_gIn_eq_left,
    cc_gIn_eq_left]
  simp only [cc_riem_apply M x hΓ, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]

theorem cc_differentiableAt_d1 {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (c : Fin n) :
    DifferentiableAt ℝ (fun z => d1 f c z) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

theorem cc_christoffel_differentiableAt (M : MetricField n) (x : E n)
    (hM : ∀ a b, ContDiffAt ℝ 2 (fun z => M z a b) x) (hdet : (M x).det ≠ 0) (k i j : Fin n) :
    DifferentiableAt ℝ (fun z => christoffel M z k i j) x := by
  unfold christoffel
  have hM1 : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x :=
    fun a b => (hM a b).differentiableAt (by norm_num)
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun l _ => ?_) _
  exact (differentiableAt_inv_entry hM1 hdet k l).mul
    (((cc_differentiableAt_d1 (hM _ _) _).add (cc_differentiableAt_d1 (hM _ _) _)).sub
      (cc_differentiableAt_d1 (hM _ _) _))

/-- Derivative of the gradient term against a frozen covector (uses `d1_inv_entry`). -/
theorem cc_fderiv_frozen_grad (G : MetricField n) (ϱ : E n → ℝ) (x : E n)
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) x) (hdet : (G x).det ≠ 0)
    (hsym : (G x).transpose = G x) (hϱ : ∀ j, DifferentiableAt ℝ (fun z => d1 ϱ j z) x)
    (X W : E n) :
    fderiv ℝ (fun z => gIn G x (ccGrad G ϱ z) W) x X =
      -ccDG G x X W (ccGrad G ϱ x) + fderiv ℝ (fun z => fderiv ℝ ϱ z W) x X := by
  have hs : ∀ a b, G x a b = G x b a := fun a b => by
    have := congrFun (congrFun hsym b) a
    simpa [Matrix.transpose_apply] using this
  set w : Fin n → ℝ := fun l => ∑ m, G x l m * W m with hw_def
  have hw : ∀ p, ∑ l, w l * (G x)⁻¹ l p = W p := by
    intro p
    simp only [hw_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ m, ∑ l, G x l m * W m * (G x)⁻¹ l p = W m * ∑ l, G x m l * (G x)⁻¹ l p := by
      intro m; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [hs l m]; ring
    simp_rw [e, cc_mul_inv_entry G x hdet]
    simp
  have hI := fun l q => differentiableAt_inv_entry hG hdet l q
  have e0 : (fun z => gIn G x (ccGrad G ϱ z) W) =
      fun z => ∑ l, w l * ∑ q, (G z)⁻¹ l q * d1 ϱ q z := by
    funext z
    rw [cc_gIn_eq_left]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cc_grad_apply, mul_comm]
  have e2 : (fun z => fderiv ℝ ϱ z W) = fun z => ∑ j, W j * d1 ϱ j z := by
    funext z; exact cc_fderiv_apply ϱ z W
  rw [e0, e2, cc_fderiv_apply, cc_fderiv_apply]
  unfold ccDG
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hP : ∀ l q, DifferentiableAt ℝ (fun z => (G z)⁻¹ l q * d1 ϱ q z) x :=
    fun l q => (hI l q).mul (hϱ q)
  have hS : ∀ l, DifferentiableAt ℝ (fun z => ∑ q, (G z)⁻¹ l q * d1 ϱ q z) x :=
    fun l => DifferentiableAt.fun_sum fun q _ => hP l q
  have hSw : ∀ l, DifferentiableAt ℝ (fun z => w l * ∑ q, (G z)⁻¹ l q * d1 ϱ q z) x :=
    fun l => (hS l).const_mul _
  have hW : ∀ j, DifferentiableAt ℝ (fun z => W j * d1 ϱ j z) x := fun j => (hϱ j).const_mul _
  rw [cc_d1_sum _ fun l _ => hSw l, cc_d1_sum _ fun j _ => hW j]
  simp only [cc_d1_const_mul (hS _), cc_d1_const_mul (hϱ _), cc_d1_sum _ fun q _ => hP _ q,
    cc_d1_mul (hI _ _) (hϱ _), d1_inv_entry hG hdet]
  simp only [Finset.sum_add_distrib, mul_add]
  -- regroup
  have T2 : ∑ l, w l * ∑ q, (G x)⁻¹ l q * d1 (fun z => d1 ϱ q z) k x =
      ∑ q, W q * d1 (fun z => d1 ϱ q z) k x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← hw q, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  have T1 : ∑ l, w l * ∑ q, (-∑ p, ∑ r, (G x)⁻¹ l p * d1 (fun z => G z p r) k x *
      (G x)⁻¹ r q) * d1 ϱ q x =
      -∑ p, ∑ r, W p * ccGrad G ϱ x r * d1 (fun z => G z p r) k x := by
    simp only [cc_grad_apply]
    have e3 : ∀ l, w l * ∑ q, (-∑ p, ∑ r, (G x)⁻¹ l p * d1 (fun z => G z p r) k x *
        (G x)⁻¹ r q) * d1 ϱ q x =
        -∑ p, ∑ r, w l * (G x)⁻¹ l p * ((∑ q, (G x)⁻¹ r q * d1 ϱ q x) *
          d1 (fun z => G z p r) k x) := by
      intro l
      simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [cc_sum_comm3]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun q _ => by ring
    simp_rw [e3]
    rw [Finset.sum_neg_distrib, cc_sum_comm3]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul, ← hw p]; ring
  rw [T1, T2, mul_neg, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

end D1
end LocalCalderon.Thm21.Geom
