module

public import Proof.LocalCalderon.CollarF1RadialTest
import Proof.LocalCalderon.CollarF1MetricCompat
import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

/-! The two one-factor multiplier integrals above the inner level. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Filter PG
open scoped ContDiff Topology BigOperators Matrix
variable {n : ℕ}

private theorem contDiff_gradVec {g : MetricField n} {u : E n → ℝ}
    (hInv : ∀ i j, ContDiff ℝ 1 (fun y => (g y)⁻¹ i j)) (hu : ContDiff ℝ 2 u) (i : Fin n) :
    ContDiff ℝ 1 (fun x => gradVec g u x i) := by
  have hdu (j : Fin n) : ContDiff ℝ 1 (d1 u j) :=
    (hu.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  unfold gradVec
  exact ContDiff.sum (fun j _ => (hInv i j).mul (hdu j))

private theorem contDiff_pow_positive {l : E n → ℝ} (hl : ContDiff ℝ 1 l)
    (hlp : ∀ x, 0 < l x) (k : ℝ) : ContDiff ℝ 1 (fun x => l x ^ k) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  exact (Real.contDiffAt_rpow_const_of_ne (hlp x).ne').comp x hl.contDiffAt

theorem integral_radial_current {g : MetricField n} {l u : E n → ℝ} (k : ℝ)
    (hg : ∀ x i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hG : ∀ x, (g x).PosDef) (hsym : ∀ x, (g x).transpose = g x)
    (hJ : ContDiff ℝ 1 (Jg g)) (hInv : ∀ i j, ContDiff ℝ 1 (fun y => (g y)⁻¹ i j))
    (hl : ContDiff ℝ 2 l) (hlp : ∀ x, 0 < l x)
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (heik : ∀ x, 1 < l x → gInner g x (gradVec g l x) (gradVec g l x) = 1) :
    let f := fun y => l y ^ 2 / 2
    (∫ x in {x | 1 < l x}, Jg g x *
      (2 * (l x ^ k - 1) * l x * coordDot (fun i => d1 l i x) (gradVec g u x) * lap g u x +
        radialBulk k (l x ^ k) (gInner g x (gradVec g u x) (gradVec g u x))
          ((coordDot (fun i => d1 l i x) (gradVec g u x)) ^ 2)
          (covHess g f x (gradVec g u x) (gradVec g u x)) (lap g f x))) = 0 := by
  let f := fun y => l y ^ 2 / 2
  let a := fun t : ℝ => t ^ k - 1
  have hf : ContDiff ℝ 2 f := (hl.pow 2).div_const 2
  have hl1 : ContDiff ℝ 1 l := hl.of_le (by norm_num)
  have ha : ContinuousOn a (Ioi 0) := by
    refine continuousOn_of_forall_continuousAt fun t ht => ?_
    exact ((Real.hasDerivAt_rpow_const (p := k) (Or.inl (show 0 < t from ht).ne')).sub_const 1).continuousAt
  have ha1 : DifferentiableAt ℝ a 1 :=
    ((Real.hasDerivAt_rpow_const (p := k) (Or.inl one_ne_zero)).sub_const 1).differentiableAt
  have haL : ContDiff ℝ 1 (a ∘ l) :=
    (contDiff_pow_positive hl1 hlp k).sub contDiff_const
  have h := integral_covRellich_scaled_above_eq_zero hg (fun x => (hG x).det_pos) hsym hJ hInv
    (contDiff_gradVec hInv hf) hu huc hl1 hlp ha ha1 (by simp [a]) haL
  rw [← h]
  apply setIntegral_congr_fun (isOpen_lt continuous_const hl.continuous).measurableSet
  intro x hx
  change 1 < l x at hx
  dsimp only [a, f]
  rw [radial_current_div (k := k) (hg x) (hG x) (Eventually.of_forall hsym)
    hl.contDiffAt (hlp x) hu.contDiffAt (heik x hx)]

theorem integral_hardy_current {g : MetricField n} {l u : E n → ℝ} (k : ℝ)
    (hg : ∀ x i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hG : ∀ x, (g x).PosDef) (hsym : ∀ x, (g x).transpose = g x)
    (hJ : ContDiff ℝ 1 (Jg g)) (hInv : ∀ i j, ContDiff ℝ 1 (fun y => (g y)⁻¹ i j))
    (hl : ContDiff ℝ 2 l) (hlp : ∀ x, 0 < l x)
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (heik : ∀ x, 1 < l x → gInner g x (gradVec g l x) (gradVec g l x) = 1) :
    (∫ x in {x | 1 < l x}, Jg g x *
      (u x ^ 2 * ((k - 1) * (l x ^ k / l x ^ 2) + l x ^ k / l x * lap g l x) +
        2 * u x * l x ^ (k - 1) * coordDot (fun i => d1 u i x) (gradVec g l x))) ≤ 0 := by
  let w := fun x => l x ^ (k - 1)
  let X := fun x i => w x * gradVec g l x i
  let V := fun x i => u x ^ 2 * X x i
  have hl1 : ContDiff ℝ 1 l := hl.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hw := contDiff_pow_positive hl1 hlp (k - 1)
  have hX (i : Fin n) : ContDiff ℝ 1 (fun x => X x i) := hw.mul (contDiff_gradVec hInv hl i)
  have hV (i : Fin n) : ContDiff ℝ 1 (fun x => V x i) := (hu1.pow 2).mul (hX i)
  have hJV (i : Fin n) : ContDiff ℝ 1 (fun x => Jg g x * V x i) := hJ.mul (hV i)
  have hK (i : Fin n) : HasCompactSupport (fun x => Jg g x * V x i) := by
    have hU : HasCompactSupport (fun x => u x ^ 2) := by
      simp_rw [pow_two]
      change HasCompactSupport (u * u)
      exact huc.mul_right
    exact (hU.mul_right (f' := fun x => X x i)).mul_left
  have hflux (x : E n) :
      0 ≤ coordDot (fun i => d1 l i x) (fun i => Jg g x * V x i) := by
    have he :
        coordDot (fun i => d1 l i x) (fun i => Jg g x * V x i) =
          (Jg g x * u x ^ 2 * w x) * coordDot (fun i => d1 l i x) (gradVec g l x) := by
      simp only [V, X, coordDot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he, cotangent_grad_eq_inner (hG x)]
    have hq : 0 ≤ gInner g x (gradVec g l x) (gradVec g l x) := by
      rw [PG.gInner_eq]
      exact (hG x).posSemidef.dotProduct_mulVec_nonneg _
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (Real.rpow_nonneg (hlp x).le _)) hq
  have h := integral_coordDiv_above_le_zero hl1 hJV hK hflux
  refine le_trans (le_of_eq ?_) h
  apply setIntegral_congr_fun (isOpen_lt continuous_const hl.continuous).measurableSet
  intro x hx
  change 1 < l x at hx
  have hdiff : ∀ i, DifferentiableAt ℝ (fun y => V y i) x :=
    fun i => (hV i).differentiable one_ne_zero x
  rw [coordDiv_Jg_mul (hg x) (hG x).det_pos (Eventually.of_forall hsym) hdiff]
  change _ = Jg g x * covDiv g (fun y i => u y ^ 2 * X y i) x
  rw [covDiv_mul ((hu1.pow 2).differentiable one_ne_zero x)
    (fun i => (hX i).differentiable one_ne_zero x)]
  have hdiv : covDiv g X x =
      (k - 1) * (l x ^ k / l x ^ 2) + l x ^ k / l x * lap g l x :=
    hardy_current_div (hg x) (hG x) (Eventually.of_forall hsym) hl.contDiffAt (hlp x) (heik x hx)
  rw [hdiv]
  have hsq (i : Fin n) : d1 (fun y => u y ^ 2) i x = 2 * u x * d1 u i x := by
    simp_rw [pow_two]
    rw [d1_mul_real (hu1.differentiable one_ne_zero x) (hu1.differentiable one_ne_zero x)]
    ring
  have he :
      coordDot (fun i => d1 (fun y => u y ^ 2) i x) (X x) =
        2 * u x * w x * coordDot (fun i => d1 u i x) (gradVec g l x) := by
    simp only [hsq, X, coordDot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  dsimp only [w]
  ring

end LocalCalderon.Thm21.Geom.Energy
