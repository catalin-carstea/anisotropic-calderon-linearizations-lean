module

public import Proof.LocalCalderon.Geometry
import Proof.LocalCalderon.GlobalT1FormB4
import Mathlib

/-! # T12: the Euclidean Korn identity for compactly supported smooth components -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12
open Set MeasureTheory Filter Finset
open scoped ContDiff

variable {n : ℕ}

private theorem contDiff_partialD {u : E n → ℝ} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (partialD i u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem hasCompactSupport_partialD {u : E n → ℝ} (hu : HasCompactSupport u) (i : Fin n) :
    HasCompactSupport (partialD i u) := hu.fderiv_apply (𝕜 := ℝ) (axis i)

private theorem ibp_real {u v : E n → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) (i : Fin n) :
    (∫ x, u x * partialD i v x) = -(∫ x, partialD i u x * v x) := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => (hu.differentiable (by simp)) x) (fun x _ => (hv.differentiable (by simp)) x)
  · exact ((contDiff_partialD hu i).continuous.mul hv.continuous).integrable_of_hasCompactSupport
      hvc.mul_left
  · exact (hu.continuous.mul (contDiff_partialD hv i).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_partialD hvc i).mul_left
  · exact (hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left

private theorem integral_cross (u : Fin n → E n → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i)) (i j : Fin n) :
    (∫ x, partialD i (u j) x * partialD j (u i) x) =
      ∫ x, partialD i (u i) x * partialD j (u j) x := by
  have hi := ibp_real (contDiff_partialD (hu j) i) (hu i) (hc i) j
  have hj := ibp_real (contDiff_partialD (hu j) j) (hu i) (hc i) i
  have he (x : E n) := T1Form.partialD_partialD_symm ((hu j).contDiffAt (x := x)) j i
  rw [show (fun x => partialD j (partialD i (u j)) x * u i x) =
      (fun x => partialD i (partialD j (u j)) x * u i x) from funext fun x =>
        congrArg (· * u i x) (he x)] at hi
  exact (hi.trans hj.symm).trans (integral_congr_ae (.of_forall fun x => mul_comm _ _))

/-- The sum of the squared symmetric derivatives equals twice the squared full derivatives
plus twice the squared coordinate divergence in the selected directions. -/
theorem smooth_korn_identity (s : Finset (Fin n)) (u : Fin n → E n → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hc : ∀ i, HasCompactSupport (u i)) :
    (∑ i ∈ s, ∑ j ∈ s, ∫ x, (partialD i (u j) x + partialD j (u i) x)^2) =
      2 * (∑ i ∈ s, ∑ j ∈ s, ∫ x, (partialD i (u j) x)^2) +
        2 * ∫ x, (∑ i ∈ s, partialD i (u i) x)^2 := by
  let d (i j : Fin n) := partialD i (u j)
  have hcd (i j : Fin n) := contDiff_partialD (hu j) i
  have hdd (i j : Fin n) := hasCompactSupport_partialD (hc j) i
  have hmul (i j k l : Fin n) : Integrable (fun x => d i j x * d k l x) :=
    ((hcd i j).continuous.mul (hcd k l).continuous).integrable_of_hasCompactSupport
      (hdd k l).mul_left
  have hsq (i j : Fin n) : Integrable (fun x => d i j x ^ 2) := by
    simpa only [pow_two] using hmul i j i j
  have hS (i j : Fin n) :
      (∫ x, (d i j x + d j i x)^2) =
        (∫ x, (d i j x)^2) + (∫ x, (d j i x)^2) + 2 * (∫ x, d i i x * d j j x) := by
    have h1 : Integrable (fun x => d i j x ^ 2 + d j i x ^ 2) := (hsq i j).add (hsq j i)
    have h2 : Integrable (fun x => 2 * (d i j x * d j i x)) := (hmul i j j i).const_mul 2
    rw [show (fun x => (d i j x + d j i x)^2) =
        (fun x => d i j x ^ 2 + d j i x ^ 2 + 2 * (d i j x * d j i x)) from funext fun _ => by ring,
      integral_add h1 h2, integral_add (hsq i j) (hsq j i), integral_const_mul,
      integral_cross u hu hc i j]
  have hDiv :
      (∫ x, (∑ i ∈ s, d i i x)^2) = ∑ i ∈ s, ∑ j ∈ s, ∫ x, d i i x * d j j x := by
    simp_rw [pow_two, sum_mul]
    simp_rw [mul_sum]
    rw [integral_finsetSum s (fun i _ => integrable_finsetSum _ fun j _ => hmul i i j j)]
    exact sum_congr rfl fun i _ => integral_finsetSum s (fun j _ => hmul i i j j)
  simp only [d] at hS hDiv
  simp only [hS, sum_add_distrib, ← mul_sum, hDiv]
  rw [sum_comm (f := fun i j => ∫ x, (partialD j (u i) x)^2)]
  ring

end LocalCalderon.Global.T12
