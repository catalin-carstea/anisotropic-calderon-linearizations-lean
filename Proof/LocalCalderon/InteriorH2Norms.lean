module

public import Proof.LocalCalderon.InteriorH2Vec
import Mathlib

/-! Norm bounds for jets assembled from coordinates. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 400000

theorem Aco_norm_le (i : Fin n) (z : ℂ) : ‖Aco i z‖ ≤ ‖z‖ := by
  rw [Aco_apply, ContinuousLinearMap.norm_smulRight_apply]
  have : ‖(EuclideanSpace.proj i : E n →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
    simpa using PiLp.norm_apply_le h i
  calc _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = ‖z‖ := one_mul _

theorem norm_DuOf_le (w : Fin n → E n → ℂ) (x : E n) : ‖DuOf w x‖ ≤ ∑ k, ‖w k x‖ :=
  norm_ofCoords_le _

theorem norm_D2Of_le (g : Fin n → Fin n → E n → ℂ) (x : E n) :
    ‖D2Of g x‖ ≤ ∑ i, ∑ a, ‖g i a x‖ := by
  show ‖∑ i, (Aco i).comp (ofCoords fun a => g i a x)‖ ≤ _
  refine (norm_sum_le Finset.univ (fun i => (Aco i).comp (ofCoords fun a => g i a x))).trans
    (Finset.sum_le_sum fun i _ => ?_)
  refine (ContinuousLinearMap.opNorm_comp_le (Aco i) (ofCoords fun a => g i a x)).trans ?_
  have h1 : ‖Aco i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound (Aco i) zero_le_one fun z => by
    simpa using Aco_norm_le i z
  calc _ ≤ 1 * ‖ofCoords fun a => g i a x‖ :=
        mul_le_mul h1 le_rfl (norm_nonneg _) zero_le_one
    _ ≤ _ := by rw [one_mul]; exact norm_ofCoords_le _

theorem sq_DuOf_le (w : Fin n → E n → ℂ) (x : E n) :
    ‖DuOf w x‖ ^ 2 ≤ n * ∑ k, ‖w k x‖ ^ 2 := by
  have h0 : 0 ≤ ‖DuOf w x‖ := norm_nonneg _
  refine (pow_le_pow_left₀ h0 (norm_DuOf_le w x) 2).trans ?_
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun k => ‖w k x‖)
  simpa using this

theorem sq_D2Of_le (g : Fin n → Fin n → E n → ℂ) (x : E n) :
    ‖D2Of g x‖ ^ 2 ≤ n ^ 2 * ∑ i, ∑ a, ‖g i a x‖ ^ 2 := by
  have h0 : 0 ≤ ‖D2Of g x‖ := norm_nonneg (D2Of g x)
  refine (pow_le_pow_left₀ h0 (norm_D2Of_le g x) 2).trans ?_
  have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => ∑ a, ‖g i a x‖)
  have h2 : ∀ i, (∑ a, ‖g i a x‖) ^ 2 ≤ n * ∑ a, ‖g i a x‖ ^ 2 := fun i => by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun a => ‖g i a x‖)
    simpa using this
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have h3 : ∑ i, (∑ a, ‖g i a x‖) ^ 2 ≤ ∑ i, (n * ∑ a, ‖g i a x‖ ^ 2) :=
    Finset.sum_le_sum fun i _ => h2 i
  rw [← Finset.mul_sum] at h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc _ ≤ n * ∑ i, (∑ a, ‖g i a x‖) ^ 2 := h1
    _ ≤ n * (n * ∑ i, ∑ a, ‖g i a x‖ ^ 2) := mul_le_mul_of_nonneg_left h3 hn
    _ = _ := by ring

theorem memLp_DuOf {μ : Measure (E n)} {w : Fin n → E n → ℂ} (hw : ∀ k, MemLp (w k) 2 μ) :
    MemLp (DuOf w) 2 μ := by
  have hm : AEStronglyMeasurable (DuOf w) μ := by
    have : DuOf w = fun x => ∑ i, Aco i (w i x) := funext (DuOf_eq w)
    rw [this]
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (Aco i).continuous.comp_aestronglyMeasurable (hw i).aestronglyMeasurable
  have hb : MemLp (fun x => ∑ k, ‖w k x‖) 2 μ := memLp_finsetSum _ fun k _ => (hw k).norm
  refine hb.of_le hm (Eventually.of_forall fun x => ?_)
  refine (norm_DuOf_le w x).trans ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)]

end LocalCalderon.Thm21.IH
