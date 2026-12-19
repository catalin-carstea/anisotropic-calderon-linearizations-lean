module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff

variable {n : ℕ}

theorem vec_eq_sum (v : E n) : v = ∑ i, v i • (axis i : E n) := by
  ext k
  simp [axis, Pi.single_apply]

/-- The norm of a multilinear map on `E n` is at most the sum of its values on the coordinate
directions. -/
theorem norm_multilinear_le_sum {m : ℕ} (f : ContinuousMultilinearMap ℝ (fun _ : Fin m => E n) ℂ) :
    ‖f‖ ≤ ∑ p : Fin m → Fin n, ‖f (fun j => axis (p j))‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have h1 : v = fun j => ∑ i, v j i • (axis i : E n) := funext fun j => vec_eq_sum (v j)
  have h2 : f v = ∑ p : Fin m → Fin n, f (fun j => v j (p j) • (axis (p j) : E n)) := by
    conv_lhs => rw [h1]
    exact f.toMultilinearMap.map_sum (fun j i => v j i • (axis i : E n))
  rw [h2]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [f.map_smul_univ, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp only [norm_prod, Real.norm_eq_abs]
  refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg (v j (p j))) (fun j _ => ?_)
  simpa using PiLp.norm_apply_le (v j) (p j)

end LocalCalderon.Thm21.GB.SM
