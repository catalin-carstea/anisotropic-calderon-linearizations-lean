module

public import Proof.LocalCalderon.CollarBGUSpray
public import Proof.LocalCalderon.CollarBGUCoeffLip
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21
variable {n : ℕ}

/-- A coefficient difference bound controls the change of the spray with its base point. -/
theorem chr_position_difference (k : MetricField n) (x y u v : E n) (D : ℝ)
    (hD : ∀ i j l, |christoffel k y i j l - christoffel k x i j l| ≤ D * ‖y - x‖) :
    ‖chr k y u v - chr k x u v‖ ≤
      (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((D * ‖y - x‖) * ‖u‖ * ‖v‖))) := by
  have hcoord (l : Fin n) :
      |∑ i, ∑ j, (christoffel k y l i j - christoffel k x l i j) * u i * v j| ≤
        (n : ℝ) * ((n : ℝ) * ((D * ‖y - x‖) * ‖u‖ * ‖v‖)) := by
    apply D1.cc_abs_sum_le
    intro i
    apply D1.cc_abs_sum_le
    intro j
    exact D1.cc_abs_mul_le (D1.cc_abs_mul_le (hD l i j) (D1.cc_abs_apply_le u i))
      (D1.cc_abs_apply_le v j)
  have he : chr k y u v - chr k x u v =
      ∑ l, (∑ i, ∑ j, (christoffel k y l i j - christoffel k x l i j) * u i * v j) • axis l := by
    unfold chr
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← sub_smul, ← Finset.sum_sub_distrib]
    apply congrArg (fun z : ℝ => z • (axis l : E n))
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  calc
    ‖∑ l, (∑ i, ∑ j, (christoffel k y l i j - christoffel k x l i j) * u i * v j) • axis l‖
        ≤ ∑ l, ‖(∑ i, ∑ j, (christoffel k y l i j - christoffel k x l i j) * u i * v j) • (axis l : E n)‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, (n : ℝ) * ((n : ℝ) * ((D * ‖y - x‖) * ‖u‖ * ‖v‖)) := by
      apply Finset.sum_le_sum
      intro l hl
      simpa [norm_smul, Real.norm_eq_abs, axis] using hcoord l
    _ = _ := by simp

end LocalCalderon.Thm21.Geom.BG
