module

public import Proof.LocalCalderon.CollarBGUChristoffel
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21
variable {n : ℕ}

/-- A coordinate bound for Christoffel symbols controls the quadratic geodesic spray. -/
theorem chr_norm_bound (k : MetricField n) (x u v : E n) (A : ℝ)
    (hA : ∀ i j l, |christoffel k x i j l| ≤ A) :
    ‖chr k x u v‖ ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) * (A * ‖u‖ * ‖v‖))) := by
  have hcoord (l : Fin n) :
      |∑ i, ∑ j, christoffel k x l i j * u i * v j| ≤
        (n : ℝ) * ((n : ℝ) * (A * ‖u‖ * ‖v‖)) := by
    apply D1.cc_abs_sum_le
    intro i
    apply D1.cc_abs_sum_le
    intro j
    exact D1.cc_abs_mul_le (D1.cc_abs_mul_le (hA l i j) (D1.cc_abs_apply_le u i))
      (D1.cc_abs_apply_le v j)
  unfold chr
  calc
    ‖∑ l, (∑ i, ∑ j, christoffel k x l i j * u i * v j) • axis l‖
        ≤ ∑ l, ‖(∑ i, ∑ j, christoffel k x l i j * u i * v j) • (axis l : E n)‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin n, (n : ℝ) * ((n : ℝ) * (A * ‖u‖ * ‖v‖)) := by
      apply Finset.sum_le_sum
      intro l hl
      simpa [norm_smul, Real.norm_eq_abs, axis] using hcoord l
    _ = _ := by simp

/-- Quantitative Lipschitz estimate in velocity for the quadratic spray. -/
theorem chr_velocity_difference (k : MetricField n) (x u v : E n) (A : ℝ)
    (hA : ∀ i j l, |christoffel k x i j l| ≤ A) :
    ‖chr k x u u - chr k x v v‖ ≤
      (n : ℝ) * ((n : ℝ) * ((n : ℝ) * (A * ‖u‖ * ‖u - v‖))) +
      (n : ℝ) * ((n : ℝ) * ((n : ℝ) * (A * ‖u - v‖ * ‖v‖))) := by
  have e : chr k x u u - chr k x v v =
      chr k x u (u - v) + chr k x (u - v) v := by
    rw [D1.cc_chr_sub_right]
    have h : chr k x (u - v) v = chr k x u v - chr k x v v := by
      have hh := D1.cc_chr_add_left k x (u - v) v v
      have he : u - v + v = u := sub_add_cancel u v
      rw [he] at hh
      exact eq_sub_of_add_eq (by simpa [add_comm] using hh.symm)
    rw [h]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (chr_norm_bound k x u (u - v) A hA)
    (chr_norm_bound k x (u - v) v A hA))

end LocalCalderon.Thm21.Geom.BG
