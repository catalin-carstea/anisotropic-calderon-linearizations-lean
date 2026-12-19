module

public import Proof.LocalCalderon.CollarD4IdxCalc
import Mathlib

/-! # D4 index bound: algebra of the coordinate Riemann tensor and of `gIn` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
variable {n : ℕ}

theorem riem_swap (G : MetricField n) (x X Y Z : E n) : riem G x Y X Z = -riem G x X Y Z := by
  unfold riem
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← neg_smul]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∑ m, (christoffel G x l j m * christoffel G x m i k -
        christoffel G x l i m * christoffel G x m j k) =
      -∑ m, (christoffel G x l i m * christoffel G x m j k -
        christoffel G x l j m * christoffel G x m i k) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [this]
  ring

theorem riem_add_snd (G : MetricField n) (x X Y Y' Z : E n) :
    riem G x X (Y + Y') Z = riem G x X Y Z + riem G x X Y' Z := by
  unfold riem
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← add_smul]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PiLp.add_apply]
  ring

theorem riem_smul_snd (G : MetricField n) (x X Y Z : E n) (c : ℝ) :
    riem G x X (c • Y) Z = c • riem G x X Y Z := by
  unfold riem
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

theorem riem_self_fst (G : MetricField n) (x X Z : E n) : riem G x X X Z = 0 := by
  have := riem_swap G x X X Z
  have h2 : riem G x X X Z = -riem G x X X Z := this
  have : (2 : ℝ) • riem G x X X Z = 0 := by
    rw [two_smul]; nth_rewrite 1 [h2]; simp
  simpa using this

theorem riem_add_fst (G : MetricField n) (x X X' Y Z : E n) :
    riem G x (X + X') Y Z = riem G x X Y Z + riem G x X' Y Z := by
  rw [← neg_neg (riem G x (X + X') Y Z), ← riem_swap, riem_add_snd, riem_swap, riem_swap G x X' Y Z]
  simp [add_comm]

theorem riem_smul_fst (G : MetricField n) (x X Y Z : E n) (c : ℝ) :
    riem G x (c • X) Y Z = c • riem G x X Y Z := by
  rw [← neg_neg (riem G x (c • X) Y Z), ← riem_swap, riem_smul_snd, riem_swap]
  simp

theorem riem_sub_fst (G : MetricField n) (x X X' Y Z : E n) :
    riem G x (X - X') Y Z = riem G x X Y Z - riem G x X' Y Z := by
  rw [sub_eq_add_neg, riem_add_fst, ← neg_one_smul ℝ X', riem_smul_fst]; simp [sub_eq_add_neg]

theorem riem_sub_snd (G : MetricField n) (x X Y Y' Z : E n) :
    riem G x X (Y - Y') Z = riem G x X Y Z - riem G x X Y' Z := by
  rw [sub_eq_add_neg, riem_add_snd, ← neg_one_smul ℝ Y', riem_smul_snd]; simp [sub_eq_add_neg]


/-- Reduction of the curvature term to the normal component. -/
theorem curv_reduce (G : MetricField n) (x : E n) (hsym : (G x).transpose = G x) (X Y : E n)
    (hL : gIn G x X X ≠ 0) (hM : gIn G x X (riem G x X Y X) = 0) :
    gIn G x (Y - (gIn G x Y X / gIn G x X X) • X) X = 0 ∧
    gIn G x Y (riem G x X Y X) =
      -gIn G x (Y - (gIn G x Y X / gIn G x X X) • X)
        (riem G x (Y - (gIn G x Y X / gIn G x X X) • X) X X) := by
  set a := gIn G x Y X / gIn G x X X with ha
  set Yp := Y - a • X with hYp
  have hY : Y = Yp + a • X := by rw [hYp]; abel
  have h1 : gIn G x Yp X = 0 := by
    rw [hYp, cc_gIn_sub_left, cc_gIn_smul_left, ha]
    field_simp
    ring
  refine ⟨h1, ?_⟩
  have h2 : riem G x X Y X = -riem G x Yp X X := by
    conv_lhs => rw [hY]
    rw [riem_add_snd, riem_smul_snd, riem_self_fst, smul_zero, add_zero, riem_swap]
  have h3 : gIn G x X (riem G x Yp X X) = 0 := by
    have : riem G x Yp X X = -riem G x X Y X := by rw [h2]; simp
    rw [this, cc_gIn_neg_right, hM, neg_zero]
  have h4 : gIn G x Y (riem G x X Y X) = -gIn G x Y (riem G x Yp X X) := by
    rw [h2, cc_gIn_neg_right]
  rw [h4]
  congr 1
  conv_lhs => rw [hY]
  rw [cc_gIn_add_left, cc_gIn_smul_left, h3]
  ring

end LocalCalderon.Thm21.Geom.Idx
