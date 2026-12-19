module

public import Proof.LocalCalderon.ENodeE7Calc
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # E7: third- and second-order symbols of `ℰ` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- `x_c`. -/
def p1 (c : Fin n) : E n → ℂ := fun z => coordC c z
/-- `x_a x_b`. -/
def p2 (a b : Fin n) : E n → ℂ := fun z => coordC a z * coordC b z
/-- `x_c³`. -/
def p3 (c : Fin n) : E n → ℂ := fun z => coordC c z * coordC c z * coordC c z

theorem contDiff_p1 (c : Fin n) : ContDiff ℝ ∞ (p1 c) := (coordC c).contDiff
theorem contDiff_p2 (a b : Fin n) : ContDiff ℝ ∞ (p2 a b) :=
  (coordC a).contDiff.mul (coordC b).contDiff
theorem contDiff_p3 (c : Fin n) : ContDiff ℝ ∞ (p3 c) :=
  ((coordC c).contDiff.mul (coordC c).contDiff).mul (coordC c).contDiff

variable {F : CaseI n}

theorem H3_eq {x : E n} (hx : x ∈ F.S.C.Ω) (c : Fin n) :
    gE F (p3 c) x - 3 * coordC c x * gE F (p2 c c) x + 3 * coordC c x ^ 2 * gE F (p1 c) x =
      6 * (-(F.D 0 x c c * F.X c x) + F.D 1 x c c * F.Yv c x) := by
  rw [gE_expand (contDiff_p3 c).contDiffOn hx, gE_expand (contDiff_p2 c c).contDiffOn hx,
    gE_expand (contDiff_p1 c).contDiffOn hx, Φ_comb]
  have e1 : (fun k => d1 (p3 c) k x - 3 * coordC c x * d1 (p2 c c) k x +
      3 * coordC c x ^ 2 * d1 (p1 c) k x) = fun _ => 0 := by
    funext k
    unfold p1 p2 p3
    simp (disch := fun_prop) only [p1, p2, p3, d1_mul_g, d1_coord_g]
    ring
  have e2 : (fun i k => d2 (p3 c) i k x - 3 * coordC c x * d2 (p2 c c) i k x +
      3 * coordC c x ^ 2 * d2 (p1 c) i k x) = fun _ _ => 0 := by
    funext i k
    unfold p1 p2 p3
    simp (disch := fun_prop) only [PU.d2_eq, p1, p2, p3, d1_mul_g, d1_add_g, d1_coord_g,
      d1_const_g]
    ring
  have e3 : (fun a b c' => d3 (p3 c) a b c' x - 3 * coordC c x * d3 (p2 c c) a b c' x +
      3 * coordC c x ^ 2 * d3 (p1 c) a b c' x) = fun a b c' => 6 * dl a c * dl b c * dl c' c := by
    funext a b c'
    unfold p1 p2 p3
    simp (disch := fun_prop) only [d3, p1, p2, p3, d1_mul_g, d1_add_g, d1_coord_g, d1_const_g]
    ring
  rw [e1, e2, e3]
  simp only [Φ, pA, dl, mul_zero, zero_mul, add_zero, zero_add, mul_add, add_mul, mul_ite,
    ite_mul, mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.sum_const_zero, neg_zero, sub_zero, ← Finset.ite_sum_zero, ite_true]
  simp only [mul_neg, mul_ite, mul_zero, Finset.sum_neg_distrib, neg_neg, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.ite_sum_zero, neg_zero]
  ring

/-- The symmetrized second-order symbol. -/
def H2R (F : CaseI n) (x : E n) (a b : Fin n) : ℂ :=
  -(F.D 1 x b a + F.D 1 x a b) + (F.D 0 x b a + F.D 0 x a b) +
    (-((∑ i, F.D 0 x b i * d1 (F.X a) i x) + (∑ i, F.D 0 x a i * d1 (F.X b) i x) +
        (∑ i, F.D 0 x i b * d1 (F.X a) i x) + (∑ i, F.D 0 x i a * d1 (F.X b) i x)) +
      (bt F 0 x b * F.X a x + bt F 0 x a * F.X b x)) -
    (-((∑ l, d1 (F.Yv l) l x) * (F.D 1 x b a + F.D 1 x a b)) -
      (∑ l, F.Yv l x * (d1 (fun z => F.D 1 z b a) l x + d1 (fun z => F.D 1 z a b) l x)) +
      (F.Yv b x * bt F 1 x a + F.Yv a x * bt F 1 x b))

theorem H2_eq {x : E n} (hx : x ∈ F.S.C.Ω) (a b : Fin n) :
    gE F (p2 a b) x - coordC b x * gE F (p1 a) x + (-coordC a x) * gE F (p1 b) x =
      H2R F x a b := by
  rw [gE_expand (contDiff_p2 a b).contDiffOn hx, gE_expand (contDiff_p1 a).contDiffOn hx,
    gE_expand (contDiff_p1 b).contDiffOn hx, Φ_comb]
  have e1 : (fun k => d1 (p2 a b) k x - coordC b x * d1 (p1 a) k x +
      -coordC a x * d1 (p1 b) k x) = fun _ => 0 := by
    funext k
    unfold p1 p2
    simp (disch := fun_prop) only [p1, p2, d1_mul_g, d1_coord_g]
    ring
  have e2 : (fun i k => d2 (p2 a b) i k x - coordC b x * d2 (p1 a) i k x +
      -coordC a x * d2 (p1 b) i k x) = fun i k => dl k a * dl i b + dl i a * dl k b := by
    funext i k
    unfold p1 p2
    simp (disch := fun_prop) only [PU.d2_eq, p1, p2, d1_mul_g, d1_add_g, d1_coord_g, d1_const_g]
    ring
  have e3 : (fun i k l => d3 (p2 a b) i k l x - coordC b x * d3 (p1 a) i k l x +
      -coordC a x * d3 (p1 b) i k l x) = fun _ _ _ => 0 := by
    funext i k l
    unfold p1 p2
    simp (disch := fun_prop) only [d3, p1, p2, d1_mul_g, d1_add_g, d1_coord_g, d1_const_g]
    ring
  rw [e1, e2, e3]
  simp only [Φ, pA, H2R, dl, mul_zero, zero_mul, add_zero, zero_add, mul_add, add_mul, mul_ite,
    ite_mul, mul_one, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, Finset.sum_const_zero, neg_zero, sub_zero, ← Finset.ite_sum_zero, ite_true,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  ring

end LocalCalderon.Thm21.Geom.E7
