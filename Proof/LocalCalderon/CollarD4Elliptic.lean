module

public import Proof.LocalCalderon.CollarD4Metric
import Proof.LocalCalderon.CollarD1Elem
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4Local
open LocalCalderon.Thm21 Set
open scoped ContDiff

variable {n : ℕ}

/-- Uniform bounds for the convexified metric on the full chart. -/
theorem collar_metric_elliptic (K : ℕ → ℝ) (hK : 0 < K 0)
    (C : Collar n) (hC : C.Bounded K) {x : E n} (hx : x ∈ C.Ω) (v : E n) :
    ((K 0)⁻¹ * Real.exp (-2 * K 0 ^ 2)) * ‖v‖ ^ 2 ≤ gIn C.g x v v ∧
    gIn C.g x v v ≤ ((n : ℝ) ^ 2 * K 0 * Real.exp (2 * K 0 ^ 2)) * ‖v‖ ^ 2 := by
  have hε := hC.2.2.2.2.2.2.1
  have hxv := Construct.abs_apply_le_of_mem_ball (hC.2.2.2.2.2.1 hx) C.vert
  have hprod : |C.ε * x C.vert| ≤ K 0 ^ 2 := by
    rw [abs_mul, abs_of_pos C.ε_pos, pow_two]
    exact mul_le_mul hε hxv (abs_nonneg _) hK.le
  have hlow : Real.exp (-2 * K 0 ^ 2) ≤ Real.exp (-2 * (C.ε * x C.vert)) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hprod).2])
  have hupp : Real.exp (-2 * (C.ε * x C.vert)) ≤ Real.exp (2 * K 0 ^ 2) :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp hprod).1])
  have hbase := hC.2.1 0 x hx v
  have hupper : gIn (C.gm 0) x v v ≤ ((n : ℝ) ^ 2 * K 0) * ‖v‖ ^ 2 := by
    unfold gIn gInner
    have hterm (i j : Fin n) : C.gm 0 x i j * v i * v j ≤ K 0 * ‖v‖ ^ 2 := by
      have hij := hC.1 0 0 i j x hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hij
      have hi := PiLp.norm_apply_le v i
      have hj := PiLp.norm_apply_le v j
      rw [Real.norm_eq_abs] at hi hj
      calc
        _ ≤ |C.gm 0 x i j * v i * v j| := le_abs_self _
        _ ≤ K 0 * ‖v‖ ^ 2 := by
          rw [abs_mul, abs_mul]
          calc
            _ ≤ (K 0 * ‖v‖) * ‖v‖ :=
              mul_le_mul (mul_le_mul hij hi (abs_nonneg _) hK.le) hj
                (abs_nonneg _) (mul_nonneg hK.le (norm_nonneg _))
            _ = _ := by ring
    calc
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, K 0 * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = _ := by simp [Finset.sum_const]; ring
  rw [show C.g = fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z from rfl,
    BG.gIn_smul_field]
  constructor
  · have h := mul_le_mul hlow hbase (by positivity) (Real.exp_pos _).le
    convert h using 1 <;> ring
  · have h := mul_le_mul hupp hupper (le_trans (by positivity) hbase) (Real.exp_pos _).le
    convert h using 1 <;> ring

end LocalCalderon.Thm21.Geom.D4Local
