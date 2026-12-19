module

public import Proof.LocalCalderon.GlobalT12FlowLie
public import Proof.LocalCalderon.GlobalT12DefiningMetric
import Mathlib

/-! # T12: the metric in the defining coordinates -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Matrix Filter Set
open scoped Topology
open LocalCalderon.Global.Cap

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem metricDot_eq_chartBilinear (G : Matrix (Fin n) (Fin n) ℝ) (u v : E n) :
    metricDot G u v = chartBilinear (fun a b => G a b) u v := by
  rw [metricDot, chartBilinear_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

omit [NeZero n] in
theorem chartBilinear_swap_of_symm {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, G i j = G j i) (u v : E n) :
    chartBilinear (fun a b => G a b) u v = chartBilinear (fun a b => G a b) v u := by
  rw [chartBilinear_apply, chartBilinear_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hG a b]
  ring

omit [NeZero n] in
theorem pullChartMatrix_symm {F : E n → E n} {G : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hG : ∀ i j, G (F x) i j = G (F x) j i) (i j : Fin n) :
    pullChartMatrix F G x i j = pullChartMatrix F G x j i :=
  chartBilinear_swap_of_symm hG _ _

theorem pullChartMatrix_posDef {F : E n → E n} {G : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hG : (G (F x)).PosDef) (hF : (fderiv ℝ F x).det ≠ 0) :
    (show Matrix (Fin n) (Fin n) ℝ from pullChartMatrix F G x).PosDef := by
  have hGsym (i j : Fin n) : G (F x) i j = G (F x) j i := by
    have h := congrFun (congrFun hG.1 j) i
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun w hw => ?_)
  · ext i j
    exact pullChartMatrix_symm hGsym j i
  · let A := fderiv ℝ F x
    let u : E n := WithLp.toLp 2 w
    have hu : u ≠ 0 := fun e => hw (congrArg WithLp.ofLp e)
    have hA := (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).2 (isUnit_iff_ne_zero.mpr hF)
    have hv : WithLp.ofLp (A u) ≠ 0 := by
      intro hz
      have hAu : A u = 0 := by ext a; exact congrFun hz a
      exact hu (((Module.End.isUnit_iff _).mp hA).1 (hAu.trans A.map_zero.symm))
    have hp := hG.dotProduct_mulVec_pos hv
    rw [show star (WithLp.ofLp (A u)) = WithLp.ofLp (A u) from star_trivial _] at hp
    change 0 < metricDot (G (F x)) (A u) (A u) at hp
    rw [metricDot_eq_chartBilinear, ← chartBilinear_pullChartMatrix F G x u u] at hp
    have hp' : 0 < metricDot (pullChartMatrix F G x) u u := by
      rwa [metricDot_eq_chartBilinear (pullChartMatrix F G x) u u]
    simpa only [metricDot, u, WithLp.ofLp_toLp, star_trivial] using hp' 

end LocalCalderon.Global.T12
