module

public import Proof.LocalCalderon.CollarF1LapProducts
import Proof.LocalCalderon.CollarD1CoreHess
import Proof.LocalCalderon.CollarF1Rellich
import Proof.LocalCalderon.InteriorH2Calc
import Mathlib

/-! Exponential multiplication in the factor Laplacian and drift. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

def expWeight (c : ℝ) (b : E n → ℝ) (x : E n) : ℂ :=
  (Real.exp (c * b x) : ℂ)

theorem d1_expWeight {b : E n → ℝ} {x : E n}
    (hb : DifferentiableAt ℝ b x) (c : ℝ) (i : Fin n) :
    d1 (expWeight c b) i x =
      expWeight c b x * ((c : ℂ) * (d1 b i x : ℝ)) := by
  unfold expWeight
  rw [IH.d1_ofReal (D1.cc_differentiableAt_exp hb c), D1.cc_d1_exp hb]
  push_cast
  rfl

private theorem d2_exp_real {b : E n → ℝ} {x : E n}
    (hb : ContDiffAt ℝ 2 b x) (c : ℝ) (i j : Fin n) :
    d2 (fun y => Real.exp (c * b y)) i j x =
      Real.exp (c * b x) * (c * d2 b i j x + c ^ 2 * d1 b i x * d1 b j x) := by
  have hd := hb.differentiableAt (by norm_num)
  have hdb := Construct.differentiableAt_d1_real hb j
  have he : d1 (fun y => Real.exp (c * b y)) j =ᶠ[nhds x]
      fun y => Real.exp (c * b y) * (c * d1 b j y) := by
    filter_upwards [hb.eventually (by simp)] with y hy
    exact D1.cc_d1_exp (hy.differentiableAt (by norm_num)) c j
  change fderiv ℝ (d1 (fun y => Real.exp (c * b y)) j) x (axis i) = _
  rw [he.fderiv_eq]
  change d1 (fun y => Real.exp (c * b y) * (c * d1 b j y)) i x = _
  rw [d1_mul_real (D1.cc_differentiableAt_exp hd c) (hdb.const_mul c),
    D1.cc_d1_exp hd, D1.cc_d1_const_mul hdb]
  change _ = Real.exp (c * b x) * (c * d1 (d1 b j) i x + _)
  ring

private theorem d2_expWeight {b : E n → ℝ} {x : E n}
    (hb : ContDiffAt ℝ 2 b x) (c : ℝ) (i j : Fin n) :
    d2 (expWeight c b) i j x = expWeight c b x *
      ((c : ℂ) * (d2 b i j x : ℝ) + (c : ℂ) ^ 2 * (d1 b i x : ℝ) * (d1 b j x : ℝ)) := by
  unfold expWeight
  rw [d2_ofReal (((contDiffAt_const (c := c)).mul hb).exp), d2_exp_real hb]
  push_cast
  rfl

theorem lapComplex_expWeight (g : MetricField n) {b : E n → ℝ} {x : E n}
    (hb : ContDiffAt ℝ 2 b x) (c : ℝ) :
    lapComplex g (expWeight c b) x =
      expWeight c b x * ((c : ℂ) * lapComplex g (fun y => (b y : ℂ)) x +
        (c : ℂ) ^ 2 * metricDiffPair g (fun y => (b y : ℂ)) (fun y => (b y : ℂ)) x) := by
  let W := expWeight c b x
  let d := fun i => (d1 b i x : ℝ)
  let D := fun i j => (d2 b i j x : ℝ)
  have hP :
      (∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * d2 (expWeight c b) i j x) =
        W * ((c : ℂ) * ∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * (D i j : ℂ)) +
        W * ((c : ℂ) ^ 2 * ∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * d i * d j) := by
    simp only [d2_expWeight hb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp only [W, D]
        ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp only [W, d]
        ring
  have hT :
      (∑ k, (christoffelTrace g x k : ℂ) * d1 (expWeight c b) k x) =
        W * ((c : ℂ) * ∑ k, (christoffelTrace g x k : ℂ) * d k) := by
    simp only [d1_expWeight (hb.differentiableAt (by norm_num)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [W, d]; ring
  unfold lapComplex
  rw [hP, hT]
  simp only [metricDiffPair, d2_ofReal hb, IH.d1_ofReal (hb.differentiableAt (by norm_num)), W, d, D]
  ring

theorem metricDiffPair_expWeight (g : MetricField n) {b : E n → ℝ} {u : E n → ℂ} {x : E n}
    (hb : DifferentiableAt ℝ b x) (c : ℝ) :
    metricDiffPair g (expWeight c b) u x =
      expWeight c b x * (c : ℂ) * metricDiffPair g (fun y => (b y : ℂ)) u x := by
  simp only [metricDiffPair, d1_expWeight hb, IH.d1_ofReal hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem metricDiffPair_ofReal (g : MetricField n) {b : E n → ℝ} {u : E n → ℂ} {x : E n}
    (hb : DifferentiableAt ℝ b x) (hsym : (g x).transpose = g x) :
    metricDiffPair g (fun y => (b y : ℂ)) u x = gradPairComplex g b u x := by
  have hI : ((g x)⁻¹).transpose = (g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hS (i j : Fin n) : (g x)⁻¹ i j = (g x)⁻¹ j i :=
    (congrFun (congrFun hI i) j).symm
  unfold metricDiffPair gradPairComplex gradVec
  simp only [IH.d1_ofReal hb, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hS j i]

theorem lapComplex_mul_expWeight {g : MetricField n} {b : E n → ℝ} {u : E n → ℂ} {x : E n}
    (hsym : (g x).transpose = g x) (hb : ContDiffAt ℝ 2 b x) (hu : ContDiffAt ℝ 2 u x) (c : ℝ) :
    lapComplex g (fun y => expWeight c b y * u y) x =
      expWeight c b x * (lapComplex g u x + 2 * (c : ℂ) * gradPairComplex g b u x +
        ((c : ℂ) * (lap g b x : ℝ) + (c : ℂ) ^ 2 * gradPairComplex g b (fun y => (b y : ℂ)) x) *
        u x) := by
  have hw : ContDiffAt ℝ 2 (expWeight c b) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((contDiffAt_const (c := c)).mul hb).exp
  have hd := hb.differentiableAt (by norm_num)
  rw [lapComplex_mul hsym hw hu, lapComplex_expWeight g hb, metricDiffPair_expWeight g hd c,
    metricDiffPair_ofReal g hd hsym, metricDiffPair_ofReal g hd hsym, lapComplex_ofReal g hb]
  ring

end LocalCalderon.Thm21.Geom.Energy
