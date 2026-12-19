module

public import Proof.LocalCalderon.CollarF1Conformal
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.CollarD1CoreHess
import Proof.LocalCalderon.CollarF1Rellich
import Proof.LocalCalderon.CollarD4XTrace
import Mathlib

/-! Product calculus for the conformal conjugation of the factor Laplacian. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

def metricDiffPair (g : MetricField n) (v u : E n → ℂ) (x : E n) : ℂ :=
  ∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * d1 v i x * d1 u j x

theorem lapComplex_mul {g : MetricField n} {v u : E n → ℂ} {x : E n}
    (hsym : (g x).transpose = g x) (hv : ContDiffAt ℝ 2 v x) (hu : ContDiffAt ℝ 2 u x) :
    lapComplex g (fun y => v y * u y) x =
      v x * lapComplex g u x + u x * lapComplex g v x + 2 * metricDiffPair g v u x := by
  have hI : ((g x)⁻¹).transpose = (g x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  have hS (i j : Fin n) : (g x)⁻¹ i j = (g x)⁻¹ j i :=
    (congrFun (congrFun hI i) j).symm
  have hswap :
      (∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * (d1 v j x * d1 u i x)) = metricDiffPair g v u x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hS j i]; ring
  have hpair :
      (∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * (d1 v i x * d1 u j x)) = metricDiffPair g v u x := by
    simp only [metricDiffPair, mul_assoc]
  have hg₁ :
      (∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * (d2 v i j x * u x)) =
        u x * (∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * d2 v i j x) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hg₂ :
      (∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * (v x * d2 u i j x)) =
        v x * (∑ i, ∑ j, ((g x)⁻¹ i j : ℂ) * d2 u i j x) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc₁ :
      (∑ k, (christoffelTrace g x k : ℂ) * (d1 v k x * u x)) =
        u x * (∑ k, (christoffelTrace g x k : ℂ) * d1 v k x) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hc₂ :
      (∑ k, (christoffelTrace g x k : ℂ) * (v x * d1 u k x)) =
        v x * (∑ k, (christoffelTrace g x k : ℂ) * d1 u k x) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [lapComplex, PU.d2_mul hv hu, IH.d1_mul (hv.differentiableAt (by norm_num))
    (hu.differentiableAt (by norm_num)), mul_add, Finset.sum_add_distrib,
    hswap, hpair, hg₁, hg₂, hc₁, hc₂]
  ring

theorem d2_ofReal {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    d2 (fun y => (f y : ℂ)) i j x = ((d2 (F := ℝ) f i j x : ℝ) : ℂ) := by
  have hne : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have he : d1 (fun y => (f y : ℂ)) j =ᶠ[nhds x] fun y => ((d1 f j y : ℝ) : ℂ) := by
    filter_upwards [hne] with y hy
    exact IH.d1_ofReal (hy.differentiableAt (by norm_num)) j
  unfold d2
  rw [show (fun z => fderiv ℝ (fun y => (f y : ℂ)) z (axis j)) = d1 (fun y => (f y : ℂ)) j from rfl,
    he.fderiv_eq]
  change d1 (fun y => ((d1 f j y : ℝ) : ℂ)) i x = ((d1 (F := ℝ) (d1 f j) i x : ℝ) : ℂ)
  exact IH.d1_ofReal (Construct.differentiableAt_d1_real hf j) i

theorem lapComplex_ofReal (g : MetricField n) {f : E n → ℝ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) :
    lapComplex g (fun y => (f y : ℂ)) x = (lap g f x : ℂ) := by
  rw [D4X.lap_eq]
  simp only [lapComplex, D4X.hessMat, d2_ofReal hf, IH.d1_ofReal (hf.differentiableAt (by norm_num)),
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [christoffelTrace, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

end LocalCalderon.Thm21.Geom.Energy
