module

public import Proof.LocalCalderon.CollarCurvCalc
public import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

/-! Coordinate form of the product Hessian on the distance germ. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open LocalCalderon.Thm21 D1 PG
open scoped ContDiff
variable {n : ℕ}

private theorem sum_ex (U : E n) : (∑ i, U i • ex i) = ((U, 0) : P n) := by
  apply Prod.ext
  · simpa [ex, Prod.fst_sum] using cc_sum_axis U
  · simp [ex, Prod.snd_sum]

private theorem sum_ey (V : E n) : (∑ i, V i • ey i) = ((0, V) : P n) := by
  apply Prod.ext
  · simp [ey, Prod.fst_sum]
  · simpa [ey, Prod.snd_sum] using cc_sum_axis V

private theorem product_basis (U V : E n) :
    ((U, V) : P n) = (∑ i, U i • ex i) + (∑ j, V j • ey j) := by
  rw [sum_ex, sum_ey]
  simp

private theorem linear_pair_eval (D : P n →L[ℝ] ℝ) (U V : E n) :
    D (U, V) = (∑ k, U k * D (ex k)) + (∑ k, V k * D (ey k)) := by
  conv_lhs => rw [product_basis U V]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

private theorem bilinear_sum_eval (B : P n →L[ℝ] P n →L[ℝ] ℝ)
    (u v : Fin n → ℝ) (a b : Fin n → P n) :
    B (∑ i, u i • a i) (∑ j, v j • b j) = ∑ i, ∑ j, B (a i) (b j) * u i * v j := by
  calc
    B (∑ i, u i • a i) (∑ j, v j • b j) =
        ∑ i, u i * B (a i) (∑ j, v j • b j) := by
      let ev := ContinuousLinearMap.apply ℝ ℝ (∑ j, v j • b j)
      change ev (B (∑ i, u i • a i)) = ∑ i, u i * ev (B (a i))
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem second_quad (B : P n →L[ℝ] P n →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (U V : E n) :
    B (U, V) (U, V) =
      (∑ i, ∑ j, B (ex i) (ex j) * U i * U j) +
        2 * (∑ i, ∑ j, B (ex i) (ey j) * U i * V j) +
        ∑ i, ∑ j, B (ey i) (ey j) * V i * V j := by
  conv_lhs => rw [product_basis U V]
  have happ (f g : P n →L[ℝ] ℝ) (z : P n) : (f + g) z = f z + g z := rfl
  simp only [map_add, happ, bilinear_sum_eval]
  have hcross :
      (∑ i, ∑ j, B (ey i) (ex j) * V i * U j) = ∑ i, ∑ j, B (ex i) (ey j) * U i * V j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hs (ey j) (ex i)]
      ring
  rw [hcross]
  ring

private theorem christoffel_pairing (g : MetricField n) (x : E n) (U : E n) (a : Fin n → ℝ) :
    (∑ k, chr g x U U k * a k) = ∑ i, ∑ j, (∑ k, christoffel g x k i j * a k) * U i * U j := by
  simp only [cc_chr_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- A local `C²` germ suffices to identify the index-form Hessian with the Hessian
in the mixed pseudoconvexity condition. -/
theorem prodHess_eq_QF {ρ : P n → ℝ} {p : P n} (hf : ContDiffAt ℝ 2 ρ p)
    (g₁ g₂ : MetricField n) (U V : E n) :
    prodHess g₁ g₂ ρ p U V = QF g₁ g₂ ρ p U.ofLp V.ofLp := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ρ) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hslot (x y : P n) :
      fderiv ℝ (fun q => fderiv ℝ ρ q y) p x = fderiv ℝ (fderiv ℝ ρ) p x y := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hsym := hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  unfold prodHess
  rw [hslot, second_quad _ hsym.eq, linear_pair_eval, christoffel_pairing, christoffel_pairing]
  simp only [QF, hxx, hyy, hxy, rx, ry, hslot, sub_mul, Finset.sum_sub_distrib]
  ring

end LocalCalderon.Thm21.Geom
