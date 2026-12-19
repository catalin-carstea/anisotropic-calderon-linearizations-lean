module

public import Proof.LocalCalderon.LemCubicMetrics
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Matrix

variable {n : ℕ}

private theorem cubic_contract {G B : Fin n → Fin n → ℂ}
    (h : ∀ i b, ∑ j, G i j * B j b = if i = b then 1 else 0)
    (i : Fin n) (f : Fin n → ℂ) :
    (∑ b, ∑ j, B j b * (G i j * f b)) = f i := by
  calc
    _ = ∑ b, (∑ j, G i j * B j b) * f b := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by simp [h, eq_comm]

/-- For a symmetric invertible coefficient matrix, the twice differentiated symbol
has trivial kernel. This contracts the permuted symbol equations with the inverse metric. -/
theorem cubicPrincipal_symmetric_kernel (hn : 3 ≤ n)
    (G B : Matrix (Fin n) (Fin n) ℂ) (hs : G.IsSymm) (hGB : G * B = 1)
    (hBG : B * G = 1) (T : cubicSymmetric n)
    (hT : cubicPrincipal G T = 0) : T = 0 := by
  have hsym (i j : Fin n) : G i j = G j i := by
    exact (congrFun (congrFun hs j) i)
  have h (i b : Fin n) : ∑ j, G i j * B j b = if i = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hGB i) b
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn2 : (n : ℂ) - 2 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show n ≠ 2 by omega)
  have hn1 : (n : ℂ) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show n ≠ 1 by omega)
  let H (a b : Fin n) := (∑ k, T.val k k a b) / (n : ℂ)
  let U (j i a b : Fin n) := ∑ k, G j k * T.val k i a b
  have us (j i a b : Fin n) : U j i a b = U j a i b := by
    simp only [U]
    exact Finset.sum_congr rfl fun k _ => by rw [(T.property k i a b).1]
  have eqn (i j a b : Fin n) : U j i a b + U i j a b = 2 * H a b * G i j := by
    have he := congrFun (congrFun (congrFun (congrFun hT a) b) i) j
    change (∑ k, G k j * T.val k i a b) + U i j a b -
      (2 / n : ℂ) * (∑ k, T.val k k a b) * G i j = 0 at he
    have hh : (∑ k, G k j * T.val k i a b) = U j i a b :=
      Finset.sum_congr rfl fun k _ => by rw [hsym k j]
    rw [hh] at he
    dsimp [H]
    linear_combination he
  have perm (j i a b : Fin n) :
      U j i a b = G i j * H a b + G a j * H i b - G i a * H j b := by
    have e1 := eqn i j a b
    have e2 := eqn a j i b
    have e3 := eqn i a j b
    rw [← us j i a b, us a j i b] at e2
    rw [us i a j b] at e3
    linear_combination (e1 + e2 - e3) / 2
  let D := ∑ b, ∑ j, B j b * H j b
  have contractU (i a : Fin n) :
      (∑ b, ∑ j, B j b * U j i a b) = (n : ℂ) * H i a := by
    have contractRow (b : Fin n) :
        (∑ j, B j b * U j i a b) = T.val b i a b := by
      unfold U
      rw [show (∑ j, B j b * ∑ k, G j k * T.val k i a b) =
          ∑ k, (∑ j, G k j * B j b) * T.val k i a b by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
          rw [hsym j k]; ring]
      simp [h, eq_comm]
    simp only [contractRow]
    unfold H
    rw [mul_div_cancel₀ _ hn0] <;> try ring
    exact Finset.sum_congr rfl fun b _ => by
      rw [(T.property b i a b).2, (T.property b i b a).1]
  have traceEq (i a : Fin n) : ((n : ℂ) - 2) * H i a = -G i a * D := by
    have he := contractU i a
    simp only [perm, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      cubic_contract h] at he
    have hf : (∑ b, ∑ j, B j b * (G i a * H j b)) = G i a * D := by
      simp only [D, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    have hH : H a i = H i a := by
      unfold H
      congr 1
      exact Finset.sum_congr rfl fun k _ => (T.property k k a i).2
    rw [hf, hH] at he
    linear_combination -he
  have traceG : (∑ b, ∑ j, B j b * G j b) = (n : ℂ) := by
    calc
      _ = ∑ b, (∑ j, G b j * B j b) := by
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by
          rw [hsym j b]; ring
      _ = _ := by simp [h]
  have hD : D = 0 := by
    have e : ((n : ℂ) - 2) * D = -(n : ℂ) * D := by
      calc
        _ = ∑ b, ∑ j, B j b * (((n : ℂ) - 2) * H j b) := by
          simp only [D, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
        _ = -(∑ b, ∑ j, B j b * G j b) * D := by
          simp only [traceEq, Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by rw [traceG]
    have ed : (2 * ((n : ℂ) - 1)) * D = 0 := by linear_combination e
    exact (mul_eq_zero.mp ed).resolve_left (mul_ne_zero (by norm_num) hn1)
  have hH (i a : Fin n) : H i a = 0 := by
    have e := traceEq i a
    rw [hD, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hn2
  have hU (j i a b : Fin n) : U j i a b = 0 := by simp [perm, hH]
  apply Subtype.ext
  funext k i a b
  have he := congrFun (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
      M *ᵥ (fun l => T.val l i a b)) hBG) k
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at he
  have hz : G *ᵥ (fun l => T.val l i a b) = 0 := by
    funext j
    exact hU j i a b
  rw [hz, Matrix.mulVec_zero] at he
  exact he.symm

/-- Ellipticity implies nonsingularity even for a nonsymmetric metric. -/
theorem cubicMetricFamily_isUnit (R c : ℝ) (hc : 0 < c)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G ∈ cubicMetricFamily (n := n) R c) :
    IsUnit G := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  apply (injective_iff_map_eq_zero (Matrix.mulVecLin G)).mpr
  intro u hu
  change G *ᵥ u = 0 at hu
  let v : E n := WithLp.toLp 2 u
  by_contra hne
  have hv : v ≠ 0 := by
    intro h
    apply hne
    exact congrArg (fun w : E n => WithLp.ofLp w) h
  have he (i : Fin n) : ∑ j, G i j * u j = 0 := congrFun hu i
  have hsum : (∑ i, ∑ j, G i j * v i * v j) = 0 := by
    simp only [v]
    calc
      _ = ∑ i, u i * (∑ j, G i j * u j) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          change G i j * u i * u j = u i * (G i j * u j)
          ring
      _ = _ := by simp [he]
  have hl := hG.2 v
  rw [hsum] at hl
  exact (not_le_of_gt (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2))) hl

/-- The uniform symbol estimate on a bounded elliptic family of real metrics. -/
theorem cubicPrincipal_metric_bound (hn : 3 ≤ n) (R c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ G ∈ cubicMetricFamily (n := n) R c, ∀ T : cubicSymmetric n,
      ‖T‖ ≤ C * ‖cubicPrincipal (fun i j => (G i j : ℂ)) T‖ := by
  let f (G : Fin n → Fin n → ℝ) (i j : Fin n) := (G i j : ℂ)
  have hf : Continuous f := by
    exact continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ G' ∈ f '' cubicMetricFamily R c,
      ∀ T : cubicSymmetric n, ‖T‖ ≤ C * ‖cubicPrincipal G' T‖ by
    obtain ⟨C, hC, hb⟩ := h
    exact ⟨C, hC, fun G hG => hb (f G) ⟨G, hG, rfl⟩⟩
  apply cubicPrincipal_compact_bound _ ((cubicMetricFamily_compact R c).image hf)
  rintro _ ⟨G, hG, rfl⟩ T hT
  let Gm : Matrix (Fin n) (Fin n) ℝ := Matrix.of G
  let S := Gm + Gmᵀ
  have hS : IsUnit S := (cubicMetricFamily_posDef R c hc Gm hG).isUnit
  have hd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  let A := S.map Complex.ofRealHom
  let B := S⁻¹.map Complex.ofRealHom
  have ha : A.IsSymm := by
    ext i j
    simp [A, S, Matrix.transpose_apply, add_comm]
  have hAB : A * B = 1 := by
    simpa [A, B, Matrix.map_mul] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
      M.map Complex.ofRealHom) (Matrix.mul_nonsing_inv S hd)
  have hBA : B * A = 1 := by
    simpa [A, B, Matrix.map_mul] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
      M.map Complex.ofRealHom) (Matrix.nonsing_inv_mul S hd)
  apply cubicPrincipal_symmetric_kernel hn A B ha hAB hBA T
  have he : A = fun i j => f G i j + f G j i := by ext i j; simp [A, f, S, Gm]
  rw [he]
  exact cubicPrincipal_kernel_symmetrize (f G) T hT

end LocalCalderon.Thm21.Geom
