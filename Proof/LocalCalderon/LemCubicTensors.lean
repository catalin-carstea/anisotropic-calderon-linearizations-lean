module

public import Proof.LocalCalderon.LemCubicCalculus
public import Proof.LocalCalderon.LemCubicSymbol
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Filter
open scoped ContDiff Topology

variable {n : ℕ}

theorem cubic_jet_apply_d1 (f : E n → ℂ) (x : E n) (hf : ContDiffAt ℝ 3 f x)
    (a b i : Fin n) :
    iteratedFDeriv ℝ 2 (d1 f i) x ![axis a, axis b] =
      iteratedFDeriv ℝ 3 f x ![axis a, axis b, axis i] := by
  rw [cubic_d1_jet_apply (q := 2) hf]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The third jet sampled on coordinate axes, with the third derivative index first
to match the input convention of the principal symbol. -/
def cubicJetTensor (Z : Fin n → E n → ℂ) (x : E n)
    (hZ : ∀ k, ContDiffAt ℝ 3 (Z k) x) : cubicSymmetric n := by
  refine ⟨fun k i a b => iteratedFDeriv ℝ 3 (Z k) x ![axis a, axis b, axis i], ?_⟩
  intro k i a b
  have hd := (hZ k).differentiableAt_iteratedFDeriv (m := 2) (by norm_num)
  have hs (r : Fin n) := (cubic_d1_contDiffAt (q := 2) (hZ k) r).isSymmSndFDerivAt
    (by simp)
  have swapFirst (r s t : Fin n) :
      iteratedFDeriv ℝ 3 (Z k) x ![axis r, axis s, axis t] =
        iteratedFDeriv ℝ 3 (Z k) x ![axis s, axis r, axis t] := by
    rw [← cubic_jet_apply_d1 _ _ (hZ k), ← cubic_jet_apply_d1 _ _ (hZ k)]
    exact (hs t).iteratedFDeriv_cons
  have swapLast (r s t : Fin n) :
      iteratedFDeriv ℝ 3 (Z k) x ![axis r, axis s, axis t] =
        iteratedFDeriv ℝ 3 (Z k) x ![axis r, axis t, axis s] := by
    rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
    have he : (fun y => iteratedFDeriv ℝ 2 (Z k) y ![axis s, axis t]) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ 2 (Z k) y ![axis t, axis s]) := by
      filter_upwards [(hZ k).eventually (by simp)] with y hy
      exact ((hy.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)).isSymmSndFDerivAt
        (by simp)).iteratedFDeriv_cons
    change fderiv ℝ (fun y => iteratedFDeriv ℝ 2 (Z k) y ![axis s, axis t]) x (axis r) =
      fderiv ℝ (fun y => iteratedFDeriv ℝ 2 (Z k) y ![axis t, axis s]) x (axis r)
    rw [he.fderiv_eq]
  exact ⟨(swapLast a b i).trans ((swapFirst a i b).trans (swapLast i a b)),
    swapFirst a b i⟩

private def cubicAxisBasis (n : ℕ) : Module.Basis (Fin n) ℝ (E n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

private theorem cubicAxisBasis_apply (i : Fin n) : cubicAxisBasis n i = (axis i : E n) := by
  simp [cubicAxisBasis, axis, EuclideanSpace.basisFun_apply]

/-- A coordinate sampling bound for third-order multilinear maps. -/
theorem cubic_tensor_norm_bound (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Z : Fin n → E n → ℂ) (x : E n)
      (hZ : ∀ k, ContDiffAt ℝ 3 (Z k) x),
      (∑ k, cubicJetNorm x (Z k) 3) ≤ A * ‖cubicJetTensor Z x hZ‖ := by
  let L : (E n [×3]→L[ℝ] ℂ) →ₗ[ℝ] (Fin n → Fin n → Fin n → ℂ) :=
    { toFun := fun F i a b => F ![axis a, axis b, axis i]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    intro F G hFG
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin 3 => cubicAxisBasis n)
    intro v
    have he := congrFun (congrFun (congrFun hFG (v 2)) (v 0)) (v 1)
    have hv : (fun j => cubicAxisBasis n (v j)) =
        (![axis (v 0), axis (v 1), axis (v 2)] : Fin 3 → E n) := by
      funext j
      fin_cases j <;> simp [cubicAxisBasis_apply]
    simpa only [hv, L, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMultilinearMap.coe_coe] using he
  letI := FiniteDimensional.of_injective L hL
  obtain ⟨C, hC, hb⟩ := L.injective_iff_antilipschitz.mp hL
  refine ⟨(n + 1 : ℝ) * C, mul_pos (by positivity) (by exact_mod_cast hC), ?_⟩
  intro Z x hZ
  let T := cubicJetTensor Z x hZ
  have hterm (k : Fin n) : cubicJetNorm x (Z k) 3 ≤ (C : ℝ) * ‖T‖ := by
    have he := hb.le_mul_dist (iteratedFDeriv ℝ 3 (Z k) x) 0
    have he' : cubicJetNorm x (Z k) 3 ≤ (C : ℝ) * ‖L (iteratedFDeriv ℝ 3 (Z k) x)‖ := by
      simpa [cubicJetNorm, dist_eq_norm] using he
    have hnorm : ‖L (iteratedFDeriv ℝ 3 (Z k) x)‖ ≤ ‖T‖ := by
      change ‖T.val k‖ ≤ ‖T.val‖
      exact norm_le_pi_norm T.val k
    exact he'.trans (mul_le_mul_of_nonneg_left hnorm C.coe_nonneg)
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_nonneg C.coe_nonneg (norm_nonneg T)]

end LocalCalderon.Thm21.Geom
