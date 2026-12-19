module

public import Proof.LocalCalderon.Thm21LeavesCubic
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom

variable {n : ℕ}

/-- The symmetric part of the principal symbol depends only on the symmetric part
of the coefficient matrix, even when the original matrix is not symmetric. -/
theorem cubic_symbol_symmetrize (G : Fin n → Fin n → ℂ)
    (T : Fin n → Fin n → Fin n → Fin n → ℂ) (a b i j : Fin n) :
    ((∑ k, G k j * T k i a b) + (∑ k, G i k * T k j a b) -
      (2 / n : ℂ) * (∑ k, T k k a b) * G i j) +
    ((∑ k, G k i * T k j a b) + (∑ k, G j k * T k i a b) -
      (2 / n : ℂ) * (∑ k, T k k a b) * G j i) =
    (∑ k, (G k j + G j k) * T k i a b) +
      (∑ k, (G i k + G k i) * T k j a b) -
      (2 / n : ℂ) * (∑ k, T k k a b) * (G i j + G j i) := by
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- Principal second-derivative symbol of the conformal Killing operator. -/
def cubicPrincipal (G : Fin n → Fin n → ℂ) :
    (Fin n → Fin n → Fin n → Fin n → ℂ) →ₗ[ℂ]
      (Fin n → Fin n → Fin n → Fin n → ℂ) where
  toFun T a b i j := (∑ k, G k j * T k i a b) +
    (∑ k, G i k * T k j a b) -
      (2 / n : ℂ) * (∑ k, T k k a b) * G i j
  map_add' T U := by
    ext a b i j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c T := by
    ext a b i j
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    simp only [show ∀ x y z : ℂ, x * (y * z) = y * (x * z) by intros; ring]
    simp only [← Finset.mul_sum]
    ring

/-- The symbol is injective on symmetric third-derivative tensors in Euclidean coordinates. -/
theorem cubicPrincipal_euclidean_kernel (hn : 3 ≤ n)
    (T : Fin n → Fin n → Fin n → Fin n → ℂ)
    (hsym : ∀ k a b c, T k a b c = T k b a c ∧ T k a b c = T k a c b)
    (h : cubicPrincipal (fun i j => if i = j then 1 else 0) T = 0) : T = 0 := by
  apply LocalCalderon.Thm21.lem_cubic_core hn T hsym
  intro a b i j
  have hh := congrFun (congrFun (congrFun (congrFun h a) b) i) j
  simp only [cubicPrincipal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hh
  simpa [Finset.sum_ite_eq, eq_comm] using hh

/-- A tensor in the kernel for an arbitrary coefficient matrix is also in the
kernel for the sum of that matrix and its transpose. -/
theorem cubicPrincipal_kernel_symmetrize (G : Fin n → Fin n → ℂ)
    (T : Fin n → Fin n → Fin n → Fin n → ℂ)
    (h : cubicPrincipal G T = 0) :
    cubicPrincipal (fun i j => G i j + G j i) T = 0 := by
  ext a b i j
  have h1 := congrFun (congrFun (congrFun (congrFun h a) b) i) j
  have h2 := congrFun (congrFun (congrFun (congrFun h a) b) j) i
  simp only [cubicPrincipal, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1 h2 ⊢
  rw [← cubic_symbol_symmetrize G T a b i j, h1, h2, add_zero]

/-- Tensors symmetric in the three derivative indices. -/
def cubicSymmetric (n : ℕ) : Submodule ℂ (Fin n → Fin n → Fin n → Fin n → ℂ) where
  carrier := {T | ∀ k a b c, T k a b c = T k b a c ∧ T k a b c = T k a c b}
  zero_mem' := by simp
  add_mem' := by
    intro T U hT hU k a b c
    simp only [Pi.add_apply]
    constructor <;> congr 1
    · exact (hT k a b c).1
    · exact (hU k a b c).1
    · exact (hT k a b c).2
    · exact (hU k a b c).2
  smul_mem' := by
    intro z T hT k a b c
    simp only [Pi.smul_apply]
    constructor <;> congr 1
    · exact (hT k a b c).1
    · exact (hT k a b c).2

/-- A fixed Euclidean symbol admits a bounded inverse on symmetric tensors. -/
theorem cubicPrincipal_euclidean_bound (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : cubicSymmetric n,
      ‖(T : Fin n → Fin n → Fin n → Fin n → ℂ)‖ ≤
        C * ‖cubicPrincipal (fun i j => if i = j then 1 else 0) (T : Fin n → Fin n → Fin n → Fin n → ℂ)‖ := by
  let L := (cubicPrincipal (fun i j : Fin n => if i = j then 1 else 0)).comp
    (cubicSymmetric n).subtype
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot.mpr
    intro x y hxy
    apply Subtype.ext
    have hz : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have ht := cubicPrincipal_euclidean_kernel hn (x - y : cubicSymmetric n) (x - y).property hz
    have hh := congrArg (fun t : Fin n → Fin n → Fin n → Fin n → ℂ => t) ht
    change (x : Fin n → Fin n → Fin n → Fin n → ℂ) - y = 0 at hh
    exact sub_eq_zero.mp hh
  obtain ⟨C, hC, hbound⟩ := L.injective_iff_antilipschitz.mp hi
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  intro T
  have h := hbound.le_mul_dist T 0
  simpa [L, dist_eq_norm] using h

end LocalCalderon.Thm21.Geom
