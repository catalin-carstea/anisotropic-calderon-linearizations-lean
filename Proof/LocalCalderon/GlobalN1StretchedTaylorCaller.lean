module

public import Proof.LocalCalderon.GlobalN1StretchedTaylor
public import Mathlib.Data.Matrix.Basic

public section

open Set Filter Topology

namespace LocalCalderon.GlobalN1

/-- Entrywise stretched Taylor limits for a finite coefficient matrix, with one
bound for every entry of the matrix and every point of the compact slab. -/
theorem stretched_taylor_matrix {Y m n : Type*} [TopologicalSpace Y] [Fintype m] [Fintype n]
    {K : Set Y} {R : ℝ} {r : ℕ} {F : Y → ℝ → Matrix m n ℂ}
    (hK : IsCompact K) (hR : 0 < R)
    (hsm : ∀ i j, ∀ y ∈ K, ∀ t ∈ Icc 0 R,
      ContDiffAt ℝ r (fun u ↦ F y u i j) t)
    (hcont : ∀ i j, ContinuousOn (fun p : Y × ℝ ↦
      iteratedDeriv r (fun u ↦ F p.1 u i j) p.2) (K ×ˢ Icc 0 R))
    (hvan : ∀ i j, ∀ y ∈ K, ∀ k < r, iteratedDeriv k (fun u ↦ F y u i j) 0 = 0) :
    (∀ i j, ∀ y ∈ K, ∀ s ≥ 0, Tendsto (fun h : ℝ ↦ ((h : ℂ)^r)⁻¹ * F y (h*s) i j)
      (𝓝[>] 0) (𝓝 (((s : ℂ)^r / r.factorial) *
        iteratedDeriv r (fun u ↦ F y u i j) 0))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i j, ∀ y ∈ K, ∀ h > 0, ∀ s ≥ 0, h*s ≤ R →
      ‖((h : ℂ)^r)⁻¹ * F y (h*s) i j‖ ≤ C*s^r) := by
  classical
  have hentry (i : m) (j : n) :=
    stretched_taylor_convergence hK hR (hsm i j) (hcont i j) (hvan i j)
  choose C hC using fun ij : m × n ↦ (hentry ij.1 ij.2).2
  refine ⟨fun i j ↦ (hentry i j).1, ∑ ij, C ij, Finset.sum_nonneg (fun ij _ ↦ (hC ij).1), ?_⟩
  intro i j y hy h hh s hs ht
  exact ((hC (i,j)).2 y hy h hh s hs ht).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun ij _ ↦ (hC ij).1) (Finset.mem_univ (i,j)))
    (pow_nonneg hs _))

end LocalCalderon.GlobalN1

#print axioms LocalCalderon.GlobalN1.stretched_taylor_matrix
