module

public import Proof.LocalCalderon.GlobalPatchG3Weak
public import Proof.LocalCalderon.Frames
import Mathlib

/-! # G3: the inverse-Gram contraction read in a patch -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section Gram

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

theorem GP.contraction_patch (g : Metric n M) (c : CoordPatch n M) (α β : Form n M) {y : E n}
    (hy : y ∈ (c.U : Set (E n))) :
    (∑ i : Fin n, ∑ j : Fin n, (((gram g (c.φ y))⁻¹ i j : ℝ) : ℂ) *
        α (c.φ y) (basisAt _ i) * β (c.φ y) (basisAt _ j)) =
      ∑ k : Fin n, ∑ l : Fin n, (((pullMetric g c.φ y)⁻¹ k l : ℝ) : ℂ) *
        α (c.φ y) (mfderiv Ie J c.φ y (axis k)) * β (c.φ y) (mfderiv Ie J c.φ y (axis l)) := by
  set p := c.φ y with hp
  have hyW : y ∈ GP.W c p := ⟨hy, mem_extChartAt_source _⟩
  set e := extChartAt J p with he
  have hT : e (c.φ y) ∈ e.target := e.map_source (mem_extChartAt_source _)
  have key : ∀ x₂ (h : e.symm (e (c.φ y)) = x₂),
      (∑ i : Fin n, ∑ j : Fin n, (((gram g x₂)⁻¹ i j : ℝ) : ℂ) *
        α x₂ (basisAt _ i) * β x₂ (basisAt _ j)) =
      ∑ i : Fin n, ∑ j : Fin n, (((coeff g p (e (c.φ y)))⁻¹ i j : ℝ) : ℂ) *
        α x₂ (frame p (e (c.φ y)) i) * β x₂ (frame p (e (c.φ y)) j) := by
    intro x₂ h; subst h
    exact gram_contraction_eq_coeff g p hT (α _) (β _)
  rw [key _ (e.left_inv (mem_extChartAt_source _))]
  set L := fderiv ℝ (e ∘ c.φ) y with hL
  have hdet : IsUnit (GP.jacMat L).det := by
    rw [GP.det_jacMat]; exact isUnit_iff_ne_zero.2 (GP.det_chi_ne g c p hyW)
  have hv : ∀ γ : Form n M, (fun k => γ (c.φ y) (mfderiv Ie J c.φ y (axis k))) =
      ((GP.jacMat L)ᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ
        (fun i => γ (c.φ y) (frame p (e (c.φ y)) i)) := fun γ => by
    ext k
    rw [GP.mfderiv_axis_eq c p hy (mem_extChartAt_source _) k]
    refine (form_sum_apply γ (c.φ y) (fun l => (fderiv ℝ (e ∘ c.φ) y (axis k)) l)
      (fun l => (frame p (e (c.φ y)) l : E n))).trans ?_
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, GP.jacMat]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]
  rw [sum_sum_eq_dotProduct, sum_sum_eq_dotProduct, GP.pullMetric_eq g c p hyW, hv α, hv β,
    contraction_change _ _ hdet]

end Gram

end LocalCalderon.Global
