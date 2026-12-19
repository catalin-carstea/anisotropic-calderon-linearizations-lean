module

public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.LemCubicRemainder
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open scoped ContDiff

variable {n : ℕ}

/-- **B.2** `lem_cubic` (TeX 2839–2866), the estimate used by E7 (TeX 1420): for `n ≥ 3`,
`|∂³Z| ≤ C(|∂²𝒦_g Z| + |j²Z|)` at each point, with `C` depending only on bounds for `g` up to
order 3 and its ellipticity.  Symbol level: `lem_cubic_core` (proved in `work/`). -/
theorem lem_cubic : LemCubicStmt n := by
  intro hn K hK
  obtain ⟨A, hA, hTensor⟩ := cubic_tensor_norm_bound n
  obtain ⟨C, hC, hPrincipal⟩ := cubicPrincipal_metric_bound (n := n) hn
    (K 0) (K 0)⁻¹ (inv_pos.mpr hK)
  obtain ⟨D, B, hD, hB, hLower⟩ := cubic_lower_jet_bound (n := n) K hK
  let H := (n : ℝ) * (6 * D + 3 * (4 * ‖-(2 / n : ℂ)‖ * D) + 4 * B)
  refine ⟨A * C * max 1 H, ?_⟩
  intro g Z x hg hZ hgj hell
  have hx : g x ∈ cubicMetricFamily (K 0) (K 0)⁻¹ := by
    refine ⟨?_, hell⟩
    apply (pi_norm_le_iff_of_nonneg hK.le).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg hK.le).mpr
    intro j
    simpa using (hgj i j 0 (by omega))
  obtain ⟨hG, hL⟩ := hLower g x hx hg hgj
  let J := ∑ k, ∑ q ∈ Finset.range 3, cubicJetNorm x (Z k) q
  let P := ∑ i, ∑ j, cubicJetNorm x (confKilling g Z i j) 2
  have hJ : 0 ≤ J := by unfold J cubicJetNorm; positivity
  have hP : 0 ≤ P := by unfold P cubicJetNorm; positivity
  change (∑ k, cubicJetNorm x (Z k) 3) ≤ A * C * max 1 H * (P + J)
  calc
    _ ≤ A * ‖cubicJetTensor Z x hZ‖ := hTensor Z x hZ
    _ ≤ A * (C * ‖cubicPrincipal (fun i j => (g x i j : ℂ)) (cubicJetTensor Z x hZ)‖) :=
      mul_le_mul_of_nonneg_left (hPrincipal _ hx _) hA.le
    _ ≤ A * C * (P + H * J) := by
      rw [← mul_assoc A C]
      exact mul_le_mul_of_nonneg_left (cubic_remainder_estimate D B hD hB g Z x hZ hG hL)
        (mul_nonneg hA.le hC.le)
    _ ≤ _ := by
      rw [mul_assoc (A * C), mul_add (max 1 H) P J]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA.le hC.le)
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 H) hP)
        (mul_le_mul_of_nonneg_right (le_max_right 1 H) hJ)

end LocalCalderon.Thm21.Geom
