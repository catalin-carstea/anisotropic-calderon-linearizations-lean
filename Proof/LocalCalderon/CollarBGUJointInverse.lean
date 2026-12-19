module

public import Proof.LocalCalderon.CollarBGUImplicitJets
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open Set Filter TauCeti
open scoped ContDiff Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A bound on the inverse of the vertical derivative controls the left
inverse of the full triangular derivative of a shooting chart. -/
theorem exists_shooting_left_inverse {e : X × X → X} {z : X × X}
    (he : DifferentiableAt ℝ e z) (R : X →L[ℝ] X)
    (hR : R.comp (fderiv ℝ (fun w => e (z.1, w)) z.2) = ContinuousLinearMap.id ℝ X) :
    ∃ L : (X × X) →L[ℝ] X × X,
      L.comp (fderiv ℝ (fun p => (p.1, e p)) z) = ContinuousLinearMap.id ℝ (X × X) ∧
      ‖L‖ ≤ 1 + ‖R‖ * (1 + ‖fderiv ℝ e z‖) := by
  let P := ContinuousLinearMap.fst ℝ X X
  let Q := ContinuousLinearMap.snd ℝ X X
  let D₁ := (fderiv ℝ e z).comp (ContinuousLinearMap.inl ℝ X X)
  let L := P.prod (R.comp (Q - D₁.comp P))
  have hD₁ (u : X) : D₁ u = (fderiv ℝ e z) (u, 0) := rfl
  have hd : fderiv ℝ (fun p => (p.1, e p)) z = P.prod (fderiv ℝ e z) :=
    (P.hasFDerivAt.prodMk he.hasFDerivAt).fderiv
  refine ⟨L, ?_, ?_⟩
  · rw [hd]
    apply ContinuousLinearMap.ext
    intro u
    change (u.1, R ((fderiv ℝ e z) u - D₁ u.1)) = u
    have hs := fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right
      (show DifferentiableAt ℝ e (z.1, z.2) from he) u
    have hleft : fderiv ℝ (fun v => e (v, z.2)) z.1 = D₁ :=
      fderiv_slice_left (show DifferentiableAt ℝ e (z.1, z.2) from he)
    rw [hleft] at hs
    rw [hs, add_sub_cancel_left]
    exact Prod.ext rfl (DFunLike.congr_fun hR u.2)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change max ‖u.1‖ ‖R (u.2 - D₁ u.1)‖ ≤ _
    have hpos : 0 ≤ ‖R‖ * (1 + ‖fderiv ℝ e z‖) := by positivity
    have hnorm : ‖u.2 - D₁ u.1‖ ≤ (1 + ‖fderiv ℝ e z‖) * ‖u‖ := by
      rw [hD₁]
      calc
        _ ≤ ‖u.2‖ + ‖(fderiv ℝ e z) (u.1, 0)‖ := norm_sub_le _ _
        _ ≤ ‖u‖ + ‖fderiv ℝ e z‖ * ‖u‖ := by
          apply add_le_add (norm_snd_le _)
          exact ((fderiv ℝ e z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (by simpa [Prod.norm_def] using norm_fst_le u) (norm_nonneg _))
        _ = _ := by ring
    apply max_le
    · exact (norm_fst_le u).trans (le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hpos))
    · exact ((R.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))

/-- Positive-order jets of a triangular shooting chart cost at most the
corresponding endpoint jets plus one. -/
theorem norm_shooting_jet_le {e : X × X → X} {z : X × X} {j : ℕ} (hj : 0 < j)
    (he : ContDiffAt ℝ ∞ e z) :
    ‖iteratedFDeriv ℝ j (fun p => (p.1, e p)) z‖ ≤ 1 + ‖iteratedFDeriv ℝ j e z‖ := by
  let P := ContinuousLinearMap.fst ℝ X X
  have hP : ‖iteratedFDeriv ℝ j P z‖ ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hj with h | h
    · subst j
      rw [norm_iteratedFDeriv_one, P.fderiv]
      exact ContinuousLinearMap.norm_fst_le _ _ _
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h
      rw [hm, P.iteratedFDeriv_add_two, norm_zero]
      exact zero_le_one
  change ‖iteratedFDeriv ℝ j (fun p => (P p, e p)) z‖ ≤ _
  rw [iteratedFDeriv_prodMk P.contDiff.contDiffAt he (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
  apply max_le
  · exact ((iteratedFDeriv ℝ j P z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hP.trans (le_add_of_nonneg_right (norm_nonneg _)))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  · exact ((iteratedFDeriv ℝ j e z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))

end LocalCalderon.Thm21.Geom.BG
