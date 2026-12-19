module

public import Proof.LocalCalderon.InteriorH2Energy
public import Proof.LocalCalderon.Thm21Defs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open Set MeasureTheory TopologicalSpace Filter
open IH
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- Compact collar for all sufficiently small balls centered in the chosen compact set. -/
theorem compact_ball_neighborhood {U : Opens (E n)} {K : Set (E n)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ S : Set (E n), IsCompact S ∧ S ⊆ U ∧
      ∃ δ > (0 : ℝ), ∀ y ∈ K, Metric.closedBall y δ ⊆ S := by
  obtain ⟨δ₁, hδ₁, hU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  obtain ⟨δ₂, hδ₂, hC⟩ := hK.exists_isCompact_cthickening
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  refine ⟨Metric.cthickening δ K, ?_, ?_, δ, hδ, fun y hy => ?_⟩
  · exact hC.of_isClosed_subset Metric.isClosed_cthickening (Metric.cthickening_mono (min_le_right ..) K)
  · exact (Metric.cthickening_mono (min_le_left ..) K).trans hU
  · exact Metric.closedBall_subset_cthickening hy δ

theorem compact_uniform_ellipticity {m : E n → Matrix (Fin n) (Fin n) ℝ} {S : Set (E n)}
    (hmc : ∀ i k, ContinuousOn (fun x => m x i k) S) (hS : IsCompact S) (hell : ∀ x ∈ S, (m x).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ S, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ := by
  classical
  set T : Set (Fin n → ℝ) := {ξ | ∑ k, ξ k ^ 2 = 1} with hT
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun ξ hξ => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      have : ξ k ^ 2 ≤ 1 := by
        rw [← show ∑ k, ξ k ^ 2 = 1 from hξ]
        exact Finset.single_le_sum (f := fun k => ξ k ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hcont : ContinuousOn (fun p : E n × (Fin n → ℝ) => qf m p.1 p.2) (S ×ˢ T) := by
    unfold qf
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ => ?_
    exact (((continuous_apply i).comp continuous_snd).continuousOn.mul
      ((hmc i k).comp (continuous_fst.continuousOn (s := S ×ˢ T)) fun _ hx => hx.1)).mul
        ((continuous_apply k).comp continuous_snd).continuousOn
  have hzero : ∀ x (ξ : Fin n → ℝ), ∑ k, ξ k ^ 2 = 0 → qf m x ξ = 0 := fun x ξ hξ => by
    have h0 := sq_sum_zero hξ
    simp [qf, h0]
  by_cases hne : (S ×ˢ T).Nonempty
  · obtain ⟨p, hp, hmin⟩ := (hS.prod hTc).exists_isMinOn hne hcont
    have hpos : 0 < qf m p.1 p.2 := by
      have hξ : p.2 ≠ 0 := by
        intro h0
        have : ∑ k, p.2 k ^ 2 = 1 := hp.2
        simp [h0] at this
      have := (hell p.1 hp.1).dotProduct_mulVec_pos hξ
      simpa [qf, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using this
    refine ⟨qf m p.1 p.2, hpos, fun x hx ξ => ?_⟩
    by_cases hξ : ∑ k, ξ k ^ 2 = 0
    · rw [hξ, hzero x ξ hξ]; simp
    · obtain ⟨r, hr0, hrr, hη⟩ := exists_unit hξ
      have h1 : qf m p.1 p.2 ≤ qf m x (fun k => ξ k / r) :=
        hmin (show (x, fun k => ξ k / r) ∈ S ×ˢ T from ⟨hx, hη⟩)
      have hscale : qf m x ξ = r ^ 2 * qf m x (fun k => ξ k / r) := by
        unfold qf
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
      rw [hscale, ← hrr]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]
  · refine ⟨1, one_pos, fun x hx ξ => ?_⟩
    by_cases hξ : ∑ k, ξ k ^ 2 = 0
    · rw [hξ, hzero x ξ hξ]; simp
    · exfalso; apply hne
      obtain ⟨r, hr0, hrr, hη⟩ := exists_unit hξ
      exact ⟨(x, fun k => ξ k / r), hx, hη⟩

end LocalCalderon.Thm21.Inhom
