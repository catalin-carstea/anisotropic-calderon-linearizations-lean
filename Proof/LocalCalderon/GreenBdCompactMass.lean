module

public import Proof.LocalCalderon.GreenBdNearMass
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set _root_.Metric

variable {n : ℕ}

/-- A finite cover and its Lebesgue number make the near-diagonal product
mass estimate uniform on a compact set. -/
theorem green_compact_rectangle_mass (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G g : P n → ℂ} (hG : GreenKernel L U G)
    (hg : g =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G)
    (hgc : ContinuousOn g (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag))
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ > 0, ∃ C ≥ (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, x ≠ y → dist x y < δ →
      let r := dist x y / 8
      closedBall x r ⊆ (U : Set (E n)) ∧ closedBall y r ⊆ (U : Set (E n)) ∧
      Real.sqrt (∫ p in ball x r ×ˢ closedBall y r, ‖g p‖ ^ 2) ≤ C * r ^ (2 * alpha n) := by
  classical
  have hloc z hz := green_near_rectangle_mass hn hL hG hg hgc (z := z) (hKU hz)
  choose ε hε hεU C hC hmass using hloc
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun z hz => ball z (ε z hz / 2))
    (fun z hz => ball_mem_nhds z (half_pos (hε z hz)))
  have hs' : K ⊆ ⋃ z : s, ball (z : K).1 (ε (z : K).1 (z : K).2 / 2) := by
    intro x hx
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hzs, hzx⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z, hzs⟩, hzx⟩
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric hK (fun _ : s => isOpen_ball) hs'
  let M := ∑ z ∈ s, C z.1 z.2
  refine ⟨δ, hδ, M, Finset.sum_nonneg (fun z _ => hC z.1 z.2), ?_⟩
  intro x hx y hy hxy hd r
  obtain ⟨⟨z, hz⟩, hball⟩ := hLeb x hx
  have hxZ := hball (mem_ball_self hδ)
  have hyZ := hball (mem_ball.mpr (by rwa [dist_comm]))
  have hx' := mem_ball.mp hxZ
  have hy' := mem_ball.mp hyZ
  have hrt : r < ε z.1 z.2 / 8 := by
    rw [show r = dist x y / 8 from rfl]
    have hh := dist_triangle x z.1 y
    rw [dist_comm z.1 y] at hh
    linarith
  have hballU {a : E n} (ha : dist a z.1 < ε z.1 z.2 / 2) :
      closedBall a r ⊆ (U : Set (E n)) := by
    intro b hb
    apply hεU z.1 z.2
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hb, dist_triangle b a z.1, hε z.1 z.2])
  refine ⟨hballU hx', hballU hy', ?_⟩
  have hxx : x ∈ ball z.1 (ε z.1 z.2) := mem_ball.mpr (by linarith [hε z.1 z.2])
  have hyy : y ∈ ball z.1 (ε z.1 z.2) := mem_ball.mpr (by linarith [hε z.1 z.2])
  exact (hmass z.1 z.2 x hxx y hyy hxy).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun w _ => hC w.1 w.2) hz)
      (Real.rpow_nonneg (div_nonneg dist_nonneg (by norm_num)) _))

end LocalCalderon.Thm21.GB
