module

public import Proof.LocalCalderon.GreenBdRectangleMass
public import Proof.LocalCalderon.GreenBdAlpha
import Proof.LocalCalderon.GreenBdSharpBlock
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter _root_.Metric
open scoped ENNReal

variable {n : ℕ}

/-- The sharp block operator bound gives the product (L^2) mass on a
rectangle of radius one eighth of the distance to the diagonal. -/
theorem green_near_rectangle_mass (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G g : P n → ℂ} (hG : GreenKernel L U G)
    (hg : g =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G)
    (hgc : ContinuousOn g (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag))
    {z : E n} (hz : z ∈ U) :
    ∃ ε > 0, closedBall z ε ⊆ (U : Set (E n)) ∧ ∃ C ≥ (0 : ℝ),
      ∀ x ∈ ball z ε, ∀ y ∈ ball z ε, x ≠ y →
        let r := dist x y / 8
        Real.sqrt (∫ p in ball x r ×ˢ closedBall y r, ‖g p‖ ^ 2) ≤ C * r ^ (2 * alpha n) := by
  obtain ⟨δ, hδ, hδU, C, hC, hblock⟩ := green_sharp_block hn hL hG hz
  let K := closedBall z δ
  obtain ⟨R, hR, D, hD, hrows⟩ := green_row_of_block hn hL hG hg (isCompact_closedBall z δ) hδU
  let ε := min (δ / 4) (min R 1)
  have hε : 0 < ε := lt_min (by positivity) (lt_min hR zero_lt_one)
  have hεδ : ε ≤ δ / 4 := min_le_left _ _
  have hεR : ε ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let C₀ := C * (2 : ℝ) ^ (2 * alpha n)
  have hC₀ : 0 ≤ C₀ := by positivity
  let J := Real.sqrt ((volume : Measure (E n)).real (ball 0 1))
  refine ⟨ε, hε, (closedBall_subset_closedBall (by linarith)).trans hδU,
    J * D * C₀, by positivity, ?_⟩
  intro x hx y hy hxy r
  have hd : 0 < dist x y := dist_pos.mpr hxy
  have hr : 0 < r := by dsimp [r]; positivity
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  have hrt : r < ε / 4 := by
    have hh := dist_triangle x z y
    rw [dist_comm z y] at hh
    dsimp [r]
    linarith
  let W : Opens (E n) := ⟨ball x (3 * r), isOpen_ball⟩
  let B := closedBall y r
  have hWK : (W : Set (E n)) ⊆ K := by
    intro a ha
    have hax : dist a x < 3 * r := mem_ball.mp ha
    exact mem_closedBall.mpr (by linarith [dist_triangle a x z])
  have hBK : B ⊆ K := by
    intro a ha
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp ha, dist_triangle a y z])
  have hWb : Disjoint (W : Set (E n)) B := by
    apply disjoint_left.mpr
    intro a ha hb
    have hax : dist a x < 3 * r := mem_ball.mp ha
    have hay : dist a y ≤ r := mem_closedBall.mp hb
    have hh := dist_triangle x a y
    rw [dist_comm x a] at hh
    have heq : dist x y = 8 * r := by dsimp [r]; ring
    linarith
  have hprod : (W : Set (E n)) ×ˢ B ⊆
      (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact ⟨⟨hδU (hWK ha), hδU (hBK hb)⟩,
      fun h => disjoint_left.mp hWb ha (by simpa only [show a = b from h] using hb)⟩
  have hrow : ∀ a ∈ ball x r, eLpNorm (fun b => g (a, b)) 2 (volume.restrict B) ≤
      ENNReal.ofReal (D * r ^ (-(n : ℝ) / 2) * (C₀ * r ^ (2 * alpha n))) := by
    intro a ha
    have haW : a ∈ W := ball_subset_ball (by linarith) ha
    have haz : dist a z ≤ δ := mem_closedBall.mp (hWK haW)
    have haB : closedBall a r ⊆ W := by
      intro b hb
      exact mem_ball.mpr (by linarith [mem_closedBall.mp hb, mem_ball.mp ha, dist_triangle b a x])
    have ha₂ : ball a (2 * r) ⊆ K := by
      intro b hb
      apply hWK
      exact mem_ball.mpr (by linarith [mem_ball.mp hb, mem_ball.mp ha, dist_triangle b a x])
    have hy₂ : ball y (2 * r) ⊆ K := by
      intro b hb
      exact mem_closedBall.mpr (by linarith [mem_ball.mp hb, dist_triangle b y z])
    apply hrows (hWK.trans hδU) (isCompact_closedBall y r) (hBK.trans hδU) hWb
      (hgc.mono hprod) (hWK haW) ⟨hr, by linarith⟩ haB (mul_nonneg hC₀ (Real.rpow_nonneg hr.le _))
    intro f hf hfs
    have hsol := (green_solOp hG (isCompact_closedBall y r)
      (hBK.trans hδU)).sol f ⟨hf, hfs⟩
    have hm : MemLp (kernelOp U G f) 2 (volume.restrict (ball a (2 * r))) :=
      (hsol.1 K hδU (isCompact_closedBall _ _)).mono_measure (Measure.restrict_mono ha₂ le_rfl)
    have hmono : lpNorm (kernelOp U G f) 2 (volume.restrict (ball a r)) ≤
        lpNorm (kernelOp U G f) 2 (volume.restrict (ball a (2 * r))) :=
      ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_measure _
        (Measure.restrict_mono (ball_subset_ball (by linarith)) le_rfl))
    refine hmono.trans ((hblock a y (hBK (mem_closedBall_self hr.le)) (2 * r)
      ⟨by linarith, by linarith⟩ ha₂ hy₂ f hf
      (fun b hb => hfs b (fun hb' => hb (closedBall_subset_ball (by linarith) hb')))).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num) hr.le]
    dsimp [C₀]
    ring
  have hmass := rectangle_mass_of_rows (by omega) hr (isCompact_closedBall y r)
    (hgc.mono ((prod_mono (closedBall_subset_ball (by linarith) : closedBall x r ⊆ W)
      Subset.rfl).trans hprod))
    (mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hr.le _))
      (mul_nonneg hC₀ (Real.rpow_nonneg hr.le _))) hrow
  refine hmass.trans_eq ?_
  have hcancel : r ^ ((n : ℝ) / 2) * r ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hr, show (n : ℝ) / 2 + (-(n : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  change J * r ^ ((n : ℝ) / 2) * (D * r ^ (-(n : ℝ) / 2) * (C₀ * r ^ (2 * alpha n))) = _
  calc
    _ = J * D * C₀ * (r ^ ((n : ℝ) / 2) * r ^ (-(n : ℝ) / 2)) * r ^ (2 * alpha n) := by ring
    _ = _ := by rw [hcancel, mul_one]

end LocalCalderon.Thm21.GB
