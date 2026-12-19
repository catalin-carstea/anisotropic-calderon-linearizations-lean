module

public import Proof.LocalCalderon.CollarD1CoreUnif
import Mathlib

/-! # D1 core: the geometric inclusions for the collar built on the chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

/-- Numerical relations between the radii of the construction. -/
structure NumHyp (r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁ : ℝ) : Prop where
  ρ₀_pos : 0 < ρ₀
  ρ₀_lt_r : ρ₀ < r
  ρ₀_le_rρ : ρ₀ ≤ rρ
  R₀_pos : 0 < R₀
  R₀_le : R₀ ≤ ρ₀ / 8
  R₀_le₁ : R₀ ≤ r₁ / 4
  t₀_pos : 0 < t₀
  t₀_le : t₀ ≤ R₀ / 3
  t₀_le' : t₀ ≤ δ * R₀ ^ 2 / 36
  t₀_small : t₀ ≤ 1 / 128
  lam₁_pos : 0 < lam₁
  lam₁_lt_l : lam₁ < l
  lam₁_le : lam₁ ≤ 1
  lam₁_a : 72 * Cρ * lam₁ ≤ a * δ
  lam₁_b : 12 * Cρ * lam₁ * R₀ ^ 2 ≤ a * t₀
  Cρ_pos : 0 < Cρ
  a_pos : 0 < a
  δ_pos : 0 < δ

section geom
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l : ℝ} {rρ Cρ a ρ₀ R₀ t₀ lam₁ : ℝ}

theorem lamx_mem_W (hU : Metric.closedBall (0 : E n) rρ ⊆ I.U) (hCa : 0 ≤ Cρ)
    (hq : ∀ z : E n, ‖z‖ ≤ rρ → |I.ρ z - a * z vert| ≤ Cρ * ‖z‖ ^ 2) {x : E n} {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hx : ‖x‖ ≤ rρ)
    (hneg : a * x vert + Cρ * lam * ‖x‖ ^ 2 < 0) : lam • x ∈ I.W := by
  have hn : ‖lam • x‖ ≤ rρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
    nlinarith [norm_nonneg x]
  refine ⟨hU (mem_closedBall_zero_iff.mpr hn), ?_⟩
  have h := (abs_le.mp (hq _ hn)).2
  have e1 : (lam • x) vert = lam * x vert := by simp
  have e2 : ‖lam • x‖ ^ 2 = lam ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam]; ring
  rw [e1, e2] at h
  nlinarith [mul_pos hlam (neg_pos.mpr hneg)]

end geom

section geom2
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l : ℝ} {rρ Cρ a ρ₀ R₀ t₀ lam₁ : ℝ}

theorem outer_y (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁)
    (hU : Metric.closedBall (0 : E n) rρ ⊆ I.U)
    (hq : ∀ z : E n, ‖z‖ ≤ rρ → |I.ρ z - a * z vert| ≤ Cρ * ‖z‖ ^ 2) {lam : ℝ}
    (hl : lam ∈ Ioo 0 lam₁) {y : E n} (hy : y ∈ bc vert R₀ (3 * t₀))
    (hnot : y ∉ bc vert (R₀ / 2) (3 * t₀ / 2)) (ht : y vert ≤ 3 * t₀ / 2) :
    lam • Ψ (y, lam) ∈ I.W := by
  have hl' : lam ∈ Ioo (-l) l := ⟨by linarith [hl.1, nh.lam₁_pos, nh.lam₁_lt_l, cs.l_pos],
    by linarith [hl.2, nh.lam₁_lt_l]⟩
  have hR := nh.R₀_pos; have ht0 := nh.t₀_pos
  have hyb : y ∈ Metric.ball (0 : E n) r₁ := bc_sub_ball (R := R₀) (T := 3 * t₀)
    (by linarith [nh.R₀_le₁, nh.t₀_le, nh.t₀_pos, nh.R₀_pos]) hy
  have hyt : collarTangential vert y ∈ Metric.ball (0 : E n) r₁ := by
    rw [mem_ball_zero_iff]; linarith [hy.1, nh.R₀_le₁]
  have hvx := cs.vert_Ψ_le hl' hyb hyt
  have hyn : ‖y‖ ≤ 2 * R₀ := by
    have := (norm_le_box vert y).trans (add_le_add hy.1 hy.2)
    linarith [nh.t₀_le]
  have hxn : ‖Ψ (y, lam)‖ ≤ 3 * R₀ := by
    have := cs.norm_Ψ_le hl' hyb
    linarith
  have hxn2 : ‖Ψ (y, lam)‖ ^ 2 ≤ 9 * R₀ ^ 2 := by nlinarith [norm_nonneg (Ψ (y, lam))]
  have hxr : ‖Ψ (y, lam)‖ ≤ rρ := by linarith [nh.R₀_le, nh.ρ₀_le_rρ]
  have hCl : Cρ * lam * ‖Ψ (y, lam)‖ ^ 2 ≤ Cρ * lam * (9 * R₀ ^ 2) :=
    mul_le_mul_of_nonneg_left hxn2 (mul_nonneg nh.Cρ_pos.le hl.1.le)
  have hCl' : Cρ * lam * (9 * R₀ ^ 2) < Cρ * lam₁ * (9 * R₀ ^ 2) := by
    have : Cρ * lam < Cρ * lam₁ := mul_lt_mul_of_pos_left hl.2 nh.Cρ_pos
    exact mul_lt_mul_of_pos_right this (by positivity)
  refine lamx_mem_W hU nh.Cρ_pos.le hq hl.1 (hl.2.le.trans nh.lam₁_le) hxr ?_
  by_cases hc : ‖collarTangential vert y‖ ≤ R₀ / 2
  · -- below the collar
    have hyv : y vert < -(3 * t₀ / 2) := by
      by_contra hcon
      apply hnot
      refine ⟨hc, ?_⟩
      rw [abs_le]; constructor <;> linarith
    have h1 : Ψ (y, lam) vert ≤ y vert / 2 := by
      have : |y vert| = -y vert := abs_of_neg (by linarith)
      rw [this] at hvx
      nlinarith [sq_nonneg ‖collarTangential vert y‖, nh.δ_pos]
    have h2 : a * Ψ (y, lam) vert ≤ a * (y vert / 2) := mul_le_mul_of_nonneg_left h1 nh.a_pos.le
    have h3 : Cρ * lam₁ * (9 * R₀ ^ 2) ≤ 3 / 4 * (a * t₀) := by nlinarith [nh.lam₁_b]
    nlinarith [nh.a_pos, mul_pos nh.a_pos ht0]
  · have hc' : R₀ / 2 < ‖collarTangential vert y‖ := not_le.mp hc
    have h1 : Ψ (y, lam) vert ≤ -(δ * R₀ ^ 2 / 8) := by
      have hsq : R₀ ^ 2 / 4 ≤ ‖collarTangential vert y‖ ^ 2 := by nlinarith
      have habs : |y vert| ≤ 3 * t₀ := hy.2
      have hy1 : y vert + 1 / 2 * |y vert| ≤ 3 / 2 * (3 * t₀) := by
        have := le_abs_self (y vert)
        nlinarith
      have hdd : δ * (R₀ ^ 2 / 4) ≤ δ * ‖collarTangential vert y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq nh.δ_pos.le
      have : 9 * t₀ / 2 ≤ δ * R₀ ^ 2 / 8 := by nlinarith [nh.t₀_le']
      nlinarith
    have h2 : a * Ψ (y, lam) vert ≤ a * (-(δ * R₀ ^ 2 / 8)) :=
      mul_le_mul_of_nonneg_left h1 nh.a_pos.le
    have h3 : Cρ * lam₁ * (9 * R₀ ^ 2) ≤ a * δ * R₀ ^ 2 / 8 := by nlinarith [nh.lam₁_a]
    nlinarith

end geom2

section geom3
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l : ℝ} {rρ Cρ a ρ₀ R₀ t₀ lam₁ : ℝ}

/-- The chart coordinate of the base point of the interior ball. -/
def yb (vert : Fin n) (t₀ : ℝ) : E n := (-(2 * t₀)) • (axis vert : E n)

theorem yb_mem (vert : Fin n) {t₀ : ℝ} (ht : 0 < t₀) :
    collarTangential vert (yb vert t₀) = 0 ∧ yb vert t₀ vert = -(2 * t₀) := by
  simp [yb, collarTangential, axis]

theorem ball_b (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁)
    (hU : Metric.closedBall (0 : E n) rρ ⊆ I.U)
    (hq : ∀ z : E n, ‖z‖ ≤ rρ → |I.ρ z - a * z vert| ≤ Cρ * ‖z‖ ^ 2) {lam : ℝ}
    (hl : lam ∈ Ioo 0 lam₁) {δ' : ℝ} (hδ' : δ' ≤ t₀ / 4) {x : E n}
    (hx : ‖x - Ψ (yb vert t₀, lam)‖ < 2 * δ') :
    x ∈ Metric.ball (0 : E n) ρ₀ ∧ lam • x ∈ I.W := by
  have hl' : lam ∈ Ioo (-l) l := ⟨by linarith [hl.1, nh.lam₁_pos, nh.lam₁_lt_l, cs.l_pos],
    by linarith [hl.2, nh.lam₁_lt_l]⟩
  have ht0 := nh.t₀_pos
  obtain ⟨hz, hv⟩ := yb_mem vert ht0
  have hyn : ‖yb vert t₀‖ = 2 * t₀ := by
    simp [yb, norm_smul, norm_axis]; positivity
  have hyb : yb vert t₀ ∈ Metric.ball (0 : E n) r₁ := by
    rw [mem_ball_zero_iff, hyn]; linarith [nh.R₀_le₁, nh.t₀_le, nh.R₀_pos]
  have hyt : collarTangential vert (yb vert t₀) ∈ Metric.ball (0 : E n) r₁ := by
    rw [hz]; simpa using cs.r₁_pos
  have hbn : ‖Ψ (yb vert t₀, lam)‖ ≤ 3 * t₀ := by
    have := cs.norm_Ψ_le hl' hyb; rw [hyn] at this; linarith
  have hbv : Ψ (yb vert t₀, lam) vert ≤ -t₀ := by
    have := cs.vert_Ψ_le hl' hyb hyt
    rw [hz, hv] at this
    have h2 : |(-(2 * t₀))| = 2 * t₀ := by rw [abs_neg, abs_of_pos (by linarith)]
    rw [h2] at this
    simp at this
    linarith
  have hxn : ‖x‖ ≤ 4 * t₀ := by
    have := norm_sub_le_norm_sub_add_norm_sub x (Ψ (yb vert t₀, lam)) 0
    simp at this
    linarith
  have hxv : x vert < -(t₀ / 2) := by
    have h1 : |(x - Ψ (yb vert t₀, lam)) vert| ≤ ‖x - Ψ (yb vert t₀, lam)‖ := abs_vert_le _ _
    have h2 := (abs_le.mp h1).2
    simp at h2
    linarith
  have hxr : ‖x‖ ≤ rρ := by linarith [nh.R₀_le, nh.t₀_le, nh.ρ₀_le_rρ]
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff]; linarith [nh.R₀_le, nh.t₀_le, nh.R₀_pos]
  · have hxn2 : ‖x‖ ^ 2 ≤ 16 * t₀ ^ 2 := by nlinarith [norm_nonneg x]
    have hCl : Cρ * lam * ‖x‖ ^ 2 ≤ Cρ * lam * (16 * t₀ ^ 2) :=
      mul_le_mul_of_nonneg_left hxn2 (mul_nonneg nh.Cρ_pos.le hl.1.le)
    have hCl' : Cρ * lam * (16 * t₀ ^ 2) < Cρ * lam₁ * (16 * t₀ ^ 2) := by
      have : Cρ * lam < Cρ * lam₁ := mul_lt_mul_of_pos_left hl.2 nh.Cρ_pos
      exact mul_lt_mul_of_pos_right this (by positivity)
    have h3 : Cρ * lam₁ * (16 * t₀ ^ 2) ≤ a * t₀ / 2 := by
      have h9 : 9 * t₀ ^ 2 ≤ R₀ ^ 2 := by nlinarith [nh.t₀_le]
      have : Cρ * lam₁ * (108 * t₀ ^ 2) ≤ a * t₀ := by
        have := mul_le_mul_of_nonneg_left h9 (mul_nonneg nh.Cρ_pos.le nh.lam₁_pos.le)
        nlinarith [nh.lam₁_b]
      nlinarith [mul_nonneg nh.Cρ_pos.le nh.lam₁_pos.le, sq_nonneg t₀]
    refine lamx_mem_W hU nh.Cρ_pos.le hq hl.1 (hl.2.le.trans nh.lam₁_le) hxr ?_
    nlinarith [mul_pos nh.a_pos ht0, mul_lt_mul_of_pos_left hxv nh.a_pos]

end geom3

end LocalCalderon.Thm21.Geom.Construct
