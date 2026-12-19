module

public import Proof.LocalCalderon.CollarD1CoreChartThm
import Mathlib

/-! # D1 core: quantitative interface and chart estimates -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

/-- Quadratic bound for the defining function of the interface. -/
theorem rho_quad {n : ℕ} (I : Interface n) (vert : Fin n) (a : ℝ)
    (htan : ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v vert) :
    ∃ rρ > (0 : ℝ), ∃ Cρ > (0 : ℝ), Metric.closedBall (0 : E n) rρ ⊆ I.U ∧
      ∀ z : E n, ‖z‖ ≤ rρ → |I.ρ z - a * z vert| ≤ Cρ * ‖z‖ ^ 2 := by
  let pr : E n →L[ℝ] ℝ := EuclideanSpace.proj vert
  let R : E n → ℝ := fun z => I.ρ z - a * pr z
  have hR : ContDiff ℝ ∞ R := I.smooth.sub (contDiff_const.mul pr.contDiff)
  have hfR : ∀ z, fderiv ℝ R z = fderiv ℝ I.ρ z - a • pr := by
    intro z
    have h1 : DifferentiableAt ℝ I.ρ z := (I.smooth.differentiable (by simp)) z
    have h2 : HasFDerivAt (fun z => a * pr z) (a • pr) z := (pr.hasFDerivAt).const_mul a
    exact (h1.hasFDerivAt.sub h2).fderiv
  have hR0 : R 0 = 0 := by simp [R, I.at_zero]
  have hdR0 : fderiv ℝ R 0 = 0 := by
    rw [hfR]; ext v; simp [pr, htan v]
  have hc1 : ContDiffAt ℝ 1 (fderiv ℝ R) 0 :=
    (hR.contDiffAt.fderiv_right (m := 1) (by norm_cast))
  obtain ⟨L, t, ht, hL⟩ := hc1.exists_lipschitzOnWith
  obtain ⟨r1, hr1, hb1⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨r2, hr2, hb2⟩ := Metric.isOpen_iff.mp I.U.isOpen 0 I.zero_mem
  refine ⟨min (r1 / 2) (r2 / 2), by positivity, (L : ℝ) + 1, by positivity, ?_, ?_⟩
  · intro z hz
    apply hb2
    rw [Metric.mem_ball, dist_zero_right]
    have := mem_closedBall_zero_iff.mp hz
    have := min_le_right (r1 / 2) (r2 / 2)
    linarith
  · intro z hz
    have hzr : ‖z‖ ≤ r1 / 2 := hz.trans (min_le_left _ _)
    have hbound : ∀ w ∈ Metric.closedBall (0 : E n) ‖z‖, ‖fderiv ℝ R w‖ ≤ ((L : ℝ) + 1) * ‖z‖ := by
      intro w hw
      have hwn : ‖w‖ ≤ ‖z‖ := mem_closedBall_zero_iff.mp hw
      have hw1 : w ∈ t := hb1 (by
        rw [Metric.mem_ball, dist_zero_right]; linarith)
      have h0 : (0 : E n) ∈ t := hb1 (by rw [Metric.mem_ball]; simpa using hr1)
      have := hL.dist_le_mul w hw1 0 h0
      rw [dist_eq_norm, dist_eq_norm, sub_zero, hdR0, sub_zero] at this
      calc ‖fderiv ℝ R w‖ ≤ L * ‖w‖ := this
        _ ≤ ((L : ℝ) + 1) * ‖z‖ := by
          have := L.2
          nlinarith [norm_nonneg w, norm_nonneg z]
    have hdiff : ∀ w ∈ Metric.closedBall (0 : E n) ‖z‖, DifferentiableAt ℝ R w :=
      fun w _ => (hR.differentiable (by simp)) w
    have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_closedBall _ _)
      (Metric.mem_closedBall_self (norm_nonneg z)) (show z ∈ Metric.closedBall (0 : E n) ‖z‖ by simp)
    rw [hR0, sub_zero, sub_zero] at this
    have e : I.ρ z - a * z vert = R z := rfl
    rw [e, ← Real.norm_eq_abs]
    calc ‖R z‖ ≤ _ := this
      _ = ((L : ℝ) + 1) * ‖z‖ ^ 2 := by ring

theorem abs_vert_le {n : ℕ} (v : E n) (vert : Fin n) : |v vert| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v vert
  simpa using this

theorem norm_axis {n : ℕ} (vert : Fin n) : ‖(axis vert : E n)‖ = 1 := by
  simp [axis]

theorem norm_tangential_le {n : ℕ} (vert : Fin n) (y : E n) :
    ‖collarTangential vert y‖ ≤ ‖y‖ := by
  have h1 : ‖collarTangential vert y‖ ^ 2 + (y vert) ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have : ∀ i, (collarTangential vert y i) ^ 2 = y i ^ 2 - (if i = vert then y i ^ 2 else 0) := by
      intro i; by_cases h : i = vert
      · subst h; simp [collarTangential, axis]
      · simp [collarTangential, axis, Pi.single_apply, h]
    simp [this, Finset.sum_sub_distrib]
  have : ‖collarTangential vert y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg (y vert)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

section est
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l : ℝ}

theorem ChartSpec.Ψ_zero (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ}
    (hl : lam ∈ Ioo (-l) l) : Ψ (0, lam) = 0 := by
  rw [cs.surface 0 (Metric.mem_ball_self cs.r₁_pos) lam hl (by simp)]
  simp [collarSurface, collarTangential]

theorem ChartSpec.norm_Ψ_le (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ}
    (hl : lam ∈ Ioo (-l) l) {y : E n} (hy : y ∈ Metric.ball (0 : E n) r₁) :
    ‖Ψ (y, lam)‖ ≤ 3 / 2 * ‖y‖ := by
  have h := cs.lip y hy 0 (Metric.mem_ball_self cs.r₁_pos) lam hl
  rw [cs.Ψ_zero hl] at h
  simp only [sub_zero] at h
  have := norm_sub_le (Ψ (y, lam) - y) 0
  calc ‖Ψ (y, lam)‖ = ‖(Ψ (y, lam) - y) + y‖ := by rw [sub_add_cancel]
    _ ≤ ‖Ψ (y, lam) - y‖ + ‖y‖ := norm_add_le _ _
    _ ≤ 3 / 2 * ‖y‖ := by linarith

theorem ChartSpec.vert_Ψ_le (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ}
    (hl : lam ∈ Ioo (-l) l) {y : E n} (hy : y ∈ Metric.ball (0 : E n) r₁)
    (hy' : collarTangential vert y ∈ Metric.ball (0 : E n) r₁) :
    Ψ (y, lam) vert ≤ -δ * ‖collarTangential vert y‖ ^ 2 + y vert + 1 / 2 * |y vert| := by
  have h := cs.lip y hy _ hy' lam hl
  have hs := cs.surface _ hy' lam hl (by simp [collarTangential, axis])
  have hyy : y - collarTangential vert y = y vert • (axis vert : E n) := by
    simp [collarTangential]
  rw [hyy, norm_smul, norm_axis, mul_one, Real.norm_eq_abs] at h
  have hv := abs_vert_le (Ψ (y, lam) - Ψ (collarTangential vert y, lam) - y vert • axis vert) vert
  have hv' := hv.trans h
  have hexp : Ψ (collarTangential vert y, lam) vert = -δ * ‖collarTangential vert y‖ ^ 2 := by
    rw [hs]
    have : collarTangential vert (collarTangential vert y) = collarTangential vert y := by
      ext i; by_cases hi : i = vert <;> simp [collarTangential, axis, Pi.single_apply, hi]
    simp [collarSurface, this, collarTangential, axis, Pi.single_apply]
  have hcomp : (Ψ (y, lam) - Ψ (collarTangential vert y, lam) - y vert • (axis vert : E n)) vert =
      Ψ (y, lam) vert - Ψ (collarTangential vert y, lam) vert - y vert := by
    simp [axis, Pi.single_apply]
  rw [hcomp, hexp] at hv'
  have := (abs_le.mp hv').2
  linarith

end est

section boxes
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l : ℝ}

/-- Closed boxes in chart coordinates. -/
def bc (vert : Fin n) (R T : ℝ) : Set (E n) :=
  {y | ‖collarTangential vert y‖ ≤ R ∧ |y vert| ≤ T}

/-- Open boxes in chart coordinates. -/
def bo (vert : Fin n) (R T : ℝ) : Set (E n) :=
  {y | ‖collarTangential vert y‖ < R ∧ |y vert| < T}

theorem norm_le_box (vert : Fin n) (y : E n) : ‖y‖ ≤ ‖collarTangential vert y‖ + |y vert| := by
  have : y = collarTangential vert y + y vert • (axis vert : E n) := by
    simp [collarTangential]
  calc ‖y‖ = ‖collarTangential vert y + y vert • (axis vert : E n)‖ := by rw [← this]
    _ ≤ ‖collarTangential vert y‖ + ‖y vert • (axis vert : E n)‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, norm_axis, mul_one, Real.norm_eq_abs]

theorem isCompact_bc (vert : Fin n) (R T : ℝ) : IsCompact (bc vert R T) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : Continuous fun y : E n => ‖collarTangential vert y‖ :=
      (collarTangential_smooth vert).continuous.norm
    have h2 : Continuous fun y : E n => |y vert| := (EuclideanSpace.proj vert).continuous.abs
    exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : E n)) (r := R + T)).subset ?_
    intro y hy
    rw [mem_closedBall_zero_iff]
    exact (norm_le_box vert y).trans (add_le_add hy.1 hy.2)

theorem convex_bo (vert : Fin n) (R T : ℝ) : Convex ℝ (bo vert R T) := by
  have h1 : Convex ℝ ((collarTangentialCLM vert : E n →ₗ[ℝ] E n) ⁻¹' Metric.ball 0 R) :=
    (convex_ball _ _).linear_preimage _
  have h2 : Convex ℝ (((EuclideanSpace.proj vert : E n →L[ℝ] ℝ) : E n →ₗ[ℝ] ℝ) ⁻¹'
      Ioo (-T) T) := (convex_Ioo _ _).linear_preimage _
  convert h1.inter h2 using 1
  ext y
  simp [bo, abs_lt, and_comm]

theorem zero_mem_bo (vert : Fin n) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) : (0 : E n) ∈ bo vert R T := by
  simp [bo, collarTangential, hR, hT]

theorem bc_sub_ball {R T : ℝ} (h : R + T < r₁) : bc vert R T ⊆ Metric.ball (0 : E n) r₁ := by
  intro y hy
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_lt ((norm_le_box vert y).trans (add_le_add hy.1 hy.2)) h

theorem bo_sub_bc {R T : ℝ} : bo vert R T ⊆ bc vert R T := fun y hy => ⟨hy.1.le, hy.2.le⟩

theorem ChartSpec.image_box (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ}
    (hl : lam ∈ Ioo (-l) l) {ρ₀ : ℝ} (hρ : ρ₀ ≤ r) {B : Set (E n)}
    (hB : B ⊆ Metric.ball (0 : E n) r₁) (hB' : ∀ y ∈ B, 3 / 2 * ‖y‖ < ρ₀) :
    {x | x ∈ Metric.ball (0 : E n) ρ₀ ∧ Φ (x, lam) ∈ B} = (fun y => Ψ (y, lam)) '' B := by
  ext x
  constructor
  · rintro ⟨hx, hxB⟩
    obtain ⟨-, hΨ⟩ := cs.right_inv x (Metric.ball_subset_ball hρ hx) lam hl
    exact ⟨_, hxB, hΨ⟩
  · rintro ⟨y, hy, rfl⟩
    have hn := cs.norm_Ψ_le hl (hB hy)
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hn (hB' y hy)
    · rw [cs.left_inv y (hB hy) lam hl]; exact hy

end boxes

end LocalCalderon.Thm21.Geom.Construct
