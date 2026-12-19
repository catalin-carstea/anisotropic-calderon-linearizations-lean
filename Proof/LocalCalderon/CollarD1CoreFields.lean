module

public import Proof.LocalCalderon.CollarD1CoreGeom
import Mathlib

/-! # D1 core: the topological fields of the core built on the chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

/-- The sublevel region `{x ∈ B(0, ρ₀) | Φ(x, lam) ∈ bc R T}`. -/
def SS {n : ℕ} (Φ : E n × ℝ → E n) (vert : Fin n) (lam ρ₀ R T : ℝ) : Set (E n) :=
  {x | x ∈ Metric.ball (0 : E n) ρ₀ ∧ Φ (x, lam) ∈ bc vert R T}

section fields
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l : ℝ} {rρ Cρ a ρ₀ R₀ t₀ lam₁ : ℝ}

theorem lam_mem (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁) {lam : ℝ} (hl : lam ∈ Ioo 0 lam₁)
    (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) : lam ∈ Ioo (-l) l :=
  ⟨by linarith [hl.1, cs.l_pos], by linarith [hl.2, nh.lam₁_lt_l]⟩

theorem phi_slice_cont (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ}
    (hl : lam ∈ Ioo (-l) l) {ρ₀ : ℝ} (hρ : ρ₀ ≤ r) :
    ContinuousOn (fun x => Φ (x, lam)) (Metric.ball (0 : E n) ρ₀) := by
  refine cs.Φ_smooth.continuousOn.comp (by fun_prop : Continuous fun x : E n => (x, lam)).continuousOn
    fun x hx => ⟨Metric.ball_subset_ball hρ hx, hl⟩

theorem psi_slice_cont (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ}
    (hl : lam ∈ Ioo (-l) l) {r' : ℝ} (hr' : r' ≤ r₁) :
    ContinuousOn (fun y => Ψ (y, lam)) (Metric.ball (0 : E n) r') := by
  refine cs.Ψ_smooth.continuousOn.comp (by fun_prop : Continuous fun y : E n => (y, lam)).continuousOn
    fun x hx => ⟨Metric.ball_subset_ball hr' hx, hl⟩

theorem SS_eq (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁) {lam : ℝ} (hl : lam ∈ Ioo 0 lam₁) {R T : ℝ}
    (hRT : R + T < r₁) (hRT' : 3 / 2 * (R + T) < ρ₀) :
    SS Φ vert lam ρ₀ R T = (fun y => Ψ (y, lam)) '' bc vert R T := by
  refine cs.image_box (lam_mem nh hl cs) nh.ρ₀_lt_r.le (bc_sub_ball hRT) fun y hy => ?_
  have := (norm_le_box vert y).trans (add_le_add hy.1 hy.2)
  linarith

theorem SS_compact (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁) {lam : ℝ} (hl : lam ∈ Ioo 0 lam₁) {R T : ℝ}
    (hRT : R + T < r₁) (hRT' : 3 / 2 * (R + T) < ρ₀) :
    IsCompact (SS Φ vert lam ρ₀ R T) := by
  rw [SS_eq cs nh hl hRT hRT']
  exact (isCompact_bc vert R T).image_of_continuousOn
    ((psi_slice_cont cs (lam_mem nh hl cs) le_rfl).mono (bc_sub_ball hRT))

theorem isOpen_bo (vert : Fin n) (R T : ℝ) : IsOpen (bo vert R T) := by
  have h1 : Continuous fun y : E n => ‖collarTangential vert y‖ :=
    (collarTangential_smooth vert).continuous.norm
  have h2 : Continuous fun y : E n => |y vert| := (EuclideanSpace.proj vert).continuous.abs
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem isOpen_SO (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l)
    (nh : NumHyp r r₁ l rρ Cρ a δ ρ₀ R₀ t₀ lam₁) {lam : ℝ} (hl : lam ∈ Ioo 0 lam₁) (R T : ℝ) :
    IsOpen {x | x ∈ Metric.ball (0 : E n) ρ₀ ∧ Φ (x, lam) ∈ bo vert R T} :=
  (phi_slice_cont cs (lam_mem nh hl cs) nh.ρ₀_lt_r.le).isOpen_inter_preimage Metric.isOpen_ball
    (isOpen_bo vert R T)

theorem Φ_zero (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ} (hl : lam ∈ Ioo (-l) l) :
    Φ (0, lam) = 0 := by
  have := cs.left_inv 0 (Metric.mem_ball_self cs.r₁_pos) lam hl
  rwa [cs.Ψ_zero hl] at this

end fields

theorem exists_bump_box {n : ℕ} (vert : Fin n) {R1 R2 T1 T2 : ℝ} (hR : 0 < R1) (hRR : R1 < R2)
    (hT : 0 < T1) (hTT : T1 < T2) :
    ∃ F : E n → ℝ, ContDiff ℝ ∞ F ∧ (∀ y, F y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ bc vert R1 T1, F y = 1) ∧ (∀ y, y ∉ bc vert R2 T2 → F y = 0) := by
  let b1 : ContDiffBump (0 : E n) := ⟨R1, R2, hR, hRR⟩
  let b2 : ContDiffBump (0 : ℝ) := ⟨T1, T2, hT, hTT⟩
  refine ⟨fun y => b1 (collarTangential vert y) * b2 (y vert), ?_, fun y => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (b1.contDiff.comp (collarTangential_smooth vert)).mul
      (b2.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) vert).contDiff)
  · exact mul_nonneg b1.nonneg b2.nonneg
  · exact mul_le_one₀ b1.le_one b2.nonneg b2.le_one
  · intro y hy
    have h1 : b1 (collarTangential vert y) = 1 :=
      b1.one_of_mem_closedBall (by simpa using hy.1)
    have h2 : b2 (y vert) = 1 := b2.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy.2)
    simp [h1, h2]
  · intro y hy
    have : R2 ≤ dist (collarTangential vert y) 0 ∨ T2 ≤ dist (y vert) 0 := by
      by_contra h
      push_neg at h
      exact hy ⟨by simpa using h.1.le, by simpa [Real.dist_eq] using h.2.le⟩
    rcases this with h | h
    · simp [b1.zero_of_le_dist h]
    · simp [b2.zero_of_le_dist h]

theorem lip_of_bound {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E n → F)
    {ρ₀ K1 : ℝ} (hf : ContDiffOn ℝ ∞ f (Metric.ball (0 : E n) ρ₀))
    (hb : ∀ x ∈ Metric.ball (0 : E n) ρ₀, ‖iteratedFDeriv ℝ 1 f x‖ ≤ K1) :
    ∀ x ∈ Metric.ball (0 : E n) ρ₀, ∀ x' ∈ Metric.ball (0 : E n) ρ₀,
      ‖f x - f x'‖ ≤ K1 * ‖x - x'‖ := by
  intro x hx x' hx'
  have hd : ∀ z ∈ Metric.ball (0 : E n) ρ₀, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hbd : ∀ z ∈ Metric.ball (0 : E n) ρ₀, ‖fderiv ℝ f z‖ ≤ K1 := fun z hz => by
    rw [← norm_iteratedFDeriv_one]; exact hb z hz
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hd hbd (convex_ball _ _) hx' hx

open Classical in
/-- The cutoff, extended by zero. -/
def chiF {n : ℕ} (F : E n → ℝ) (Φ : E n × ℝ → E n) (lam ρ₀ : ℝ) : E n → ℝ :=
  fun x => if x ∈ Metric.ball (0 : E n) ρ₀ then F (Φ (x, lam)) else 0

section chi
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ c : ℝ} {vert : Fin n}
  {Ψ Φ : E n × ℝ → E n} {r r₁ l : ℝ}

theorem phi_slice_smooth (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ}
    (hl : lam ∈ Ioo (-l) l) {ρ₀ : ℝ} (hρ : ρ₀ ≤ r) :
    ContDiffOn ℝ ∞ (fun x => Φ (x, lam)) (Metric.ball (0 : E n) ρ₀) :=
  cs.Φ_smooth.comp (by fun_prop : ContDiff ℝ ∞ fun x : E n => (x, lam)).contDiffOn
    fun x hx => ⟨Metric.ball_subset_ball hρ hx, hl⟩

theorem chiF_smooth (cs : ChartSpec I g ε δ c vert Ψ Φ r r₁ l) {lam : ℝ}
    (hl : lam ∈ Ioo (-l) l) {ρ₀ : ℝ} (hρ : ρ₀ ≤ r) {F : E n → ℝ} (hF : ContDiff ℝ ∞ F)
    {R2 T2 : ℝ} (hF4 : ∀ y, y ∉ bc vert R2 T2 → F y = 0)
    (hcomp : IsCompact (SS Φ vert lam ρ₀ R2 T2)) : ContDiff ℝ ∞ (chiF F Φ lam ρ₀) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Metric.ball (0 : E n) ρ₀
  · have h1 : ContDiffAt ℝ ∞ (fun z => F (Φ (z, lam))) x :=
      hF.contDiffAt.comp x ((phi_slice_smooth cs hl hρ).contDiffAt (Metric.isOpen_ball.mem_nhds hx))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    simp [chiF, hz]
  · have hxS : x ∉ SS Φ vert lam ρ₀ R2 T2 := fun h => hx h.1
    have : (SS Φ vert lam ρ₀ R2 T2)ᶜ ∈ 𝓝 x := hcomp.isClosed.isOpen_compl.mem_nhds hxS
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [this] with z hz
    by_cases hzb : z ∈ Metric.ball (0 : E n) ρ₀
    · have : Φ (z, lam) ∉ bc vert R2 T2 := fun h => hz ⟨hzb, h⟩
      simp [chiF, hzb, hF4 _ this]
    · simp [chiF, hzb]

theorem chiF_eq_zero {lam ρ₀ : ℝ} {F : E n → ℝ} {R2 T2 : ℝ}
    (hF4 : ∀ y, y ∉ bc vert R2 T2 → F y = 0) {x : E n}
    (hx : x ∉ SS Φ vert lam ρ₀ R2 T2) : chiF F Φ lam ρ₀ x = 0 := by
  by_cases hzb : x ∈ Metric.ball (0 : E n) ρ₀
  · have : Φ (x, lam) ∉ bc vert R2 T2 := fun h => hx ⟨hzb, h⟩
    simp [chiF, hzb, hF4 _ this]
  · simp [chiF, hzb]

theorem chiF_tsupport {lam ρ₀ : ℝ} {F : E n → ℝ} {R2 T2 : ℝ}
    (hF4 : ∀ y, y ∉ bc vert R2 T2 → F y = 0)
    (hcomp : IsCompact (SS Φ vert lam ρ₀ R2 T2)) :
    tsupport (chiF F Φ lam ρ₀) ⊆ SS Φ vert lam ρ₀ R2 T2 := by
  apply closure_minimal _ hcomp.isClosed
  intro x hx
  by_contra h
  exact hx (chiF_eq_zero hF4 h)

theorem chiF_one {lam ρ₀ : ℝ} {F : E n → ℝ} {R1 T1 : ℝ}
    (hF3 : ∀ y ∈ bc vert R1 T1, F y = 1) {x : E n}
    (hx : x ∈ SS Φ vert lam ρ₀ R1 T1) : chiF F Φ lam ρ₀ x = 1 := by
  simp [chiF, hx.1, hF3 _ hx.2]

theorem chiF_range {lam ρ₀ : ℝ} {F : E n → ℝ} (hF2 : ∀ y, F y ∈ Icc (0 : ℝ) 1) (x : E n) :
    chiF F Φ lam ρ₀ x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ Metric.ball (0 : E n) ρ₀
  · simpa [chiF, hx] using hF2 _
  · simp [chiF, hx]

end chi

end LocalCalderon.Thm21.Geom.Construct
