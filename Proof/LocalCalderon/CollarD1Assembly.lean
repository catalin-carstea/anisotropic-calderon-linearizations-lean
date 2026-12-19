module

public import Proof.LocalCalderon.CollarD1CoreEx
public import Proof.LocalCalderon.ENodeDefs
import Mathlib

/-! # D1 assembly: `collar_exists` from the core group and the uniform normal radius (G4).

Integrator-written, 2026-12-19, from the assembly in `design/collar/CollarD1Plan.lean`
(only change: `normal_radius` is a hypothesis `hNR : NormalRadiusStmt n` until G4 is proved). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace Construct

/-- (G4) Uniform normal radius: depends on `K, δ` only (statement of `normal_radius`). -/
def NormalRadiusStmt (n : ℕ) : Prop :=
  ∀ (K : ℕ → ℝ) (hK0 : 0 < K 0) (δ : ℝ) (hδ : 0 < δ),
    ∃ R₄ > (0 : ℝ), ∀ c : Core n, c.Bd K → c.Marg δ → ∀ R : ℝ, 0 < R → R ≤ R₄ →
      ∀ y ∈ c.Y, ∃ ex : E n → E n, NormalBall c.g c.Ω y ex (2 * R)

end Construct

open Construct in
/-- **D1** (TeX 764–834), assembled from the groups. -/
theorem collar_exists_std_of_normalRadius (hNR : NormalRadiusStmt n) (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n)
    (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (h0 : g₁ 0 = 1 ∧ g₂ 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩) :
    ∃ (ε t₀ R₀ R lam₀ : ℝ) (K : ℕ → ℝ), 0 < lam₀ ∧ ∀ lam ∈ Ioo (0 : ℝ) lam₀,
      ∃ C : Collar n, C.vert = ⟨n - 1, by omega⟩ ∧ C.ε = ε ∧ C.t₀ = t₀ ∧ C.R₀ = R₀ ∧
        C.R = R ∧ C.Bounded K ∧
        (∀ x ∈ C.Ω, lam • x ∈ I.U ∧ C.gm 0 x = g₁ (lam • x) ∧ C.gm 1 x = g₂ (lam • x)) ∧
        C.W = {x | x ∈ C.Ω ∧ lam • x ∈ I.W} ∧ C.StdFacts ∧
        (∀ y ∈ C.Yh, Metric.ball y (K 0)⁻¹ ⊆ C.Y₀) ∧ Convex ℝ (C.Ω : Set (E n)) := by
  obtain ⟨ρ₀, ε, t₀, R₀, lam₁, δ, K₁, hspec⟩ := core_exists_with_std hn I g₁ g₂ hg₁ hg₂ h0 htan
  obtain ⟨lam₂, hlam₂, hrays⟩ := rays_geodesic_fam hn I g₁ hg₁ h0.1 htan g₂ ρ₀ ε
  obtain ⟨hρ, hlam₁, hK₁, hδ, hfam⟩ := hspec
  obtain ⟨R₄, hR₄, hnorm⟩ := hNR K₁ hK₁ δ hδ
  obtain ⟨D, hD0, hD⟩ := depth_bound n K₁ hK₁
  have hε : 0 < ε := by
    obtain ⟨c, -, -, hcε, -⟩ := hfam (lam₁ / 2) ⟨by positivity, by linarith⟩
    rw [← hcε]; exact c.ε_pos
  set a : ℝ := (K₁ 0)⁻¹ * Real.exp (-2 * ε * K₁ 0) with ha_def
  have ha : 0 < a := by positivity
  set R : ℝ := min R₄ (δ * Real.sqrt a / 4) with hR_def
  have hRpos : 0 < R := lt_min hR₄ (by positivity)
  have hR4 : R ≤ R₄ := min_le_left _ _
  have hR5 : R ≤ δ * Real.sqrt a / 4 := min_le_right _ _
  set M : ℝ := max (1 / R) (max (Real.exp (ε * K₁ 0)) (max D (max 1 δ⁻¹))) with hM_def
  have hM1 : 1 / R ≤ M := le_max_left _ _
  have hM2 : Real.exp (ε * K₁ 0) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : D ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM4 : 1 ≤ M :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMδ : δ⁻¹ ≤ M :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨ε, t₀, R₀, R, min lam₁ lam₂, fun k => |K₁ k| + M, lt_min hlam₁ hlam₂, ?_⟩
  intro lam hlam
  have hl1 : lam ∈ Ioo (0 : ℝ) lam₁ := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
  have hl2 : lam ∈ Ioo (0 : ℝ) lam₂ := ⟨hlam.1, hlam.2.trans_le (min_le_right _ _)⟩
  obtain ⟨c, hof, hvert, hcε, hct, hcR₀, hBd, hMarg, hYconn, hYfront, hψ0, hnegW, hYmargin⟩ := hfam lam hl1
  have hBd' : c.Bd (fun k => |K₁ k| + M) :=
    hBd.mono hK₁ (fun k => by show K₁ k ≤ |K₁ k| + M; linarith [le_abs_self (K₁ k)])
  have hΩ : (c.Ω : Set (E n)) ⊆ Metric.ball 0 (K₁ 0) := hBd.2.2.2.2.2.1
  -- Euclidean consequence of a short `g`-distance
  have hdist : ∀ y x, cedist c.g c.Ω y x < ENNReal.ofReal (2 * R) → dist y x < δ / 2 := by
    intro y x hyx
    have h1 := cedist_lt_dist (g := c.g) (Ω := (c.Ω : Set (E n))) ha c.g_continuousOn
      (fun x hx v => by rw [ha_def, ← hcε]; exact c.g_elliptic hBd hK₁ x hx v) hyx
    refine h1.trans_le ?_
    rw [div_le_iff₀ (Real.sqrt_pos.mpr ha)]
    nlinarith [Real.sqrt_pos.mpr ha]
  have hnc : ∃ Kc, IsCompact Kc ∧ Kc ⊆ (c.Ωc : Set (E n)) ∧ ∀ y ∈ c.Y, ∀ x,
      cedist c.g c.Ω y x < ENNReal.ofReal (2 * R) → x ∈ Kc ∧ |c.ψ x - c.t₀| < 1 / 16 := by
    refine ⟨Metric.cthickening (δ / 2) c.Y, c.Y_compact.cthickening, ?_, ?_⟩
    · exact (Metric.cthickening_subset_thickening' hδ (by linarith) _).trans hMarg.1
    · intro y hy x hyx
      have hx : x ∈ Metric.thickening (δ / 2) c.Y :=
        Metric.mem_thickening_iff.mpr ⟨y, hy, by rw [dist_comm]; exact hdist y x hyx⟩
      exact ⟨Metric.thickening_subset_cthickening _ _ hx,
        hMarg.2.1 x (Metric.thickening_mono (by linarith) _ hx)⟩
  have hY₀Y : c.Y₀ ⊆ c.Y := fun y hy =>
    interior_subset (c.Y₀_sub (subset_closure hy))
  have hno : ∀ y ∈ c.Y₀, ∀ x, cedist c.g c.Ω y x < ENNReal.ofReal (2 * R) → c.χ x = 1 := by
    intro y hy x hyx
    exact hMarg.2.2.1 x (Metric.mem_thickening_iff.mpr ⟨y, hy, by
      rw [dist_comm]; exact (hdist y x hyx).trans (by linarith)⟩)
  have hnw : ∃ b : E n, ∃ ρb > (0 : ℝ), Metric.ball b ρb ⊆ c.Y₀ ∩ c.W ∧
      ∀ y ∈ Metric.ball b ρb, ∀ x,
        cedist c.g c.Ω y x < ENNReal.ofReal (2 * R) → x ∈ c.W := by
    obtain ⟨b, ρb, hρb, hsub, hthick⟩ := hMarg.2.2.2
    refine ⟨b, ρb, hρb, hsub, fun y hy x hyx => hthick (Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩)⟩
    rw [dist_comm]; exact (hdist y x hyx).trans (by linarith)
  choose! ex hex using fun y (hy : y ∈ c.Y) => hnorm c hBd hMarg R hRpos hR4 y hy
  have hc₀ : 0 < Real.exp (-(ε * K₁ 0)) := Real.exp_pos _
  have hrays' : ∀ y ∈ c.Y, y ∉ c.W → ∀ v : E n, gIn c.g y v v = 1 →
      ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ < 2 * R → ex y (τ₁ • v) ∈ c.W →
        ex y (τ₂ • v) ∈ c.W := fun y hy hyW v hv τ₁ τ₂ h1 h12 h2 =>
    hrays lam hl2 c hof hvert hcε R hRpos y hy hyW (ex y) (hex y hy) v hv τ₁ τ₂ h1 h12 h2
  have hdepth : ∀ y ∈ c.Y, sdist (c.gm 0) c.Ω c.W y ≤ D := fun y hy =>
    hD c hBd (by rw [hof.1]; exact convex_ball _ _) y (c.Ωc_sub (c.Y_def ▸ hy).1)
  have hcomp : ∀ y ∈ c.Y, ∀ x, cedist c.g c.Ω y x ≤ ENNReal.ofReal (2 * R) →
      ENNReal.ofReal (Real.exp (-(ε * K₁ 0))) * cedist c.g c.Ω y x ≤ cedist (c.gm 0) c.Ω y x := by
    intro y hy x _
    have := compare_exists c hΩ y x
    rwa [hcε] at this
  have hK'0 : Real.exp (ε * K₁ 0) ≤ |K₁ 0| + M := by linarith [abs_nonneg (K₁ 0)]
  have h1 : (|K₁ 0| + M)⁻¹ ≤ Real.exp (-(ε * K₁ 0)) := by
    rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hK'0
  have h2 : D ≤ |K₁ 0| + M := by linarith [abs_nonneg (K₁ 0)]
  have h3 : (|K₁ 0| + M)⁻¹ ≤ R := by
    have h : R⁻¹ ≤ |K₁ 0| + M := by
      have := hM1; rw [one_div] at this; linarith [abs_nonneg (K₁ 0)]
    calc (|K₁ 0| + M)⁻¹ ≤ (R⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hRpos) h
      _ = R := inv_inv R
  have hmargin : (|K₁ 0| + M)⁻¹ ≤ δ := by
    have h : δ⁻¹ ≤ |K₁ 0| + M := by linarith [abs_nonneg (K₁ 0)]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) h
  exact ⟨c.toCollar R (Real.exp (-(ε * K₁ 0))) D ex hRpos hc₀ hnc hno hnw
    (fun y hy => hex y hy) hrays' hdepth hcomp, hvert, hcε, hct, hcR₀, rfl,
    c.toCollar_bounded hBd' R _ D ex hRpos hc₀ hnc hno hnw (fun y hy => hex y hy) hrays' hdepth
      hcomp h1 h2 h3, hof.2.1, hof.2.2,
    ⟨hYconn, hYfront, hψ0, hnegW⟩,
    fun y hy => (Metric.ball_subset_ball hmargin).trans (hYmargin y hy),
    by change Convex ℝ (c.Ω : Set (E n)); rw [hof.1]; exact convex_ball _ _⟩

open Construct in
/-- D1 with the original collar interface. -/
theorem collar_exists_of_normalRadius (hNR : NormalRadiusStmt n) (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n)
    (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (h0 : g₁ 0 = 1 ∧ g₂ 0 = 1)
    (htan : ∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩) :
    ∃ (ε t₀ R₀ R lam₀ : ℝ) (K : ℕ → ℝ), 0 < lam₀ ∧ ∀ lam ∈ Ioo (0 : ℝ) lam₀,
      ∃ C : Collar n, C.vert = ⟨n - 1, by omega⟩ ∧ C.ε = ε ∧ C.t₀ = t₀ ∧ C.R₀ = R₀ ∧
        C.R = R ∧ C.Bounded K ∧
        (∀ x ∈ C.Ω, lam • x ∈ I.U ∧ C.gm 0 x = g₁ (lam • x) ∧ C.gm 1 x = g₂ (lam • x)) ∧
        C.W = {x | x ∈ C.Ω ∧ lam • x ∈ I.W} := by
  obtain ⟨ε, t₀, R₀, R, lam₀, K, hlam₀, hC⟩ :=
    collar_exists_std_of_normalRadius hNR hn I g₁ g₂ hg₁ hg₂ h0 htan
  refine ⟨ε, t₀, R₀, R, lam₀, K, hlam₀, fun lam hlam => ?_⟩
  obtain ⟨C, hVert, hε, ht, hR₀, hR, hBd, hMap, hW, _⟩ := hC lam hlam
  exact ⟨C, hVert, hε, ht, hR₀, hR, hBd, hMap, hW⟩

end LocalCalderon.Thm21.Geom
