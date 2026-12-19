module

public import Proof.LocalCalderon.CollarD1CoreConvex
import Mathlib

/-! # D1 core: the characteristic chart as an abstract interface -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

/-- The properties of the characteristic chart that the construction of the core uses.  `Ψ` maps
chart coordinates `(y, lam)` to points, `Φ` is its inverse in the first variable. -/
structure ChartSpec {n : ℕ} (I : Interface n) (g : MetricField n) (ε δ c : ℝ) (vert : Fin n)
    (Ψ Φ : E n × ℝ → E n) (r r₁ l : ℝ) : Prop where
  r_pos : 0 < r
  r₁_pos : 0 < r₁
  l_pos : 0 < l
  Ψ_smooth : ContDiffOn ℝ ∞ Ψ (Metric.ball (0 : E n) r₁ ×ˢ Ioo (-l) l)
  Φ_smooth : ContDiffOn ℝ ∞ Φ (Metric.ball (0 : E n) r ×ˢ Ioo (-l) l)
  left_inv : ∀ y ∈ Metric.ball (0 : E n) r₁, ∀ lam ∈ Ioo (-l) l, Φ (Ψ (y, lam), lam) = y
  right_inv : ∀ x ∈ Metric.ball (0 : E n) r, ∀ lam ∈ Ioo (-l) l,
    Φ (x, lam) ∈ Metric.ball (0 : E n) r₁ ∧ Ψ (Φ (x, lam), lam) = x
  surface : ∀ y ∈ Metric.ball (0 : E n) r₁, ∀ lam ∈ Ioo (-l) l, y vert = 0 →
    Ψ (y, lam) = collarSurface vert δ y
  lip : ∀ y ∈ Metric.ball (0 : E n) r₁, ∀ y' ∈ Metric.ball (0 : E n) r₁, ∀ lam ∈ Ioo (-l) l,
    ‖Ψ (y, lam) - Ψ (y', lam) - (y - y')‖ ≤ 1 / 2 * ‖y - y'‖
  geom : ∀ x ∈ Metric.ball (0 : E n) r, ∀ lam ∈ Ioo (-l) l, lam • x ∈ I.U ∧
    gInner (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z))
        (fun z => Φ (z, lam) vert) x)
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z))
        (fun z => Φ (z, lam) vert) x) = 1 ∧
    ∀ v : Fin n → ℝ,
      covHess (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z))
          (fun z => Φ (z, lam) vert) x v v ≤
        -c * (gInner (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x v v -
          (∑ i, d1 (fun z => Φ (z, lam) vert) i x * v i) ^ 2)

section build
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} {hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)}
  {e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)} {ρ η s : ℝ}

theorem prod_mem_ball {ρ l : ℝ} {y : E n} {lam : ℝ} (hy : y ∈ Metric.ball (0 : E n) ρ)
    (hl : lam ∈ Ioo (-l) l) (hlρ : l ≤ ρ) :
    (y, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ := by
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt (by simpa using hy) ?_
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hl.1], by linarith [hl.2]⟩

theorem chart_exists (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1) (hεδ : 2 * δ < ε)
    (vert : Fin n) :
    ∃ (Ψ Φ : E n × ℝ → E n) (r r₁ l : ℝ),
      ChartSpec I g ε δ ((ε - 2 * δ) / 2) vert Ψ Φ r r₁ l := by
  obtain ⟨H, φ, O, hS, -⟩ := collar_setup_exists I g hg hg0 ε vert
  obtain ⟨K, hK⟩ := (collar_hamiltonian_smooth_data hS).2
  obtain ⟨e, ρ, η, s, hR⟩ := collar_chart_raw hK hS hg0 δ
  obtain ⟨rc, hrc, hrcs, hconv⟩ := chart_convex hR hS hg hg0 hεδ
  let f := collarFlowMap g ε δ vert H φ hK
  have hlρ : min rc ρ ≤ ρ := min_le_right _ _
  have hlr : min rc ρ ≤ rc := min_le_left _ _
  have hfpar : ∀ a, (f a).2 = a.2 := collarCharacteristic_parameter g ε δ vert H φ hK
  have hmem : ∀ y ∈ Metric.ball (0 : E n) ρ, ∀ lam ∈ Ioo (-(min rc ρ)) (min rc ρ),
      (y, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ := fun y hy lam hl => prod_mem_ball hy hl hlρ
  have hmem' : ∀ x ∈ Metric.ball (0 : E n) rc, ∀ lam ∈ Ioo (-(min rc ρ)) (min rc ρ),
      (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) rc := fun x hx lam hl => prod_mem_ball hx hl hlr
  have hsub : Metric.ball ((0 : E n), (0 : ℝ)) rc ⊆ Metric.ball ((0 : E n), (0 : ℝ)) s :=
    Metric.ball_subset_ball hrcs
  have heq : ∀ a, e a = f a := fun a => by rw [hR.coe_eq]
  -- the inverse keeps the parameter
  have hsymp : ∀ z ∈ Metric.ball ((0 : E n), (0 : ℝ)) s, (e.symm z).2 = z.2 := by
    intro z hz
    obtain ⟨hzt, -⟩ := hR.target z hz
    have h1 := e.right_inv hzt
    rw [heq] at h1
    have h2 := hfpar (e.symm z)
    rw [h1] at h2
    exact h2.symm
  refine ⟨fun p => (f p).1, fun p => (e.symm p).1, rc, ρ, min rc ρ, ?_⟩
  refine ⟨hrc, hR.ρ_pos, lt_min hrc hR.ρ_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpb := hmem p.1 hp.1 p.2 hp.2
    exact ((contDiff_fst.contDiffAt.comp (p.1, p.2) (hR.flow_smoothAt hS hpb)).contDiffWithinAt)
  · intro p hp
    have hpb : (p.1, p.2) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s := hsub (hmem' p.1 hp.1 p.2 hp.2)
    exact ((contDiff_fst.contDiffAt.comp (p.1, p.2) (hR.symm_smoothAt hS hpb)).contDiffWithinAt)
  · intro y hy lam hl
    have ha := hmem y hy lam hl
    obtain ⟨-, hsrc, -⟩ := hR.good _ ha
    have h : e (y, lam) = ((f (y, lam)).1, lam) := by
      rw [heq]; exact Prod.ext rfl (hfpar _)
    have := e.left_inv hsrc
    rw [h] at this
    exact congrArg Prod.fst this
  · intro x hx lam hl
    have hz : (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s := hsub (hmem' x hx lam hl)
    obtain ⟨hzt, hza⟩ := hR.target _ hz
    have h1 : e.symm (x, lam) = ((e.symm (x, lam)).1, lam) := Prod.ext rfl (hsymp _ hz)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Prod.dist_eq] at hza
      have := (max_lt_iff.mp hza).1
      simpa using this
    · have h2 := e.right_inv hzt
      rw [heq] at h2
      have h3 : (fun p => (f p).1) (((e.symm (x, lam)).1), lam) = x := by
        show (f ((e.symm (x, lam)).1, lam)).1 = x
        rw [← h1]
        exact congrArg Prod.fst h2
      exact h3
  · intro y hy lam hl h0
    have := hR.surface (hmem y hy lam hl) h0
    rw [heq] at this
    exact congrArg Prod.fst this
  · intro y hy y' hy' lam hl
    have hconvex : Convex ℝ (Metric.ball ((0 : E n), (0 : ℝ)) ρ) := convex_ball _ _
    have hdiff : ∀ a ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ,
        DifferentiableAt ℝ (fun a => f a - a) a := fun a ha =>
      ((hR.flow_smoothAt hS ha).differentiableAt (by simp)).sub differentiableAt_id
    have hbd : ∀ a ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ, ‖fderiv ℝ (fun a => f a - a) a‖ ≤ 1 / 4 := by
      intro a ha
      have hd := (hR.flow_smoothAt hS ha).differentiableAt (by simp)
      have h1 : fderiv ℝ (fun a => f a - a) a = fderiv ℝ f a - ContinuousLinearMap.id ℝ _ := by
        have := fderiv_sub (𝕜 := ℝ) hd differentiableAt_id
        rw [fderiv_id] at this
        exact this
      rw [h1]
      exact (hR.good a ha).2.2
    have := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd hconvex (hmem y' hy' lam hl)
      (hmem y hy lam hl)
    have hn : ‖((y, lam) : E n × ℝ) - (y', lam)‖ = ‖y - y'‖ := by
      rw [Prod.norm_def]; simp
    rw [hn] at this
    have h2 : ‖(f (y, lam)).1 - (f (y', lam)).1 - (y - y')‖ ≤
        ‖(f (y, lam) - (y, lam)) - (f (y', lam) - (y', lam))‖ := by
      have := norm_fst_le ((f (y, lam) - (y, lam)) - (f (y', lam) - (y', lam)))
      simpa [sub_sub_sub_comm] using this
    show ‖(f (y, lam)).1 - (f (y', lam)).1 - (y - y')‖ ≤ 1 / 2 * ‖y - y'‖
    nlinarith [norm_nonneg (y - y')]
  · intro x hx lam hl
    have hz' := hmem' x hx lam hl
    have hz : (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s := hsub hz'
    obtain ⟨hU, hE⟩ := hR.eikonal_at hS hg hz
    exact ⟨hU, hE, hconv x lam hz'⟩

end build

end LocalCalderon.Thm21.Geom.Construct
