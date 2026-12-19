module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN2PreEnlarged
import Mathlib

/-! # A single open subpatch suffices to attach the common cap -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global

open Set MeasureTheory
open scoped ContDiff Manifold


variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

def Cap.enlargePatch {Γ₀ Γ : Set M} (c : Cap n Γ₀) (h : Γ₀ ⊆ Γ) : Cap n Γ where
  emb := c.emb
  inv := c.inv
  smooth := c.smooth
  left_inv := c.left_inv
  inv_smooth := c.inv_smooth
  E := c.E
  isOpen_E := c.isOpen_E
  isConnected_E := c.isConnected_E
  E_interior := c.E_interior
  range_interior := c.range_interior
  boundary_image := c.boundary_image
  Γ₀ := c.Γ₀
  isCompact_Γ₀ := c.isCompact_Γ₀
  Γ₀_sub := c.Γ₀_sub.trans h
  Γstar := c.Γstar
  patch_Γstar := c.patch_Γstar
  Γstar_sub := c.Γstar_sub
  fixed := c.fixed
  seam := c.seam

theorem gauges_mono_patch [IsManifold J ∞ M] [IsManifold J ∞ N]
    {g : Metric n M} {g' : Metric n N} {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    {Γ₀ Γ : Set M} {ι : M → N} (h : Gauges g g' Γ ι A A' q q') (hsub : Γ₀ ⊆ Γ) :
    Gauges g g' Γ₀ ι A A' q q' := by
  obtain ⟨Φ, c, κ, hΦ, hc, hκ, hp, hcΓ, hκΓ, hflux, hG⟩ := h
  exact ⟨Φ, c, κ, hΦ.mono hsub, hc, hκ, hp, hcΓ.mono hsub, hκΓ.mono hsub,
    fun x hx => hflux x (hsub hx), hG⟩

variable (n M N) in
set_option linter.unusedVariables false in
/-- Gauge-normalized jets on an open subpatch, with the gauges fixing the entire measured boundary. -/
def subpatch_boundary_determinationStmt : Prop :=
  ∀ [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
      [BorelSpace M] [IsManifold J ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      [MeasurableSpace N] [BorelSpace N],
    ∀ (hn : 3 ≤ n) (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
      (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
      (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
      (ι : M → N) (hι : PatchMap n Γ Δ ι)
      (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
      (q : M → ℂ) (q' : N → ℂ) (hq : ContMDiff J Cc ∞ q) (hq' : ContMDiff J Cc ∞ q')
      (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q'),
      ∃ (g₀ : Metric n M) (A₀ : Form n M) (q₀ : M → ℂ)
        (g₀' : Metric n N) (A₀' : Form n N) (q₀' : N → ℂ) (Γ₀ : Set M) (Δ₀ : Set N),
        Γ₀ ⊆ Γ ∧ Δ₀ ⊆ Δ ∧ Patch n Γ₀ ∧ Patch n Δ₀ ∧ PatchMap n Γ₀ Δ₀ ι ∧
        Gauges g g₀ Γ id A A₀ q q₀ ∧ Gauges g' g₀' Δ id A' A₀' q' q₀' ∧
        SmoothForm A₀ ∧ SmoothForm A₀' ∧ ContMDiff J Cc ∞ q₀ ∧ ContMDiff J Cc ∞ q₀' ∧
        BoundaryJetsAgree Γ₀ ι g₀ A₀ q₀ g₀' A₀' q₀'

variable [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [MeasurableSpace N] [BorelSpace N]

theorem preEnlarged_of_subpatch_jets (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ₀ Γ : Set M} {Δ₀ Δ : Set N}
    (hΓ₀ : Patch n Γ₀) (hΔ₀ : Patch n Δ₀) (hΓ : Γ₀ ⊆ Γ) (hΔ : Δ₀ ⊆ Δ)
    {ι : M → N} (hι₀ : PatchMap n Γ₀ Δ₀ ι) {A : Form n M} {A' : Form n N}
    {q : M → ℂ} {q' : N → ℂ} {g₀ : Metric n M} {A₀ : Form n M} {q₀ : M → ℂ}
    {g₀' : Metric n N} {A₀' : Form n N} {q₀' : N → ℂ}
    (h₀ : Gauges g g₀ Γ id A A₀ q q₀) (h₀' : Gauges g' g₀' Δ id A' A₀' q' q₀')
    (hs : SmoothForm A₀ ∧ SmoothForm A₀' ∧ ContMDiff J Cc ∞ q₀ ∧ ContMDiff J Cc ∞ q₀')
    (hj : BoundaryJetsAgree Γ₀ ι g₀ A₀ q₀ g₀' A₀' q₀') :
    Nonempty (PreEnlarged n g g' Γ Δ ι A A' q q') := by
  obtain ⟨S, eg, eA, eq, eg', eA', eq'⟩ :=
    exists_preEnlarged hn hΓ₀ hΔ₀ hι₀ (gauges_mono_patch h₀ hΓ) (gauges_mono_patch h₀' hΔ) hs hj
  refine ⟨{
    g₀ := S.g₀, A₀ := S.A₀, q₀ := S.q₀, g₀' := S.g₀', A₀' := S.A₀', q₀' := S.q₀'
    gauge := ?_, gauge' := ?_, smooth₀ := S.smooth₀
    c₁ := S.c₁.enlargePatch hΓ, c₂ := S.c₂.enlargePatch hΔ
    g₁ := S.g₁, g₂ := S.g₂, A₁ := S.A₁, A₂ := S.A₂, q₁ := S.q₁, q₂ := S.q₂
    ext₁ := S.ext₁, ext₂ := S.ext₂, smooth := S.smooth
    μ₁ := S.μ₁, μ₂ := S.μ₂, vol₁ := S.vol₁, vol₂ := S.vol₂, inj₁ := S.inj₁, inj₂ := S.inj₂
    θ := S.θ, θinv := S.θinv, θ_nbhd := S.θ_nbhd, seam := S.seam
    cap_metric := S.cap_metric, cap_form := S.cap_form, cap_pot := S.cap_pot }⟩
  · rwa [eg, eA, eq]
  · rwa [eg', eA', eq']

end LocalCalderon.Global
