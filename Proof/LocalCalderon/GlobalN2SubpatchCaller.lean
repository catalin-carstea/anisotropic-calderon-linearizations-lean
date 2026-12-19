module

public import Proof.LocalCalderon.GlobalN2Subpatch
import Proof.LocalCalderon.GlobalN10Caller
import Proof.LocalCalderon.GlobalN3CapAgreement
import Proof.LocalCalderon.GlobalN4MaximalMatch
import Proof.LocalCalderon.GlobalG11Green
import Proof.LocalCalderon.GlobalN0Gauge
import Mathlib

/-! # Global caller using boundary determination on the attachment patch -/

public section
namespace LocalCalderon.Global

open Set MeasureTheory Filter
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem lp_top_of_smooth {P : Type*} [TopologicalSpace P] [CompactSpace P]
    [MeasurableSpace P] [BorelSpace P] {μ : Measure P} {q : P → ℂ} (hq : Continuous q) :
    MemLp q ⊤ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  exact memLp_top_of_bound hq.aestronglyMeasurable C (Eventually.of_forall fun x => hC x trivial)

theorem nonlinear_of_subpatch_boundary
    (hI : Thm21.Thm21I n) (hN1 : subpatch_boundary_determinationStmt n M N)
    (hN6 : contact_balanced_dataStmt n M N) (hN7 : match_boundary_smoothStmt n M N)
    (hn : 3 ≤ n) (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ) (hq : ContMDiff J Cc ∞ q) (hq' : ContMDiff J Cc ∞ q') :
    DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q' := by
  refine ⟨fun hD => ?_, dataInclusion_of_gauges' hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA'
    q q' hq hq'⟩
  obtain ⟨g₀, A₀, q₀, g₀', A₀', q₀', Γ₀, Δ₀, hΓ₀Γ, hΔ₀Δ, hΓ₀, hΔ₀, hι₀, h₀, h₀',
      hA₀, hA₀', hq₀, hq₀', hjets⟩ :=
    hN1 hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq' hD
  obtain ⟨S⟩ :=
    preEnlarged_of_subpatch_jets hn hΓ₀ hΔ₀ hΓ₀Γ hΔ₀Δ hι₀ h₀ h₀' ⟨hA₀, hA₀', hq₀, hq₀'⟩ hjets
  have hDS : ∀ μ₀ ν₀, MetricVolume S.g₀ μ₀ → MetricVolume S.g₀' ν₀ →
      DataInclusion S.g₀ S.g₀' μ₀ ν₀ Γ Δ ι S.A₀ S.A₀' S.q₀ S.q₀' := fun _ _ hμ₀ hν₀ =>
    dataInclusion_gauge_congr hn hμ hν hΓ hΔ hι hA S.smooth₀.1 hA' S.smooth₀.2.1
      hq S.smooth₀.2.2.1 hq' S.smooth₀.2.2.2 S.gauge S.gauge' hD hμ₀ hν₀
  obtain ⟨G₁, h₁⟩ := G11.exists_isGreen (by omega) S.vol₁ S.smooth.1
    (lp_top_of_smooth S.smooth.2.2.1.continuous) S.inj₁
  obtain ⟨G₂, h₂⟩ := G11.exists_isGreen (by omega) S.vol₂ S.smooth.2.1
    (lp_top_of_smooth S.smooth.2.2.2.continuous) S.inj₂
  have hcap := capGreenAgreement hn hΓ hΔ hι S hDS h₁ h₂
  obtain ⟨W, Φ, a, b, hm, hmax⟩ := maximalMatch n M N hn S h₁ h₂ hcap
  have hWeq : W = (J).interior M := by
    by_contra hne
    obtain ⟨c, I, gg, om, bb, Uf, Vf, G, H, hIU, hIW, hgg, hom, hom1, hom0, hbb, hdivb, hWeqn,
      hUs, hVs, hUeq, hVeq, hUW, hVW, hRe, hU0, hV0, hG, hH, hvan, hbound, hext⟩ :=
      hN6 hn S h₁ h₂ hcap hm hne
    obtain ⟨V, hV, hVE⟩ := hI hn I gg hgg om hom hom1 hom0 bb hbb hdivb hWeqn Uf Vf hUs hVs
      hUeq hVeq hUW hVW hRe hU0 hV0 G H hG hH hvan hbound
    obtain ⟨W', Φ', a', b', hm', hnot⟩ := hext ⟨V, hV, hVE⟩
    exact hnot (hmax W' Φ' a' b' hm')
  rw [hWeq] at hm
  obtain ⟨Φ', a', b', e₁, e₂, e₃, hs₁, hs₂, h0⟩ := hN7 hn S h₁ h₂ hcap hm
  exact gauges_of_match hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq' hD
    S hm Φ' a' b' e₁ e₂ e₃ ⟨hs₁, hs₂⟩ h0

end LocalCalderon.Global
