module

public import Proof.LocalCalderon.GlobalN1NormalizedCollars

/-! # Exact remaining coefficient comparison in the normalized collars -/

@[expose] public section
namespace LocalCalderon.GlobalN1

open Set MeasureTheory
open LocalCalderon.Global
open scoped ContDiff Manifold

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

variable (m M N) in
/-- Full native boundary jets from matching data in the normalized aligned charts. -/
def normalized_jet_comparisonStmt : Prop :=
  ∀ [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold J ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N],
  ∀ (_hn : 3 ≤ m + 1) {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (_hμ : MetricVolume g μ) (_hν : MetricVolume g' ν) {Γ : Set M} {Δ : Set N} {ι : M → N}
    (_hΓ : Patch (m + 1) Γ) (_hΔ : Patch (m + 1) Δ) (_hι : PatchMap (m + 1) Γ Δ ι)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (_hA : SmoothForm A) (_hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ} (_hq : ContMDiff J Cc ∞ q) (_hq' : ContMDiff J Cc ∞ q')
    (_hD : DataInclusion g g' μ ν Γ Δ ι A A' q q') {x : M}
    (D : AlignedNormalCharts g g' Γ ι x) (_hN : NormalizedNativePair D A A' q q'),
    ∀ y ∈ modelChartTarget D.L, y 0 = 0 →
      (∀ i j, FlatAgree (fun z => modelChartGramWithin g D.L z i j)
        (fun z => modelChartGramWithin g' D.R z i j) y) ∧
      (∀ i, FlatAgree (fun z => modelChartMagneticWithin D.L A z i)
        (fun z => modelChartMagneticWithin D.R A' z i) y) ∧
      FlatAgree (q ∘ modelChartInverse D.L) (q' ∘ modelChartInverse D.R) y

theorem subpatch_boundary_determination_of_normalized_jets
    (hjet : normalized_jet_comparisonStmt m M N) : subpatch_boundary_determinationStmt (m + 1) M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq' hD
  obtain ⟨x, hx⟩ := hΓ.1
  obtain ⟨g₀, g₀', A₀, A₀', q₀, q₀', μ₀, ν₀, D, hG, hG', hA₀, hA₀', hq₀, hq₀', hμ₀, hν₀,
    hD₀, hN⟩ := exists_normalized_measured_collars hn hμ hν hΓ hΔ hι hA hA' hq hq' hD hx
  have hj := hjet hn hμ₀ hν₀ hΓ hΔ hι hA₀ hA₀' hq₀ hq₀' hD₀ D hN
  obtain ⟨Γ₀, Δ₀, hΓ₀Γ, hΔ₀Δ, hΓ₀, hΔ₀, hι₀, hJets⟩ :=
    boundaryJetsAgree_of_native_jets hA₀ hA₀' hq₀ hq₀' hι D hj
  exact ⟨g₀, A₀, q₀, g₀', A₀', q₀', Γ₀, Δ₀, hΓ₀Γ, hΔ₀Δ, hΓ₀, hΔ₀, hι₀, hG, hG',
    hA₀, hA₀', hq₀, hq₀', hJets⟩

end LocalCalderon.GlobalN1
