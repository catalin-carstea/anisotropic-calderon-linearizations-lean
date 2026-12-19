module

public import Proof.LocalCalderon.GlobalN1TrialHalfSpaceCaller

public section
noncomputable section

namespace LocalCalderon.GlobalN1

open Set MeasureTheory
open LocalCalderon.Global
open scoped ContDiff Manifold

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- Actual inclusion of partial Cauchy data determines the tangential metric
on the common boundary face near the center of two aligned normal charts. -/
theorem AlignedNormalCharts.tangentialGram_eqOn
    (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {x : M} (D : AlignedNormalCharts g g' Γ ι x)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (hA : SmoothForm A) (hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ}
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q)
    (hq' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q') :
    ∃ V : Set (E m), IsOpen V ∧ ((euclideanCollar m).symm D.y).1 ∈ V ∧
      (∀ z ∈ V, euclideanCollar m (z, 0) ∈ modelChartTarget D.L) ∧
      EqOn (tangentialGram g D.L) (tangentialGram g' D.R) V :=
  D.tangentialGram_eqOn_of_lift_bound principalLiftBound principalLiftBound
    hn hμ hν hΓ hΔ hι hA hA' hq hq' hD

end LocalCalderon.GlobalN1
