module
public import MathlibOnly.Results

public section
namespace LocalCalderon.MathlibOnly
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]


theorem extendPatch (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q')
    (h : DataInclusion g g' μ ν Γ Δ ι A A' q q') :
    ∃ Φ : M ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ N, EqOn Φ ι Γ := by
  obtain ⟨Φ, _, _, hΦ, _⟩ := (nonlinear hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq').mp h
  exact ⟨Φ, hΦ⟩

theorem detectMetric (hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
    (hμ : MetricVolume g μ) (Γ : Set M) (hΓ : Patch n Γ)
    (k : Tensor n M) (hk : SymmetricL2 k)
    (h : ¬ WeakGauge g Γ k) :
    ¬ Invisible g μ Γ k := by
  exact fun hi => h ((metricKernel hn g μ hμ Γ hΓ k hk).mp hi)

theorem electricInjective (hn : 2 ≤ n) (g : Metric n M) (μ : Measure M)
    (hμ : MetricVolume g μ) (Γ : Set M) (hΓ : Patch n Γ)
    (A : Form n M) (hA : SmoothForm A) (q : M → ℂ) (hq : MemLp q ⊤ μ)
    (f : M → ℂ) (hf : MemLp f 2 μ)
    (h : ProductAnnihilator g μ Γ A A q q f) :
    f =ᵐ[μ] 0 := by
  exact productDensity hn g μ hμ Γ hΓ A A hA hA q q hq hq f hf h

end LocalCalderon.MathlibOnly
