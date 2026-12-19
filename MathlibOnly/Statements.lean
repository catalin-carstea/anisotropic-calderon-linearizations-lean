module
public import MathlibOnly.Magnetic
public import MathlibOnly.Tensor

@[expose] public section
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


/-- Theorem 1.1, thm_main. One direction of inclusion already suffices. -/
def nonlinearStatement : Prop :=
  ∀ (_hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (_hμ : MetricVolume g μ) (_hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (_hΓ : Patch n Γ) (_hΔ : Patch n Δ)
    (ι : M → N) (_hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (_hA : SmoothForm A) (_hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (_hq : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q) (_hq' : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ q'),
    DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔ Gauges g g' Γ ι A A' q q'

/-- Theorem 1.3, thm_tensor. The vector field can move the unobserved boundary. -/
def metricKernelStatement : Prop :=
  ∀ (_hn : 3 ≤ n) (g : Metric n M) (μ : Measure M)
    (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
    (k : Tensor n M) (_hk : SymmetricL2 k),
    Invisible g μ Γ k ↔ WeakGauge g Γ k

/-- Theorem 1.5, thm_electric. Neither Dirichlet problem need be invertible. -/
def productDensityStatement : Prop :=
  ∀ (_hn : 2 ≤ n) (g : Metric n M) (μ : Measure M)
    (_hμ : MetricVolume g μ) (Γ : Set M) (_hΓ : Patch n Γ)
    (A₁ A₂ : Form n M) (_h₁ : SmoothForm A₁) (_h₂ : SmoothForm A₂)
    (q₁ q₂ : M → ℂ) (_hq₁ : MemLp q₁ ⊤ μ) (_hq₂ : MemLp q₂ ⊤ μ)
    (f : M → ℂ) (_hf : MemLp f 2 μ)
    (_h : ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f),
    f =ᵐ[μ] 0

end LocalCalderon.MathlibOnly
