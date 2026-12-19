module

public import Proof.LocalCalderon.DirichletFredholm
public import Proof.LocalCalderon.Rellich
public import Proof.LocalCalderon.SmoothDensity

/-! Integrator file. Fredholm alternative for the magnetic Dirichlet problem on `M`,
with `ManifoldRellich` discharged by `manifoldRellich` and `SmoothDensity` by
`SmoothDens.smoothDensity` (smooth-density, 2026-12-18). `dirichletFredholm` is unconditional. -/

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

theorem dirichletFredholm_of_density {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    (g : Metric n M) {μ : Measure M} (hμ : MetricVolume g μ) (hden : SmoothDensity g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) :
    DirichletFredholm g μ A q :=
  dirichletFredholm_of_rellich_of_density g hμ (manifoldRellich g hμ) hden hA hq


/-- Fredholm alternative for the complex magnetic Dirichlet problem on a compact manifold with
boundary, with no further premise. -/
theorem dirichletFredholm {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    (g : Metric n M) {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) :
    DirichletFredholm g μ A q :=
  dirichletFredholm_of_density g hμ (SmoothDens.smoothDensity g hμ) hA hq

end LocalCalderon
