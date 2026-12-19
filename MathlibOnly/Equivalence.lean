module

public import MathlibOnly.Statements
public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.Tensor

public section
namespace LocalCalderon.MathlibOnly

open Set MeasureTheory
open scoped ContDiff Distributions Manifold

variable {n : ℕ}

/-- The released weak derivative and the Mathlib-only test identity express
the same predicate, including the condition at compact subsets of the chart. -/
theorem weakPartial_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (E n)} {i : Fin n} {u v : E n → F} :
    WeakPartial U i u v ↔ LocalCalderon.WeakPartial U i u v := by
  unfold WeakPartial LocalCalderon.WeakPartial
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  rfl

variable [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem h2Trace_iff {u : M → ℂ} {Du : Form n M} {h : M → ℂ} :
    H2Trace u Du h ↔ LocalCalderon.H2Trace u Du h := by
  simp only [H2Trace, LocalCalderon.H2Trace, weakPartial_iff]
  rfl

variable [MeasurableSpace M] [MeasurableSpace N]

theorem solutionWithTrace_iff {g : Metric n M} {μ : Measure M} {Γ : Set M}
    {A : Form n M} {q u : M → ℂ} {Du : Form n M} {h : M → ℂ} :
    SolutionWithTrace g μ Γ A q u Du h ↔ LocalCalderon.SolutionWithTrace g μ Γ A q u Du h := by
  simp only [SolutionWithTrace, LocalCalderon.SolutionWithTrace, h2Trace_iff]
  rfl

theorem dataInclusion_iff {g : Metric n M} {g' : Metric n N} {μ : Measure M} {ν : Measure N}
    {Γ : Set M} {Δ : Set N} {ι : M → N} {A : Form n M} {A' : Form n N}
    {q : M → ℂ} {q' : N → ℂ} :
    DataInclusion g g' μ ν Γ Δ ι A A' q q' ↔
      LocalCalderon.DataInclusion g g' μ ν Γ Δ ι A A' q q' := by
  simp only [DataInclusion, LocalCalderon.DataInclusion, solutionWithTrace_iff]
  rfl

theorem productAnnihilator_iff {g : Metric n M} {μ : Measure M} {Γ : Set M}
    {A₁ A₂ : Form n M} {q₁ q₂ f : M → ℂ} :
    ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f ↔
      LocalCalderon.ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f := by
  simp only [ProductAnnihilator, LocalCalderon.ProductAnnihilator, solutionWithTrace_iff]

omit [MeasurableSpace M] in
theorem weakGauge_iff {g : Metric n M} {Γ : Set M} {k : Tensor n M} :
    WeakGauge g Γ k ↔ LocalCalderon.WeakGauge g Γ k := by
  simp only [WeakGauge, LocalCalderon.WeakGauge, weakPartial_iff]
  rfl

end LocalCalderon.MathlibOnly
