module
public import Proof.LocalCalderon.Thm21Defs
import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open Set TopologicalSpace

/-- A compact set has a uniform ball radius inside any open neighborhood. -/
theorem uniform_closedBall_subset {n : ℕ} {U : Opens (E n)} {K : Set (E n)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r₀ > (0 : ℝ), ∀ y ∈ K, ∀ r : ℝ, r ≤ r₀ → Metric.closedBall y r ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  refine ⟨δ, hδ, ?_⟩
  intro y hy r hr
  exact (Metric.closedBall_subset_closedBall hr).trans
    ((Metric.closedBall_subset_cthickening hy δ).trans hsub)
end LocalCalderon.Thm21.Inhom
