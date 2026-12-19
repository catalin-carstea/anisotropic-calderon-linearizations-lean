module

public import Proof.LocalCalderon.GlobalCapVolume
import Mathlib

/-! # C5 : extension by zero preserves `Lᵖ` -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

theorem memLp_capExt : memLp_capExtStmt n M := by
  intro _ _ _ _ _ _ Γ c g g' μ μ' hμ hμ' hg p q hq
  have hcont : Continuous c.emb := c.smooth.continuous
  have hinj : Function.Injective c.emb := c.left_inv.injective
  have hce : Topology.IsClosedEmbedding c.emb := hcont.isClosedEmbedding hinj
  have hS : MeasurableSet (range c.emb) := hce.isClosed_range.measurableSet
  have hme : MeasurableEmbedding c.emb := hce.measurableEmbedding
  have h4 := capVolume n M c hμ hμ' hg
  have h1 : MemLp (capExt c q) p (μ'.restrict (range c.emb)) := by
    rw [h4, hme.memLp_map_measure_iff]
    have : capExt c q ∘ c.emb = q := by
      funext x
      exact hinj.extend_apply q 0 x
    rw [this]; exact hq
  have h2 : MemLp (capExt c q) p (μ'.restrict (range c.emb)ᶜ) := by
    have : capExt c q =ᵐ[μ'.restrict (range c.emb)ᶜ] 0 := by
      refine ae_restrict_of_forall_mem hS.compl fun z hz => ?_
      exact Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hz ⟨a, ha⟩)
    exact (MemLp.zero).ae_eq this.symm
  have := h1.add_measure h2
  rwa [Measure.restrict_add_restrict_compl hS] at this

end LocalCalderon.Global
