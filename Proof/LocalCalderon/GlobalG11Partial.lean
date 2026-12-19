module

public import Proof.LocalCalderon.GlobalG11Transpose
import Proof.LocalCalderon.GlobalG10

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology ContDiff Manifold
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem exists_Green_interior_separated (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) :
    ∃ G : M × M → ℂ,
      AEStronglyMeasurable G (μ.prod μ) ∧ RepresentsOn g μ A q univ G ∧
      (∀ (F : M → ℂ), MemLp F 2 μ → ∀ v Dv, WeakDirichlet g μ (-A) q v Dv F →
        v =ᵐ[μ] fun y => ∫ x, G (x, y) * F x ∂μ) ∧
      SeparatedOn μ ((𝓡∂ n).interior M) G ∧
      ∀ c : CoordPatch n M, Thm21.GreenKernel (patchOp c g A q) c.U (patchKernel c G) := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hA' : SmoothForm (-A) := fun p i => (hA p i).neg
  obtain ⟨hinj', _, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨G, hGm, hG, hGs⟩ := exists_forward_kernel hn hμ hA hq hinj
  obtain ⟨H, _, hH, hHs⟩ := exists_forward_kernel hn hμ hA' hq hinj'
  have hGH := transpose_agrees hμ hA hq hinj hG hH hGs hHs
  refine ⟨G, hGm, hG, ?_, hGs, ?_⟩
  · intro F hF v Dv hv
    apply transpose_representation hGH
    change ∀ᵐ x ∂μ, v x = ∫ y, H (x, y) * F y ∂μ
    simpa only [Measure.restrict_univ] using (hH F hF v Dv hv).mono fun _ hx => hx.2
  · refine patchKernel_of_forward hμ hA hq hn hinj (fun F hF u Du hu => ?_) hGs
    change ∀ᵐ x ∂μ, u x = ∫ y, G (x, y) * F y ∂μ
    simpa only [Measure.restrict_univ] using (hG F hF u Du hu).mono fun _ hx => hx.2

end LocalCalderon.Global.G11
