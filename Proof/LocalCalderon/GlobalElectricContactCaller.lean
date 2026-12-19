module

public import Proof.LocalCalderon.GlobalElectricContact
import Proof.LocalCalderon.GlobalElectricK0Cross
import Proof.LocalCalderon.GlobalAssembly

public section

open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace LocalCalderon.Global.ElectricContact

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The first-contact chart yields the mixed cross equation with an electric coefficient
that is nonzero in every neighborhood of the same contact. -/
theorem contact_cross {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A₁ A₂ : Form n M} {q₁ q₂ f : M → ℂ} {x₀ : M}
    (hx₀ : x₀ ∈ (𝓡∂ n).interior M \ essSupp μ f)
    (hne : connectedComponentIn ((𝓡∂ n).interior M \ essSupp μ f) x₀ ≠ (𝓡∂ n).interior M)
    {G₁ K₀ : M × M → ℂ}
    (hK0 : K₀ =ᵐ[(μ.prod μ).restrict
      (connectedComponentIn ((𝓡∂ n).interior M \ essSupp μ f) x₀ ×ˢ
        connectedComponentIn ((𝓡∂ n).interior M \ essSupp μ f) x₀)] 0)
    (hmix : ∀ c : CoordPatch n M, Thm21.WeakMixed (patchOp c g A₁ q₁) (patchOp c g A₂ q₂)
      (fun φ y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y) * φ y)
      ((((c.U : Set (E n)) ∩ c.φ ⁻¹' connectedComponentIn
        ((𝓡∂ n).interior M \ essSupp μ f) x₀) ×ˢ (c.U : Set (E n))) ∩ Thm21.offDiag)
      (patchKernel c G₁) (patchKernel c K₀)) :
    ∃ (c : CoordPatch n M) (I : Thm21.Interface n) (H : Thm21.P n → ℂ),
      I.U = c.U ∧
      I.W ⊆ c.φ ⁻¹' connectedComponentIn ((𝓡∂ n).interior M \ essSupp μ f) x₀ ∧
      Thm21.WeakMixed (patchOp c g A₁ q₁) (patchOp c g A₂ q₂)
        (fun φ y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y) * φ y)
        I.X (patchKernel c G₁) H ∧ I.Vanishes H ∧
      (f ∘ c.φ) =ᵐ[volume.restrict I.W] 0 ∧
      ¬ ∃ V ∈ 𝓝 (0 : E n), (f ∘ c.φ) =ᵐ[volume.restrict V] 0 := by
  obtain ⟨c, I, hIU, hW, hneighbourhood⟩ := touching_contact (n := n) (M := M) hμ hx₀ hne
  let _ := Assembly.secondCountable_manifold n M
  have hfO := Assembly.ae_zero_of_subset_compl_essSupp μ f
    ((connectedComponentIn_subset ((𝓡∂ n).interior M \ essSupp μ f) x₀).trans (sdiff_subset_compl _ _))
  obtain ⟨H, hH, hV, hfW⟩ := ElectricK0.thm21III_cross (n := n) (M := M) hμ hfO c I hIU hW hK0 (hmix c)
  exact ⟨c, I, H, hIU, hW, hH, hV, hfW, hneighbourhood⟩

end LocalCalderon.Global.ElectricContact

#print axioms LocalCalderon.Global.ElectricContact.contact_cross
