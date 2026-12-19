module

public import Proof.LocalCalderon.GlobalElectricK0
public import Proof.LocalCalderon.GlobalElectricK0Cross
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.ElectricK0

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The chart cross for the same global kernel that obeys the seed pairings. -/
theorem K0_cross_after_vanish {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A₁ A₂ : Form n M} (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    {q₁ q₂ f : M → ℂ} (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    {O S : Set M} (hO : IsOpen O) (hOc : IsConnected O)
    (hOi : O ⊆ (𝓡∂ n).interior M) (hS : IsOpen S) (hne : S.Nonempty) (hSO : S ⊆ O)
    (hfO : f =ᵐ[μ.restrict O] 0) {G₁ K₀ : M × M → ℂ}
    (hL2 : ∀ K ⊆ O, IsCompact K → MemLp K₀ 2 ((μ.restrict K).prod μ))
    (hjoint : ∀ c₁ c₂ : CoordPatch n M, c₁.φ '' c₁.U ⊆ O → c₂.φ '' c₂.U ⊆ O →
      Thm21.WeakJoint (patchOp c₁ g A₁ q₁).appT (patchOp c₂ g A₂ q₂).app
        ((c₁.U : Set (E n)) ×ˢ (c₂.U : Set (E n))) (fun z => K₀ (c₁.φ z.1, c₂.φ z.2)))
    (hS0 : ∀ α ζ : M → ℂ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ α → tsupport α ⊆ S →
      ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ ζ → tsupport ζ ⊆ S →
      ∫ z, K₀ z * (α z.1 * ζ z.2) ∂(μ.prod μ) = 0)
    (c : CoordPatch n M) (I : Thm21.Interface n) (hIU : I.U = c.U)
    (hW : I.W ⊆ c.φ ⁻¹' O)
    (hmix : Thm21.WeakMixed (patchOp c g A₁ q₁) (patchOp c g A₂ q₂)
      (fun φ y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y) * φ y)
      ((((c.U : Set (E n)) ∩ c.φ ⁻¹' O) ×ˢ (c.U : Set (E n))) ∩ Thm21.offDiag)
      (patchKernel c G₁) (patchKernel c K₀)) :
    ∃ H : Thm21.P n → ℂ,
      Thm21.WeakMixed (patchOp c g A₁ q₁) (patchOp c g A₂ q₂)
        (fun φ y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y) * φ y)
        I.X (patchKernel c G₁) H ∧ I.Vanishes H ∧
      (f ∘ c.φ) =ᵐ[volume.restrict I.W] 0 :=
  (thm21III_cross : thm21III_crossStmt n M) hμ hfO c I hIU hW
    ((K0_vanish : K0_vanishStmt n M) hμ h₁ h₂ hq₁ hq₂ hO hOc hOi hS hne hSO hL2 hjoint hS0) hmix

#print axioms K0_cross_after_vanish

end LocalCalderon.Global.ElectricK0
