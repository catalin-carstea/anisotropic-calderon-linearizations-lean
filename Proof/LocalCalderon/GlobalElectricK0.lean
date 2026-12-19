module

public import Proof.LocalCalderon.GlobalElectricK0Seed
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalG11Adm
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.ElectricK0

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

private theorem propagate {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A₁ A₂ : Form n M} (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    {q₁ q₂ : M → ℂ} (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    {O : Set M} (hO : IsOpen O) (hOc : IsConnected O) (hOi : O ⊆ (𝓡∂ n).interior M)
    {K₀ : M × M → ℂ}
    (hjoint : ∀ c d : CoordPatch n M, c.φ '' c.U ⊆ O → d.φ '' d.U ⊆ O →
      Thm21.WeakJoint (patchOp c g A₁ q₁).appT (patchOp d g A₂ q₂).app
        ((c.U : Set (E n)) ×ˢ (d.U : Set (E n))) (fun z => K₀ (c.φ z.1, d.φ z.2)))
    {S : Set (M × M)} (hS : IsOpen S) (hne : S.Nonempty) (hSO : S ⊆ O ×ˢ O)
    (hzero : K₀ =ᵐ[(μ.prod μ).restrict S] 0) :
    K₀ =ᵐ[(μ.prod μ).restrict (O ×ˢ O)] 0 := by
  have : SecondCountableTopology (EuclideanHalfSpace n) := by
    unfold EuclideanHalfSpace
    infer_instance
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let Z := {z : M × M | ∃ T, IsOpen T ∧ z ∈ T ∧ K₀ =ᵐ[(μ.prod μ).restrict T] 0}
  have hZo : IsOpen Z := isOpen_iff_forall_mem_open.2 fun _ ⟨T, ho, ht, h⟩ =>
    ⟨T, fun _ hu => ⟨T, ho, hu, h⟩, ho, ht⟩
  have hS' : S ⊆ Z := fun _ hp => ⟨S, hS, hp, hzero⟩
  have hZ0 : K₀ =ᵐ[(μ.prod μ).restrict Z] 0 := GP.ae_zero_of_local fun _ hp => hp
  obtain ⟨z, hz⟩ := hne
  apply ae_restrict_of_ae_restrict_of_subset _ hZ0
  refine (hOc.prod hOc).isPreconnected.subset_of_closure_inter_subset hZo
    ⟨z, hSO hz, hS' hz⟩ ?_
  rintro p ⟨hpZ, hpO⟩
  obtain ⟨c, hc0, hc, hcO⟩ := GP.exists_patch (hOi hpO.1) hO hpO.1
  obtain ⟨d, hd0, hd, hdO⟩ := GP.exists_patch (hOi hpO.2) hO hpO.2
  let T := (c.φ '' (c.U : Set (E n))) ×ˢ (d.φ '' (d.U : Set (E n)))
  have hTo : IsOpen T := c.isOpen_image.prod d.isOpen_image
  have hpT : p ∈ T := ⟨⟨0, c.zero_mem, hc0⟩, ⟨0, d.zero_mem, hd0⟩⟩
  obtain ⟨w, hwT, hwZ⟩ := mem_closure_iff.1 hpZ T hTo hpT
  obtain ⟨x, hx, hxe⟩ := hwT.1
  obtain ⟨y, hy, hye⟩ := hwT.2
  let F := Prod.map c.φ d.φ
  let U := (c.U : Set (E n)) ×ˢ (d.U : Set (E n))
  let V := U ∩ F ⁻¹' Z
  have hU : IsOpen U := c.U.isOpen.prod d.U.isOpen
  have hV : IsOpen V :=
    (c.smooth.continuousOn.prodMap d.smooth.continuousOn).isOpen_inter_preimage hU hZo
  have hFw : F (x,y) = w := Prod.ext hxe hye
  have hv : (x,y) ∈ V := ⟨⟨hx, hy⟩, by change F (x,y) ∈ Z; rwa [hFw]⟩
  have hpre : ∀ᵐ z ∂volume.restrict U, F z ∈ Z → K₀ (F z) = 0 :=
    (ae_patch_prod hμ c d fun w => w ∈ Z → K₀ w = 0).1
      (ae_restrict_of_ae (ae_imp_of_ae_restrict hZ0))
  have hV0 : (fun z => K₀ (F z)) =ᵐ[volume.restrict V] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hpre,
      ae_restrict_mem hV.measurableSet] with w hw hwV
    exact hw hwV.2
  have hU0 := Thm21.productUCP (G11.patchOp_admissible hμ c h₁ hq₁)
    (G11.patchOp_admissible hμ d h₂ hq₂) hU (hc.prod hd) subset_rfl
    (hjoint c d hcO hdO) hV ⟨(x,y), hv⟩ inter_subset_left hV0
  exact ⟨T, hTo, hpT, (ae_patch_prod hμ c d fun w => K₀ w = 0).2 hU0⟩


end LocalCalderon.Global.ElectricK0

namespace LocalCalderon.Global.ElectricK0

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

theorem K0_vanish : K0_vanishStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A₁ A₂ h₁ h₂ q₁ q₂ hq₁ hq₂ O S hO hOc hOi hS hne hSO K₀ hL2 hjoint hS0
  obtain ⟨T, hT, hneT, hTO, hT0⟩ := seed_open hμ hOi hS hne hSO hL2 hS0
  exact propagate hμ h₁ h₂ hq₁ hq₂ hO hOc hOi hjoint hT hneT hTO hT0

#print axioms K0_vanish

end LocalCalderon.Global.ElectricK0
