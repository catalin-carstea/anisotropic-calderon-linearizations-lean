module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalElectricContactBall
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.GlobalPatchVolume
import Proof.LocalCalderon.GlobalAssembly
import Proof.LocalCalderon.GlobalG11Rows
import Mathlib

public section
noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology Manifold ContDiff
namespace LocalCalderon.Global.ElectricContact
open Assembly

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

private def centeredPatch (z : M) (p : E n) (hp : p ∈ interior (extChartAt J z).target) :
    CoordPatch n M := by
  let e := extChartAt J z
  let V := interior e.target
  let U : Opens (E n) := ⟨(fun y => y + p) ⁻¹' V, isOpen_interior.preimage
    (continuous_id.add continuous_const)⟩
  have hU : (0 : E n) ∈ U := by simpa [U, V, e] using hp
  have hmap : MapsTo (fun y => y + p) (U : Set (E n)) e.target :=
    fun _ hy => interior_subset hy
  have he : ContMDiffOn J 𝓘(ℝ, E n) ∞ e e.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have himage : (fun y => e.symm (y + p)) '' (U : Set (E n)) = e.source ∩ e ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e.map_target (hmap hy), by
        change e (e.symm (y + p)) ∈ V
        rw [e.right_inv (hmap hy)]
        exact hy⟩
    · rintro ⟨hx, hxV⟩
      refine ⟨e x - p, ?_, ?_⟩
      · change e x - p + p ∈ V
        simpa using hxV
      · simpa using e.left_inv hx
  refine ⟨U, hU, fun y => e.symm (y + p), fun x => e x - p, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contMDiffOn_extChartAt_symm z).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn hmap
  · rw [himage]
    exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn (he.mono inter_subset_left)
  · intro y hy
    rw [e.right_inv (hmap hy)]
    exact add_sub_cancel_right y p
  · rw [himage]
    exact he.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source z) isOpen_interior
  · rw [himage]
    rintro x ⟨hx, hxV⟩
    exact ((J).mem_interior_iff_extChartAt_mem_interior_range (n := ∞) (by simp) hx).mpr
      (interior_mono (extChartAt_target_subset_range z) hxV)

private theorem exists_frontier [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] {O : Set M} (hO : IsOpen O)
    (hOi : O ⊆ (J).interior M) (hOne : O.Nonempty) (hneq : O ≠ (J).interior M) :
    ∃ z ∈ (J).interior M, z ∈ closure O ∧ z ∉ O := by
  by_contra! h
  have hcover : (J).interior M ⊆ O ∪ (closure O)ᶜ := by
    intro x hx
    by_cases hx' : x ∈ closure O
    · exact Or.inl (h x hx hx')
    · exact Or.inr hx'
  have hsub := (isConnected_interior n M).isPreconnected.subset_left_of_subset_union
    hO isClosed_closure.isOpen_compl (disjoint_compl_right_iff_subset.mpr subset_closure)
    hcover (hOne.mono (subset_inter hOi Subset.rfl))
  exact hneq (Subset.antisymm hOi hsub)

private theorem contact_mem_support [MeasurableSpace M] {μ : Measure M} {f : M → ℂ}
    {x₀ p : M} (hp : p ∈ (J).interior M) (hpc : p ∈ closure
      (connectedComponentIn ((J).interior M \ essSupp μ f) x₀))
    (hpo : p ∉ connectedComponentIn ((J).interior M \ essSupp μ f) x₀) :
    p ∈ essSupp μ f := by
  let _ := locallyConnected_manifold n M
  by_contra h
  let D := (J).interior M \ essSupp μ f
  have hD : IsOpen D := ((J).isOpen_interior (n := ∞) (by simp)).inter (isOpen_compl_essSupp μ f)
  have hpD : p ∈ D := ⟨hp, h⟩
  obtain ⟨y, hyp, hyx⟩ := mem_closure_iff.mp hpc _ hD.connectedComponentIn
    (mem_connectedComponentIn hpD)
  exact hpo (by
    rw [connectedComponentIn_eq hyx, ← connectedComponentIn_eq hyp]
    exact mem_connectedComponentIn hpD)


variable (n M)

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem touching_contact : touching_contactStmt n M := by
  intro _ _ _ _ _ _ g μ hμ f x₀ hx₀ hne
  let D := (J).interior M \ essSupp μ f
  let O := connectedComponentIn D x₀
  let _ := locallyConnected_manifold n M
  have hD : IsOpen D := ((J).isOpen_interior (n := ∞) (by simp)).inter (isOpen_compl_essSupp μ f)
  have hO : IsOpen O := hD.connectedComponentIn
  have hOi : O ⊆ (J).interior M := (connectedComponentIn_subset D x₀).trans sdiff_subset
  obtain ⟨z, hzi, hzc, hzo⟩ :=
    exists_frontier hO hOi ⟨x₀, mem_connectedComponentIn hx₀⟩ hne
  let e := extChartAt J z
  let V := interior e.target
  let A := V ∩ e.symm ⁻¹' O
  have he : ContMDiffOn J 𝓘(ℝ, E n) ∞ e e.source := by
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hsym := (contMDiffOn_extChartAt_symm (I := J) (n := ∞) z).continuousOn.mono
    (show V ⊆ e.target from interior_subset)
  have hA : IsOpen A := hsym.isOpen_inter_preimage isOpen_interior hO
  have hze : z ∈ e.source := mem_extChartAt_source z
  have hzV : e z ∈ V := ((J).isInteriorPoint_iff).mp hzi
  have hza : e z ∉ A := fun h => hzo (e.left_inv hze ▸ h.2)
  have hzac : e z ∈ closure A := by
    rw [mem_closure_iff]
    intro t ht hzt
    have hw := he.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source z)
      (ht.inter (isOpen_interior : IsOpen V))
    obtain ⟨w, hw₁, hwO⟩ := mem_closure_iff.mp hzc _ hw ⟨hze, hzt, hzV⟩
    refine ⟨e w, hw₁.2.1, hw₁.2.2, ?_⟩
    change e.symm (e w) ∈ O
    rwa [e.left_inv hw₁.1]
  obtain ⟨b, r, p, _, hr, hpV, hpA, hdist, _, hball⟩ :=
    exists_touchingBall isOpen_interior hA hzV hzac hza
  let c := centeredPatch z p hpV
  have hc0 : c.φ 0 = e.symm p := by change e.symm (0 + p) = e.symm p; simp
  have hpO : c.φ 0 ∉ O := fun h => hpA ⟨hpV, by change e.symm p ∈ O; rwa [← hc0]⟩
  have hpc : c.φ 0 ∈ closure O := by
    rw [hc0, mem_closure_iff]
    intro t ht hpt
    have hpB : p ∈ closure (Metric.ball b r) := by
      rw [closure_ball _ hr.ne']
      exact hdist.le
    have hw := hsym.isOpen_inter_preimage isOpen_interior ht
    obtain ⟨w, hw₁, hwB⟩ := mem_closure_iff.mp hpB _ hw ⟨hpV, hpt⟩
    exact ⟨e.symm w, hw₁.2, (hball hwB).2⟩
  have hpS : c.φ 0 ∈ essSupp μ f :=
    contact_mem_support (c.image_interior ⟨0, c.zero_mem, rfl⟩) hpc hpO
  have hnorm : ‖b - p‖ = r := by simpa only [dist_comm p b, dist_eq_norm] using hdist
  obtain ⟨I, hIU, hW⟩ := ballInterface c.U c.zero_mem hr hnorm
  refine ⟨c, I, hIU, ?_, ?_⟩
  · intro y hy
    have hb := hW hy
    have hb' : y + p ∈ Metric.ball b r := by
      rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
      convert hb using 2; abel
    exact (hball hb').2
  · rintro ⟨S, hS, hz⟩
    obtain ⟨T, hT, hTo, h0⟩ := mem_nhds_iff.mp (inter_mem hS (c.U.isOpen.mem_nhds c.zero_mem))
    let d := G11.smallerPatch c ⟨T, hTo⟩ (hT.trans inter_subset_right) h0
    have hz' : ∀ᵐ y ∂volume.restrict (d.U : Set (E n)), f (d.φ y) = 0 :=
      ae_restrict_of_ae_restrict_of_subset (hT.trans inter_subset_left) hz
    exact hpS _ (d.isOpen_image.mem_nhds ⟨0, d.zero_mem, rfl⟩)
      ((ae_patch n M hμ d (fun x => f x = 0)).mpr hz')

end LocalCalderon.Global.ElectricContact

#print axioms LocalCalderon.Global.ElectricContact.touching_contact
