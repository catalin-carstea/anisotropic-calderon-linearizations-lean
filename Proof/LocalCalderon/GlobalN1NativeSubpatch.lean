module

public import Proof.LocalCalderon.GlobalN1NativeReads
public import Proof.LocalCalderon.GlobalN2Subpatch
import Mathlib

/-! # Actual flat boundary coefficients in the cap-construction interface -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.N2
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "Iₓ" => Fin (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem boundaryJetsAgree_of_native_jets
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (hA : SmoothForm A) (hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ} (hq : ContMDiff J Cc ∞ q) (hq' : ContMDiff J Cc ∞ q')
    {Γ : Set M} {Δ : Set N} {ι : M → N} (hι : PatchMap (m + 1) Γ Δ ι) {x : M}
    (D : AlignedNormalCharts g g' Γ ι x)
    (hj : ∀ y ∈ modelChartTarget D.L, y 0 = 0 →
      (∀ i j, FlatAgree (fun u => modelChartGramWithin g D.L u i j)
        (fun u => modelChartGramWithin g' D.R u i j) y) ∧
      (∀ i, FlatAgree (fun u => modelChartMagneticWithin D.L A u i)
        (fun u => modelChartMagneticWithin D.R A' u i) y) ∧
      FlatAgree (q ∘ modelChartInverse D.L) (q' ∘ modelChartInverse D.R) y) :
    ∃ Γ₀ Δ₀, Γ₀ ⊆ Γ ∧ Δ₀ ⊆ Δ ∧ Patch (m + 1) Γ₀ ∧ Patch (m + 1) Δ₀ ∧
      PatchMap (m + 1) Γ₀ Δ₀ ι ∧ BoundaryJetsAgree Γ₀ ι g A q g' A' q' := by
  let U := D.L.coord.source ∩ (J).boundary M
  let V := D.R.coord.source ∩ (J).boundary N
  let θ := chartTransition D.L D.R
  have ha : D.L.coord.target = D.R.coord.target := by
    rw [D.L.target_eq, D.R.target_eq, D.ambient_eq]
  have hT : modelChartTarget D.L = modelChartTarget D.R := by
    rw [modelChartTarget_eq_range, modelChartTarget_eq_range, D.ambient_eq]
  have hθ : ContMDiffOn J J ∞ θ D.L.coord.source := chartTransition_smooth ha
  have hθi : ContMDiffOn J J ∞ θ.symm D.R.coord.source := chartTransition_smooth_inverse ha
  have hθs : θ.source = D.L.coord.source := chartTransition_source ha
  have hθt : θ.target = D.R.coord.source := chartTransition_target ha
  have hθU : MapsTo θ U V := fun t ht =>
    ⟨chartTransition_mem ha ht.1, chartTransition_boundary ha ht.1 ht.2⟩
  have hθV : SurjOn θ U V := by
    intro t ht
    have hz : θ.symm t ∈ U := ⟨chartTransition_mem ha.symm ht.1,
      chartTransition_boundary ha.symm ht.1 ht.2⟩
    exact ⟨θ.symm t, hz, θ.right_inv (hθt.symm ▸ ht.1)⟩
  have hface : EqOn θ ι U := chartTransition_eq_on_boundary D.face_eq
  have hUΓ : U ⊆ Γ := by
    intro t ht
    have h0 := productChart_height_zero_of_boundary D.L ht.1 ht.2
    have he : ((D.L.coord t).1, (0 : ℝ)) = D.L.coord t := Prod.ext rfl h0.symm
    have hh := D.footprint (D.L.coord t).1 (he.symm ▸ D.L.coord.map_source ht.1)
    rwa [he, D.L.coord.left_inv ht.1] at hh
  have hVΔ : V ⊆ Δ := by
    intro t ht
    obtain ⟨w, hw, rfl⟩ := hθV ht
    rw [hface hw]
    exact hι.1.mapsTo (hUΓ hw)
  have hxU : x ∈ U := by
    rw [← D.y_point]
    have hy : splitL (m + 1) D.y ∈ D.L.coord.target := D.y_target
    have hsrc := D.L.coord.map_target hy
    refine ⟨hsrc, ((J).isBoundaryPoint_iff_not_isInteriorPoint _).2 (fun hi => ?_)⟩
    have hp := (D.L.interior_iff _ hsrc).mp hi
    change 0 < (D.L.coord (D.L.coord.symm (splitL (m + 1) D.y))).2 at hp
    rw [D.L.coord.right_inv hy, splitL_apply_snd, D.y_face] at hp
    exact (lt_irrefl 0 hp)
  have hU : Patch (m + 1) U := by
    refine ⟨⟨x, hxU⟩, inter_subset_right, ?_⟩
    change IsOpen (Subtype.val ⁻¹' (D.L.coord.source ∩ (J).boundary M) :
      Set ((J).boundary M))
    rw [preimage_inter, show Subtype.val ⁻¹' (J).boundary M = univ from eq_univ_of_forall (fun z => z.2), inter_univ]
    exact D.L.open_source.preimage continuous_subtypeVal
  have hV : Patch (m + 1) V := by
    refine ⟨⟨θ x, hθU hxU⟩, inter_subset_right, ?_⟩
    change IsOpen (Subtype.val ⁻¹' (D.R.coord.source ∩ (J).boundary N) :
      Set ((J).boundary N))
    rw [preimage_inter, show Subtype.val ⁻¹' (J).boundary N = univ from eq_univ_of_forall (fun z => z.2), inter_univ]
    exact D.R.open_source.preimage continuous_subtypeVal
  have hι₀ : PatchMap (m + 1) U V ι := by
    obtain ⟨ψ, hψ, hψs⟩ := hι.2.2
    refine ⟨⟨fun w hw => hface hw ▸ hθU hw, hι.1.injOn.mono hUΓ, ?_⟩,
      hι.2.1.mono hUΓ, ⟨ψ, hψ.mono hUΓ, hψs.mono hVΔ⟩⟩
    intro w hw
    obtain ⟨t, ht, he⟩ := hθV hw
    exact ⟨t, ht, (hface ht).symm.trans he⟩
  refine ⟨U, V, hUΓ, hVΔ, hU, hV, hι₀, θ, D.L.coord.source, D.L.open_source, inter_subset_left,
    hθ, hθs ▸ θ.injOn, ?_, ?_, ?_, hface, ?_⟩
  · rw [← hθs, θ.image_source_eq_target, hθt]
    exact D.R.open_source
  · rintro _ ⟨t, ht, rfl⟩
    exact chartTransition_boundary ha ht.1 ht.2
  · have himg : θ '' D.L.coord.source = D.R.coord.source := by
      rw [← hθs, θ.image_source_eq_target, hθt]
    exact ⟨θ.symm, himg.symm ▸ hθi, fun w hw => θ.left_inv (hθs.symm ▸ hw)⟩
  · intro t ht
    let z := nativeRead D.L t
    have hz := mapsTo_nativeRead_target D.L ht.1
    have hz0 : z 0 = 0 := by
      change ((splitL (m + 1)).symm (D.L.coord t)) 0 = 0
      rw [splitL_symm_zero', productChart_height_zero_of_boundary D.L ht.1 ht.2]
    have hn := hj z hz hz0
    have hl := native_field_smooth D.L g hA hq hz
    have hr' := native_field_smooth D.R g' hA' hq' (hT ▸ hz)
    rw [← hT] at hr'
    let S := modelChartTarget D.L
    let O := splitL (m + 1) ⁻¹' D.L.ambient
    have hO : IsOpen O := D.L.open_ambient.preimage (splitL (m + 1)).continuous
    have he : S = O ∩ range J := modelChartTarget_eq_range D.L
    have hzO : z ∈ O := by
      have h : z ∈ S := hz
      rw [he] at h
      exact h.1
    have hS : UniqueDiffOn ℝ S := fun _ hu =>
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mp (modelChartTarget_uniqueMDiffWithinAt D.L hu)
    have hG : SameJetWithin S (nativeField (bilinPull (m + 1)) D.L g.inner)
        (nativeField (bilinPull (m + 1)) D.R g'.inner) z := by
      refine SameJetWithin.of_separating_reads
        (fun ij : Iₓ × Iₓ => bilinearRead ij.1 ij.2) separates_bilinearRead
        (fun ij => ?_) hl.1 hr'.1 hS hz
      exact he.symm ▸ (show SameJetWithin (range J) _ _ z from hn.1 ij.1 ij.2).restrict_open hO hzO
    have hB : SameJetWithin S (nativeField (formPull (m + 1)) D.L A)
        (nativeField (formPull (m + 1)) D.R A') z := by
      refine SameJetWithin.of_separating_reads formRead separates_formRead
        (fun i => ?_) hl.2.1 hr'.2.1 hS hz
      exact he.symm ▸ (show SameJetWithin (range J) _ _ z from hn.2.1 i).restrict_open hO hzO
    have hQ : SameJetWithin S (nativeField (scalarPull (m + 1)) D.L q)
        (nativeField (scalarPull (m + 1)) D.R q') z :=
      he.symm ▸ (show SameJetWithin (range J) _ _ z from hn.2.2).restrict_open hO hzO
    have hjG := chartTransition_field_jet (bilinPull (m + 1)) ha ht.1 hl.1 hr'.1 hG
    have hjB := chartTransition_field_jet (formPull (m + 1)) ha ht.1 hl.2.1 hr'.2.1 hB
    have hjQ := chartTransition_field_jet (scalarPull (m + 1)) ha ht.1 hl.2.2 hr'.2.2 hQ
    have htJ := mem_extChartAt_target (I := J) t
    have htR := extChartAt_target_subset_range t htJ
    refine ⟨fun i j => ?_, fun i => ?_, hjQ⟩
    · have hu := contDiffWithinAt_of_smooth_fieldRep (bilinPull (m + 1)) D.L.open_source
          ((smoothOn_of_metric g).mono (subset_univ _)) ht.1
      have hv := contDiffWithinAt_of_smooth_fieldRep (bilinPull (m + 1)) D.L.open_source
          (smoothOn_manifoldPull (bilinPull (m + 1)) (smoothOn_of_metric g') D.L.open_source hθ)
          ht.1
      exact hjG.congr_comp (bilinearRead i j).contDiff hu hv (J).uniqueDiffOn htR
    · have hu := contDiffWithinAt_of_smooth_fieldRep (formPull (m + 1)) D.L.open_source
          ((smoothOn_of_smoothForm hA).mono (subset_univ _)) ht.1
      have hv := contDiffWithinAt_of_smooth_fieldRep (formPull (m + 1)) D.L.open_source
          (smoothOn_manifoldPull (formPull (m + 1)) (smoothOn_of_smoothForm hA') D.L.open_source hθ)
          ht.1
      exact hjB.congr_comp (formRead i).contDiff hu hv (J).uniqueDiffOn htR

end LocalCalderon.GlobalN1
