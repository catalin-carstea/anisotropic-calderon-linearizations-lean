module

public import Proof.LocalCalderon.GlobalN1CollarGlue
public import Proof.LocalCalderon.GlobalN2CoefficientJets
public import Proof.LocalCalderon.GlobalN2ShiftedRead
import Mathlib

/-! # Transport of matched boundary jets out of the aligned normal chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.N2
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "Ie" => 𝓘(ℝ, F)
local notation "BChart" => ProductBoundaryChart (m + 1)

theorem modelChartTarget_eq_range (D : BChart M) :
    modelChartTarget D = ((splitL (m + 1)) ⁻¹' D.ambient) ∩ range J := by
  rw [modelChartTarget_eq, C1.halfSpace_eq_range]

theorem mapsTo_nativeRead_target (D : BChart M) :
    MapsTo (nativeRead D) D.coord.source (modelChartTarget D) := by
  intro x hx
  simp only [nativeRead, modelChartTarget, Function.comp_apply, mem_preimage]
  rw [(splitL (m + 1)).apply_symm_apply]
  exact D.coord.map_source hx

theorem modelChartInverse_nativeRead (D : BChart M) {x : M} (hx : x ∈ D.coord.source) :
    modelChartInverse D (nativeRead D x) = x := by
  simp only [nativeRead, modelChartInverse, Function.comp_apply]
  rw [(splitL (m + 1)).apply_symm_apply, D.coord.left_inv hx]

theorem chart_derivative_inverse (D : BChart M) {x : M} (hx : x ∈ D.coord.source) :
    (mfderivWithin Ie J (modelChartInverse D) (modelChartTarget D) (nativeRead D x)).comp
      (mfderiv J Ie (nativeRead D) x) = ContinuousLinearMap.id ℝ (TangentSpace J x) := by
  have hh := (modelChartInverse_contMDiffOn D _ (mapsTo_nativeRead_target D hx)).mdifferentiableWithinAt
    (by simp)
  have hψ := ((nativeRead_smooth D).contMDiffAt (D.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hcomp := HasMFDerivWithinAt.comp x hh.hasMFDerivWithinAt
    (hψ.hasMFDerivAt.hasMFDerivWithinAt (s := D.coord.source)) (mapsTo_nativeRead_target D)
  have hEq : modelChartInverse D ∘ nativeRead D =ᶠ[𝓝 x] id := by
    filter_upwards [D.open_source.mem_nhds hx] with y hy
    exact modelChartInverse_nativeRead D hy
  have hId := ((hasMFDerivAt_id (I := J) x).congr_of_eventuallyEq hEq).hasMFDerivWithinAt
    (s := D.coord.source)
  exact (D.open_source.uniqueMDiffWithinAt hx).eq hcomp hId

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def nativeField (Pb : PullOp (m + 1) V) (D : BChart M) (s : M → V) : F → V :=
  fun y => Pb.P (mfderivWithin Ie J (modelChartInverse D) (modelChartTarget D) y)
    (s (modelChartInverse D y))

theorem pull_nativeField (Pb : PullOp (m + 1) V) (D : BChart M) (s : M → V) :
    EqOn (pullField Pb (nativeField Pb D s) (nativeRead D)) s D.coord.source := by
  intro x hx
  change Pb.P (mfderiv J Ie (nativeRead D) x) (Pb.P
    (mfderivWithin Ie J (modelChartInverse D) (modelChartTarget D) (nativeRead D x))
      (s (modelChartInverse D (nativeRead D x)))) = s x
  let L : F →L[ℝ] F := mfderivWithin Ie J (modelChartInverse D) (modelChartTarget D) (nativeRead D x)
  let R : F →L[ℝ] F := mfderiv J Ie (nativeRead D) x
  change Pb.P R (Pb.P L (s (modelChartInverse D (nativeRead D x)))) = s x
  have hh : L.comp R = ContinuousLinearMap.id ℝ F := chart_derivative_inverse D hx
  rw [← Pb.comp, hh, modelChartInverse_nativeRead D hx, Pb.id]

theorem fieldRep_pull_jet (Pb : PullOp (m + 1) V) {β β' : F → V} {T : Set F}
    {ψ : M → F} {O : Set M} (hO : IsOpen O) (hψ : ContMDiffOn J Ie ∞ ψ O)
    (hmap : MapsTo ψ O T) {x : M} (hx : x ∈ O)
    (hT : UniqueDiffOn ℝ T) (hβ : ContDiffWithinAt ℝ ∞ β T (ψ x))
    (hβ' : ContDiffWithinAt ℝ ∞ β' T (ψ x))
    (hj : SameJetWithin T β β' (ψ x)) :
    SameJetWithin (range J) (fieldRep Pb (pullField Pb β ψ) x)
      (fieldRep Pb (pullField Pb β' ψ) x) (extChartAt J x x) := by
  let e := extChartAt J x
  let y := e x
  let S := e.target ∩ e.symm ⁻¹' O
  let f := ψ ∘ e.symm
  have hy : y ∈ S := ⟨mem_extChartAt_target x, by
    change e.symm (e x) ∈ O
    rwa [e.left_inv (mem_extChartAt_source x)]⟩
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_chartSet x hO
  have hSnhds := chartSet_mem_nhdsWithin x hO hy
  have hyEq : f y = ψ x := congrArg ψ (e.left_inv (mem_extChartAt_source x))
  have hf : ContDiffOn ℝ ∞ f S := by
    have h := (contMDiffOn_iff.mp hψ).2 x (0 : F)
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
      preimage_univ, inter_univ, Function.id_comp] using h
  have hfT : MapsTo f S T := fun _ hz => hmap hz.2
  have h1 : ContDiffWithinAt ℝ ∞ β T (f y) := hyEq.symm ▸ hβ
  have h2 : ContDiffWithinAt ℝ ∞ β' T (f y) := hyEq.symm ▸ hβ'
  have hj' : SameJetWithin T β β' (f y) := hyEq.symm ▸ hj
  let L : F → V →L[ℝ] V := fun a => Pb.P (fderivWithin ℝ f S a)
  have hLs : ContDiffOn ℝ ∞ L S := Pb.smooth.comp_contDiffOn (hf.fderivWithin hS (by simp))
  have hJ := (hj'.comp h1 h2 (hf y hy) hT hS hy hfT).clm_apply (hLs y hy)
    (h1.comp y (hf y hy) hfT) (h2.comp y (hf y hy) hfT) hS hy
  have hread (b : F → V) (a : F) (ha : a ∈ S) :
      L a (b (f a)) = fieldRep Pb (pullField Pb b ψ) x a := by
    have had := ((J).uniqueDiffOn a (extChartAt_target_subset_range x ha.1))
    have hchain := mfderiv_comp_mfderivWithin a
      ((hψ.contMDiffAt (hO.mem_nhds ha.2)).mdifferentiableAt (by simp))
      (mdifferentiableWithinAt_extChartAt_symm ha.1)
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr had)
    have hw := fderivWithin_of_mem_nhdsWithin (chartSet_mem_nhdsWithin x hO ha)
      had (hf.differentiableOn (by simp) a ha)
    have hL : fderivWithin ℝ f S a = (mfderiv J Ie ψ (e.symm a)).comp (frameL x a) := by
      rw [← hw, ← mfderivWithin_eq_fderivWithin', hchain]
      rfl
    change Pb.P (fderivWithin ℝ f S a) (b (f a)) =
      Pb.P (frameL x a) (Pb.P (mfderiv J Ie ψ (e.symm a)) (b (f a)))
    rw [hL]
    exact Pb.comp (mfderiv J Ie ψ (e.symm a)) (frameL x a) (b (f a))
  have he (b : F → V) : SameJetWithin S (fun z => L z (b (f z)))
      (fieldRep Pb (pullField Pb b ψ) x) y :=
    SameJetWithin.of_eventuallyEq (mem_of_superset self_mem_nhdsWithin (fun z hz => hread b z hz))
      (hread b y hy)
  have hJS : SameJetWithin S (fieldRep Pb (pullField Pb β ψ) x)
      (fieldRep Pb (pullField Pb β' ψ) x) y := fun k => (he β k).symm.trans ((hJ k).trans (he β' k))
  have hh : S =ᶠ[𝓝 y] range J := by
    obtain ⟨U, hU, hUS⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hSnhds
    filter_upwards [hU] with z hz
    exact ⟨fun hzS => extChartAt_target_subset_range x hzS.1, fun hzJ => hUS ⟨hz, hzJ⟩⟩
  exact hJS.congr_set hh

end LocalCalderon.GlobalN1
