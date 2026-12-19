module

public import Proof.LocalCalderon.GlobalN1NativeJetTransport
import Mathlib

/-! # The collar map and its two measured faces in aligned product charts -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.N2
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "Ie" => 𝓘(ℝ, F)
local notation "BChart" => ProductBoundaryChart (m + 1)

def chartTransition (L : BChart M) (R : BChart N) : PartialEquiv M N :=
  L.coord.trans R.coord.symm

theorem chartTransition_source {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) : (chartTransition L R).source = L.coord.source := by
  change L.coord.source ∩ L.coord ⁻¹' R.coord.target = L.coord.source
  exact inter_eq_left.mpr (h ▸ L.coord.mapsTo)

theorem chartTransition_target {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) : (chartTransition L R).target = R.coord.source := by
  change R.coord.source ∩ R.coord ⁻¹' L.coord.target = R.coord.source
  exact inter_eq_left.mpr (h.symm ▸ R.coord.mapsTo)

theorem chartTransition_smooth {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) : ContMDiffOn J J ∞ (chartTransition L R) L.coord.source :=
  R.smooth_inverse.comp L.smooth (h ▸ L.coord.mapsTo)

theorem chartTransition_smooth_inverse {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) :
    ContMDiffOn J J ∞ (chartTransition L R).symm R.coord.source :=
  L.smooth_inverse.comp R.smooth (h.symm ▸ R.coord.mapsTo)

theorem chartTransition_mem {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) {x : M} (hx : x ∈ L.coord.source) :
    chartTransition L R x ∈ R.coord.source :=
  chartTransition_target h ▸ (chartTransition L R).map_source ((chartTransition_source h).symm ▸ hx)

theorem nativeRead_chartTransition {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) {x : M} (hx : x ∈ L.coord.source) :
    nativeRead R (chartTransition L R x) = nativeRead L x := by
  simp only [nativeRead, Function.comp_apply]
  change (splitL (m + 1)).symm (R.coord (R.coord.symm (L.coord x))) =
    (splitL (m + 1)).symm (L.coord x)
  rw [R.coord.right_inv (h ▸ L.coord.map_source hx)]

theorem chartTransition_boundary {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) {x : M} (hx : x ∈ L.coord.source)
    (hxb : x ∈ (J).boundary M) : chartTransition L R x ∈ (J).boundary N := by
  let t := chartTransition L R x
  have ht : t ∈ R.coord.source := chartTransition_mem h hx
  have hcoord : R.coord t = L.coord x := R.coord.right_inv (h ▸ L.coord.map_source hx)
  apply ((J).isBoundaryPoint_iff_not_isInteriorPoint t).2
  intro hi
  have hn := (R.interior_iff t ht).mp hi
  rw [hcoord, productChart_height_zero_of_boundary L hx hxb] at hn
  exact lt_irrefl 0 hn

theorem chartTransition_eq_on_boundary {L : BChart M} {R : BChart N} {ι : M → N}
    (hface : ∀ z : Zt (m + 1), (z, (0 : ℝ)) ∈ L.coord.target →
      R.coord.symm (z, 0) = ι (L.coord.symm (z, 0))) :
    EqOn (chartTransition L R) ι (L.coord.source ∩ (J).boundary M) := by
  intro x hx
  have h0 := productChart_height_zero_of_boundary L hx.1 hx.2
  have he : ((L.coord x).1, (0 : ℝ)) = L.coord x := Prod.ext rfl h0.symm
  have hh := hface (L.coord x).1 (he.symm ▸ L.coord.map_source hx.1)
  rw [he, L.coord.left_inv hx.1] at hh
  exact hh

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem pull_nativeField_across_chart (Pb : PullOp (m + 1) V) {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) (s : N → V) :
    EqOn (pullField Pb (nativeField Pb R s) (nativeRead L))
      (manifoldPull Pb s (chartTransition L R)) L.coord.source := by
  intro x hx
  let θ := chartTransition L R
  have hread : nativeRead R ∘ (θ : M → N) =ᶠ[𝓝 x] nativeRead L := by
    filter_upwards [L.open_source.mem_nhds hx] with p hp
    exact nativeRead_chartTransition h hp
  have hx' : θ x ∈ R.coord.source := chartTransition_mem h hx
  have hdθ : MDifferentiableAt J J θ x :=
    ((chartTransition_smooth h).contMDiffAt (L.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdR := ((nativeRead_smooth R).contMDiffAt (R.open_source.mem_nhds hx')).mdifferentiableAt
    (by simp)
  have hd : mfderiv J Ie (nativeRead L) x =
      (mfderiv J Ie (nativeRead R) (θ x)).comp (mfderiv J J θ x) :=
    (hread.mfderiv_eq (I := J) (I' := Ie)).symm.trans (mfderiv_comp x hdR hdθ)
  let DR : F →L[ℝ] F := mfderiv J Ie (nativeRead R) (θ x)
  let Dθ : F →L[ℝ] F := mfderiv J J θ x
  let DL : F →L[ℝ] F := mfderiv J Ie (nativeRead L) x
  have hd' : DL = DR.comp Dθ := hd
  change Pb.P DL (nativeField Pb R s (nativeRead L x)) = Pb.P Dθ (s (θ x))
  rw [hd', ← nativeRead_chartTransition h hx, Pb.comp]
  have he : Pb.P DR (nativeField Pb R s (nativeRead R (θ x))) = s (θ x) :=
    pull_nativeField Pb R s hx'
  rw [he]

theorem fieldRep_eqGerm_of_eqOn (Pb : PullOp (m + 1) V) {u v : M → V} {O : Set M}
    (hO : IsOpen O) {x : M} (hx : x ∈ O) (he : EqOn u v O) :
    SameJetWithin (range J) (fieldRep Pb u x) (fieldRep Pb v x) (extChartAt J x x) := by
  let e := extChartAt J x
  let y := e x
  have hxy : e.symm y = x := e.left_inv (mem_extChartAt_source x)
  have hy : y ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨mem_extChartAt_target x, show e.symm y ∈ O from hxy.symm ▸ hx⟩
  have hS := chartSet_mem_nhdsWithin x hO hy
  have hh : EqOn (fieldRep Pb u x) (fieldRep Pb v x) (e.target ∩ e.symm ⁻¹' O) := by
    intro z hz
    exact congrArg (Pb.P (frameL x z)) (he (show e.symm z ∈ O from hz.2))
  have hxy' := hh hy
  exact SameJetWithin.of_eventuallyEq (mem_of_superset hS (fun _ hz => hh hz)) hxy'

theorem chartTransition_field_jet (Pb : PullOp (m + 1) V) {L : BChart M} {R : BChart N}
    (h : L.coord.target = R.coord.target) {u : M → V} {v : N → V} {x : M}
    (hx : x ∈ L.coord.source)
    (hu : ContDiffWithinAt ℝ ∞ (nativeField Pb L u) (modelChartTarget L) (nativeRead L x))
    (hv : ContDiffWithinAt ℝ ∞ (nativeField Pb R v) (modelChartTarget L) (nativeRead L x))
    (hj : SameJetWithin (modelChartTarget L) (nativeField Pb L u) (nativeField Pb R v) (nativeRead L x)) :
    SameJetWithin (range J) (fieldRep Pb u x)
      (fieldRep Pb (manifoldPull Pb v (chartTransition L R)) x) (extChartAt J x x) := by
  have hT : UniqueDiffOn ℝ (modelChartTarget L) := fun _ hyn =>
    (modelChartTarget_uniqueMDiffWithinAt L hyn).uniqueDiffWithinAt
  have hp := fieldRep_pull_jet Pb L.open_source (nativeRead_smooth L) (mapsTo_nativeRead_target L)
    hx hT hu hv hj
  have h₁ := fieldRep_eqGerm_of_eqOn Pb L.open_source hx (pull_nativeField Pb L u)
  have h₂ := fieldRep_eqGerm_of_eqOn Pb L.open_source hx (pull_nativeField_across_chart Pb h v)
  exact fun k => (h₁ k).symm.trans ((hp k).trans (h₂ k))

theorem contDiffWithinAt_of_smooth_fieldRep (Pb : PullOp (m + 1) V) {u : M → V}
    {O : Set M} (hO : IsOpen O) (hu : SmoothOn Pb u O) {x : M} (hx : x ∈ O) :
    ContDiffWithinAt ℝ ∞ (fieldRep Pb u x) (range J) (extChartAt J x x) := by
  let e := extChartAt J x
  let y := e x
  have hy : y ∈ e.target ∩ e.symm ⁻¹' O := ⟨mem_extChartAt_target x, by
    change e.symm (e x) ∈ O
    rwa [e.left_inv (mem_extChartAt_source x)]⟩
  have hw := chartSet_mem_nhdsWithin x hO hy
  have hlocal := hu x y hy
  exact hlocal.mono_of_mem_nhdsWithin hw

end LocalCalderon.GlobalN1
