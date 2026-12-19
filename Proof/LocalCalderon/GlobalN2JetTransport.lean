module

public import Proof.LocalCalderon.GlobalN2Jets
public import Proof.LocalCalderon.GlobalCapField
import Mathlib

/-! # N2: chart independence of the boundary matching jets -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Filter Set Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

private theorem chartSet_open_half (p : M) {O : Set M} (hO : IsOpen O) :
    ∃ U : Set (E n), IsOpen U ∧
      (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O = U ∩ range J := by
  let e := extChartAt J p
  let W := (J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target
  have hW : IsOpen W := (chartAt (EuclideanHalfSpace n) p).open_target.preimage (J).continuous_symm
  have he : e.target = W ∩ range J := extChartAt_target J p
  obtain ⟨U, hU, hEq⟩ :=
    continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := J) p) O hO
  refine ⟨U ∩ W, hU.inter hW, ?_⟩
  rw [inter_comm e.target, hEq, he, inter_assoc]

/-- Equality of jets in the chart at the point implies equality in every chart containing it.
The fields carry the natural linear pullback specified by `Pb`. -/
theorem field_jet_change_chart (Pb : PullOp n V) {u v : M → V} {O : Set M} (hO : IsOpen O)
    (hu : SmoothOn Pb u O) (hv : SmoothOn Pb v O) {x : M} (hx : x ∈ O)
    (p : M) (hpx : x ∈ (extChartAt J p).source)
    (hjets : SameJetWithin (range J) (fieldRep Pb u x) (fieldRep Pb v x) (extChartAt J x x)) :
    SameJetWithin (range J) (fieldRep Pb u p) (fieldRep Pb v p) (extChartAt J p x) := by
  let e := extChartAt J p
  let f := extChartAt J x
  let y := e x
  let z := f x
  let S := e.target ∩ e.symm ⁻¹' (O ∩ f.source)
  let T := f.target ∩ f.symm ⁻¹' O
  let φ := f ∘ e.symm
  have hO' : IsOpen (O ∩ f.source) := hO.inter (isOpen_extChartAt_source x)
  have hxO' : x ∈ O ∩ f.source := ⟨hx, mem_extChartAt_source x⟩
  have hy : y ∈ S := ⟨e.map_source hpx, by
    change e.symm (e x) ∈ O ∩ f.source
    rwa [e.left_inv hpx]⟩
  have hz : z ∈ T := ⟨mem_extChartAt_target x, by
    change f.symm (f x) ∈ O
    rwa [f.left_inv hxO'.2]⟩
  have hyφ : φ y = z := congrArg f (e.left_inv hpx)
  have hmap : MapsTo φ S T := by
    intro a ha
    have hsf := f.map_source ha.2.2
    refine ⟨hsf, ?_⟩
    change f.symm (f (e.symm a)) ∈ O
    rw [f.left_inv ha.2.2]
    exact ha.2.1
  have hφ : ContDiffOn ℝ ∞ φ S := by
    have hfs : ContMDiffOn J Ie ∞ f f.source := by
      change ContMDiffOn J Ie ∞ (extChartAt J x) (extChartAt J x).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    have h := (contMDiffOn_iff.mp hfs).2 p (0 : E n)
    have h' : ContDiffOn ℝ ∞ φ (e.target ∩ e.symm ⁻¹' f.source) := by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_source,
        preimage_univ, inter_univ, Function.id_comp] using h
    exact h'.mono fun _ ha => ⟨ha.1, ha.2.2⟩
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_chartSet p hO'
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_chartSet x hO
  obtain ⟨U₁, hU₁, hU₁eq⟩ := chartSet_open_half (n := n) p hO'
  obtain ⟨U₂, hU₂, hU₂eq⟩ := chartSet_open_half (n := n) x hO
  change S = U₁ ∩ range J at hU₁eq
  change T = U₂ ∩ range J at hU₂eq
  have hyU : y ∈ U₁ := (hU₁eq ▸ hy).1
  have hzU : z ∈ U₂ := (hU₂eq ▸ hz).1
  have hj : SameJetWithin T (fieldRep Pb u x) (fieldRep Pb v x) z := by
    rw [hU₂eq]
    exact hjets.restrict_open hU₂ hzU
  have hj' : SameJetWithin T (fieldRep Pb u x) (fieldRep Pb v x) (φ y) := hyφ.symm ▸ hj
  have hu' : ContDiffWithinAt ℝ ∞ (fieldRep Pb u x) T (φ y) := hu x _ (hmap hy)
  have hv' : ContDiffWithinAt ℝ ∞ (fieldRep Pb v x) T (φ y) := hv x _ (hmap hy)
  have hc := hj'.comp hu' hv' (hφ y hy) hT hS hy hmap
  let L : E n → V →L[ℝ] V := fun a => Pb.P (fderivWithin ℝ φ S a)
  have hLs : ContDiffOn ℝ ∞ L S := Pb.smooth.comp_contDiffOn (hφ.fderivWithin hS (by simp))
  have hcu : ContDiffOn ℝ ∞ (fieldRep Pb u x ∘ φ) S := (hu x).comp hφ hmap
  have hcv : ContDiffOn ℝ ∞ (fieldRep Pb v x ∘ φ) S := (hv x).comp hφ hmap
  have hn := hc.clm_apply (hLs y hy) (hcu y hy) (hcv y hy) hS hy
  have hread (s : M → V) (a : E n) (ha : a ∈ S) :
      L a (fieldRep Pb s x (φ a)) = fieldRep Pb s p a := by
    have haa : a ∈ range J := extChartAt_target_subset_range p ha.1
    have hfs : e.symm a ∈ (extChartAt J x).source := ha.2.2
    have hfd : MDifferentiableAt J Ie f (e.symm a) :=
      mdifferentiableAt_extChartAt (I := J) (by rwa [extChartAt_source] at hfs)
    have hD := mfderiv_comp_mfderivWithin a hfd
      (mdifferentiableWithinAt_extChartAt_symm ha.1)
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr ((J).uniqueDiffOn a haa))
    have hW := fderivWithin_of_mem_nhdsWithin (chartSet_mem_nhdsWithin p hO' ha)
      ((J).uniqueDiffOn a haa) (hφ.differentiableOn (by simp) a ha)
    let A : E n →L[ℝ] E n := mfderiv J Ie f (e.symm a)
    have hL : fderivWithin ℝ φ S a = A.comp (frameL p a) := by
      rw [← hW, ← mfderivWithin_eq_fderivWithin', hD]
      rfl
    change Pb.P (fderivWithin ℝ φ S a) (fieldRep Pb s x (f (e.symm a))) =
      Pb.P (frameL p a) (s (e.symm a))
    rw [hL, Pb.comp, show Pb.P A (fieldRep Pb s x (f (e.symm a))) = s (e.symm a)
      from pull_fieldRep Pb s x ha.2.2]
  have hEq (s : M → V) : SameJetWithin S (fun a => L a ((fieldRep Pb s x ∘ φ) a)) (fieldRep Pb s p) y :=
    SameJetWithin.of_eventuallyEq (mem_of_superset self_mem_nhdsWithin fun a ha => hread s a ha)
      (hread s y hy)
  have hs : SameJetWithin S (fieldRep Pb u p) (fieldRep Pb v p) y :=
    fun k => (hEq u k).symm.trans ((hn k).trans (hEq v k))
  rw [hU₁eq] at hs
  exact hs.of_restrict_open hU₁ hyU

theorem field_jet_at_from_reads (Pb : PullOp n V) {u v : M → V} {O : Set M}
    (hO : IsOpen O) (hu : SmoothOn Pb u O) (hv : SmoothOn Pb v O) {x : M} (hx : x ∈ O)
    {ι Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : ι → V →L[ℝ] Z) (hinj : ∀ a b, (∀ i, L i a = L i b) → a = b)
    (h : ∀ i, SameJetWithin (range J) (L i ∘ fieldRep Pb u x) (L i ∘ fieldRep Pb v x)
      (extChartAt J x x)) :
    SameJetWithin (range J) (fieldRep Pb u x) (fieldRep Pb v x) (extChartAt J x x) := by
  let e := extChartAt J x
  let y := e x
  let T := e.target ∩ e.symm ⁻¹' O
  have hy : y ∈ T := ⟨mem_extChartAt_target x, by
    change e.symm (e x) ∈ O
    rwa [e.left_inv (mem_extChartAt_source x)]⟩
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_chartSet x hO
  obtain ⟨U, hU, hEq⟩ := chartSet_open_half (n := n) x hO
  change T = U ∩ range J at hEq
  have hyU : y ∈ U := (hEq ▸ hy).1
  have h' (i : ι) : SameJetWithin T (L i ∘ fieldRep Pb u x) (L i ∘ fieldRep Pb v x) y :=
    hEq.symm ▸ (h i).restrict_open hU hyU
  have hh := SameJetWithin.of_separating_reads L hinj h' (hu x _ hy) (hv x _ hy) hT hy
  rw [hEq] at hh
  exact hh.of_restrict_open hU hyU

end LocalCalderon.Global.N2
