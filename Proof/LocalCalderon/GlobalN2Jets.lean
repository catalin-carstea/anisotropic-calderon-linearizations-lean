module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib

/-! # N2: equality of smooth jets under change of coordinates and contraction -/

@[expose] public section
namespace LocalCalderon.Global.N2

open Filter Set
open scoped ContDiff Topology

variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Equality of all derivatives within a set at the specified point. -/
def SameJetWithin (s : Set X) (f g : X → Y) (x : X) : Prop :=
  ∀ k : ℕ, iteratedFDerivWithin ℝ k f s x = iteratedFDerivWithin ℝ k g s x

namespace SameJetWithin

theorem val {s : Set X} {f g : X → Y} {x : X} (h : SameJetWithin s f g x) : f x = g x := by
  have hv := congrArg (fun F : X [×0]→L[ℝ] Y => F (fun i => Fin.elim0 i)) (h 0)
  simpa only [iteratedFDerivWithin_zero_apply] using hv

theorem of_eventuallyEq {s : Set X} {f g : X → Y} {x : X}
    (h : f =ᶠ[𝓝[s] x] g) (hx : f x = g x) : SameJetWithin s f g x :=
  h.iteratedFDerivWithin_eq hx

theorem congr_set {s t : Set X} {f g : X → Y} {x : X}
    (h : SameJetWithin s f g x) (he : s =ᶠ[𝓝 x] t) : SameJetWithin t f g x := by
  intro k
  rw [← iteratedFDerivWithin_congr_set he k, ← iteratedFDerivWithin_congr_set he k]
  exact h k

theorem restrict_open {s U : Set X} {f g : X → Y} {x : X} (h : SameJetWithin s f g x)
    (hU : IsOpen U) (hx : x ∈ U) : SameJetWithin (U ∩ s) f g x := by
  rw [inter_comm]
  intro k
  rw [iteratedFDerivWithin_inter_open hU hx, iteratedFDerivWithin_inter_open hU hx]
  exact h k

theorem of_restrict_open {s U : Set X} {f g : X → Y} {x : X} (h : SameJetWithin (U ∩ s) f g x)
    (hU : IsOpen U) (hx : x ∈ U) : SameJetWithin s f g x := by
  rw [inter_comm] at h
  intro k
  have hf := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (f := f) (s := s) (n := k) hU hx
  have hg := iteratedFDerivWithin_inter_open (𝕜 := ℝ) (f := g) (s := s) (n := k) hU hx
  exact hf.symm.trans ((h k).trans hg)

theorem comp {s : Set X} {t : Set Y} {F G : Y → Z} {φ : X → Y} {x : X}
    (h : SameJetWithin t F G (φ x))
    (hF : ContDiffWithinAt ℝ ∞ F t (φ x)) (hG : ContDiffWithinAt ℝ ∞ G t (φ x))
    (hφ : ContDiffWithinAt ℝ ∞ φ s x) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hx : x ∈ s) (hst : MapsTo φ s t) : SameJetWithin s (F ∘ φ) (G ∘ φ) x := by
  intro k
  have he : ftaylorSeriesWithin ℝ F t (φ x) = ftaylorSeriesWithin ℝ G t (φ x) :=
    funext h
  rw [iteratedFDerivWithin_comp hF hφ ht hs hx hst (by simp),
    iteratedFDerivWithin_comp hG hφ ht hs hx hst (by simp), he]

theorem congr_comp {s : Set X} {f g : X → Y} {F : Y → Z} {x : X}
    (h : SameJetWithin s f g x) (hF : ContDiff ℝ ∞ F)
    (hf : ContDiffWithinAt ℝ ∞ f s x) (hg : ContDiffWithinAt ℝ ∞ g s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) : SameJetWithin s (F ∘ f) (F ∘ g) x := by
  intro k
  have he : ftaylorSeriesWithin ℝ f s x = ftaylorSeriesWithin ℝ g s x :=
    funext h
  rw [iteratedFDerivWithin_comp hF.contDiffAt.contDiffWithinAt hf uniqueDiffOn_univ hs hx
    (mapsTo_univ _ _) (by simp),
    iteratedFDerivWithin_comp hF.contDiffAt.contDiffWithinAt hg uniqueDiffOn_univ hs hx
      (mapsTo_univ _ _) (by simp), he, h.val]

theorem prod {s : Set X} {f f' : X → Y} {g g' : X → Z} {x : X}
    (hf : SameJetWithin s f f' x) (hg : SameJetWithin s g g' x)
    (hfs : ContDiffWithinAt ℝ ∞ f s x) (hfs' : ContDiffWithinAt ℝ ∞ f' s x)
    (hgs : ContDiffWithinAt ℝ ∞ g s x) (hgs' : ContDiffWithinAt ℝ ∞ g' s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    SameJetWithin s (fun z => (f z, g z)) (fun z => (f' z, g' z)) x := by
  intro k
  have hPair := hfs.prodMk hgs
  have hPair' := hfs'.prodMk hgs'
  have hfst := (ContinuousLinearMap.fst ℝ Y Z).iteratedFDerivWithin_comp_left hPair hs hx (i := k) (by simp)
  have hfst' := (ContinuousLinearMap.fst ℝ Y Z).iteratedFDerivWithin_comp_left hPair' hs hx (i := k) (by simp)
  have hsnd := (ContinuousLinearMap.snd ℝ Y Z).iteratedFDerivWithin_comp_left hPair hs hx (i := k) (by simp)
  have hsnd' := (ContinuousLinearMap.snd ℝ Y Z).iteratedFDerivWithin_comp_left hPair' hs hx (i := k) (by simp)
  apply ContinuousMultilinearMap.ext
  intro v
  refine Prod.ext ?_ ?_
  · exact congrArg (fun F : X [×k]→L[ℝ] Y => F v) (hfst.symm.trans ((hf k).trans hfst'))
  · exact congrArg (fun F : X [×k]→L[ℝ] Z => F v) (hsnd.symm.trans ((hg k).trans hsnd'))

theorem clm_apply {s : Set X} {f g : X → Y} {L : X → Y →L[ℝ] Z} {x : X}
    (h : SameJetWithin s f g x) (hL : ContDiffWithinAt ℝ ∞ L s x)
    (hf : ContDiffWithinAt ℝ ∞ f s x) (hg : ContDiffWithinAt ℝ ∞ g s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    SameJetWithin s (fun z => L z (f z)) (fun z => L z (g z)) x :=
  (SameJetWithin.prod (fun _ => rfl) h hL hL hf hg hs hx).congr_comp
    (contDiff_fst.clm_apply contDiff_snd) (hL.prodMk hf) (hL.prodMk hg) hs hx

/-- Scalar or finite-dimensional reads that separate the fibre also separate jets. -/
theorem of_separating_reads {ι : Type*} {s : Set X} {f g : X → Y} {x : X}
    (L : ι → Y →L[ℝ] Z) (hinj : ∀ a b, (∀ i, L i a = L i b) → a = b)
    (h : ∀ i, SameJetWithin s (L i ∘ f) (L i ∘ g) x)
    (hf : ContDiffWithinAt ℝ ∞ f s x) (hg : ContDiffWithinAt ℝ ∞ g s x)
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) : SameJetWithin s f g x := by
  intro k
  apply ContinuousMultilinearMap.ext
  intro v
  apply hinj
  intro i
  have hh := h i k
  rw [(L i).iteratedFDerivWithin_comp_left hf hs hx (by simp),
    (L i).iteratedFDerivWithin_comp_left hg hs hx (by simp)] at hh
  exact congrArg (fun a : X [×k]→L[ℝ] Z => a v) hh

end SameJetWithin

end LocalCalderon.Global.N2
