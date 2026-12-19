module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalPatchMetric
import Mathlib

/-! # G3: transplanting a test function from a patch to the manifold -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section Test

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- The function `ψ` read on `M` through the patch, extended by zero. -/
def GP.testFn (c : CoordPatch n M) (ψ : E n → ℂ) : M → ℂ :=
  (c.φ '' (c.U : Set (E n))).indicator (ψ ∘ c.ψ)

theorem GP.testFn_apply (c : CoordPatch n M) (ψ : E n → ℂ) {y : E n} (hy : y ∈ (c.U : Set (E n))) :
    GP.testFn c ψ (c.φ y) = ψ y := by
  simp [GP.testFn, Set.indicator_of_mem (show c.φ y ∈ c.φ '' (c.U : Set (E n)) from ⟨y, hy, rfl⟩),
    c.left_inv y hy]

theorem GP.testFn_eq_zero (c : CoordPatch n M) (ψ : E n → ℂ) {x : M}
    (hx : x ∉ c.φ '' tsupport ψ) : GP.testFn c ψ x = 0 := by
  by_cases hxU : x ∈ c.φ '' (c.U : Set (E n))
  · obtain ⟨y, hy, rfl⟩ := hxU
    rw [GP.testFn_apply c ψ hy]
    exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨y, h, rfl⟩)
  · simp [GP.testFn, hxU]

variable [T2Space M]

theorem GP.isCompact_image_tsupport (c : CoordPatch n M) {ψ : E n → ℂ} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ (c.U : Set (E n))) : IsCompact (c.φ '' tsupport ψ) :=
  hc.isCompact.image_of_continuousOn (c.smooth.continuousOn.mono hs)

theorem GP.tsupport_testFn (c : CoordPatch n M) {ψ : E n → ℂ} (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ (c.U : Set (E n))) : tsupport (GP.testFn c ψ) ⊆ c.φ '' tsupport ψ :=
  closure_minimal (fun x hx => by
    by_contra h; exact hx (GP.testFn_eq_zero c ψ h)) (GP.isCompact_image_tsupport c hc hs).isClosed

theorem GP.contMDiff_testFn (c : CoordPatch n M) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (c.U : Set (E n))) :
    ContMDiff J Cc ∞ (GP.testFn c ψ) := by
  have hK := GP.isCompact_image_tsupport c hc hs
  have hOn : ContMDiffOn J Cc ∞ (ψ ∘ c.ψ) (c.φ '' (c.U : Set (E n))) :=
    hψ.contMDiff.comp_contMDiffOn c.inv_smooth
  intro x
  by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
  · refine (hOn.contMDiffAt (c.isOpen_image.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [c.isOpen_image.mem_nhds hx] with z hz
    exact Set.indicator_of_mem hz _
  · have hxK : x ∉ c.φ '' tsupport ψ := fun h => hx (image_mono hs h)
    refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with z hz
    exact GP.testFn_eq_zero c ψ hz

theorem GP.mfderiv_testFn (c : CoordPatch n M) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (c.U : Set (E n))) {y : E n}
    (hy : y ∈ (c.U : Set (E n))) (k : Fin n) :
    (mfderiv J Cc (GP.testFn c ψ) (c.φ y) (mfderiv Ie J c.φ y (axis k)) : ℂ) =
      fderiv ℝ ψ y (axis k) := by
  have hv := (GP.contMDiff_testFn c hψ hc hs) (c.φ y)
  have hφ : MDifferentiableAt Ie J c.φ y :=
    ((c.smooth y hy).contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := Ie) (I' := J) (I'' := Cc) y
    (hv.mdifferentiableAt (by simp)) hφ
  have h2 : (GP.testFn c ψ ∘ c.φ) =ᶠ[𝓝 y] ψ := by
    filter_upwards [c.U.isOpen.mem_nhds hy] with z hz using GP.testFn_apply c ψ hz
  have h3 : mfderiv Ie Cc (GP.testFn c ψ ∘ c.φ) y = mfderiv Ie Cc ψ y := h2.mfderiv_eq
  have h4 : mfderiv Ie Cc ψ y = fderiv ℝ ψ y := mfderiv_eq_fderiv
  have := congrArg (fun L : E n →L[ℝ] ℂ => L (axis k)) (h1.symm.trans (h3.trans h4))
  exact this

end Test

end LocalCalderon.Global
