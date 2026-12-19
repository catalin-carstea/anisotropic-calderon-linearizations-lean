module

public import Proof.LocalCalderon.TransportDefs
public import Proof.LocalCalderon.TransportGhost
public import Proof.LocalCalderon.TransportZT
public import Proof.LocalCalderon.TransportMult
public import Proof.LocalCalderon.TransportChart
public import Proof.LocalCalderon.WeakGreenData
import Mathlib

/-! The bridge between `H2Trace` data and the zero-trace datum `ZTM`, and the multiplier
rule on a manifold. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology

section Bridge

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
local notation "J" => 𝓡∂ (m + 1)
local notation "C" => 𝓘(ℝ, ℂ)

theorem contDiffOn_dhk {h : M → ℂ} (hh : ContMDiff J C ∞ h) (p : M) (k : Fin (m + 1)) :
    ContDiffOn ℝ ∞ (dhk h p k) (extChartAt J p).target := by
  have hT := chartTarget_relOpen (n := m + 1) p
  have h1 : ContDiffOn ℝ ∞ (fun z => fderivWithin ℝ (h ∘ (extChartAt J p).symm)
      (extChartAt J p).target z (axis k)) (extChartAt J p).target :=
    ((contDiffOn_comp_symm hh p).fderivWithin hT.uniqueDiffOn (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun z hz => by
    rw [dhk_eq_fderivWithin h p hz k, fderivWithin_target_eq _ p hz]

/-- `H2Trace` data give a zero-trace datum. -/
theorem H2Trace.ztm {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ} (hh : ContMDiff J C ∞ h)
    (hu : H2Trace u Du h) :
    ZTM (fun x => u x - h x) (fun x => Du x - (show TangentSpace J x →L[ℝ] ℂ from mfderiv J C h x)) := by
  intro p
  obtain ⟨hL, hd, hB⟩ := H2Trace.zeroTrace_data hh hu p
  have hT := chartTarget_relOpen (n := m + 1) p
  refine ⟨hL, fun i => ⟨hd i, hB i⟩, fun i j => ?_⟩
  obtain ⟨z, hz⟩ := (hu p).2.1 i |>.2 j
  have h2 := weakPartial_of_contDiffOn hT (contDiffOn_dhk hh p i) j
  exact ⟨_, weakPartial_sub hz h2⟩

/-- A zero-trace datum plus a smooth function gives `H2Trace` data. -/
theorem H2Trace.of_ztm {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ} (hh : ContMDiff J C ∞ h)
    (hz : ZTM (fun x => u x - h x)
      (fun x => Du x - (show TangentSpace J x →L[ℝ] ℂ from mfderiv J C h x))) :
    H2Trace u Du h := by
  intro p
  have hT := chartTarget_relOpen (n := m + 1) p
  have hZ := hz p
  have hLh := localL2_comp_symm hh p
  have hpw : ∀ i, WeakPartial (extChartAt J p).target i
      (fun z => h ((extChartAt J p).symm z)) (dhk h p i) := fun i =>
    ⟨localL2_of_continuousOn (continuousOn_dhk hh p i), hasWeakLineDerivOn_dhk hh p i⟩
  refine ⟨?_, fun i => ⟨?_, fun j => ?_⟩, ?_⟩
  · refine localL2_congr (hZ.localL2.add hLh) (fun y _ => ?_)
    show _ = u ((extChartAt J p).symm y)
    simp
  · have h1 := weakPartial_add (hZ.weakPartial hT i) (hpw i)
    refine weakPartial_congr hT (fun y _ => ?_) (fun y _ => ?_) h1
    · show _ = u ((extChartAt J p).symm y)
      simp
    · show _ = Du ((extChartAt J p).symm y) (frame p y i)
      exact sub_add_cancel (Du ((extChartAt J p).symm y) (frame p y i)) _
  · obtain ⟨z, hz'⟩ := hZ.2.2 i j
    have h1 := weakPartial_add hz' (weakPartial_of_contDiffOn hT (contDiffOn_dhk hh p i) j)
    refine ⟨_, weakPartial_congr hT (fun y _ => ?_) (fun y _ => rfl) h1⟩
    show _ = Du ((extChartAt J p).symm y) (frame p y i)
    exact sub_add_cancel (Du ((extChartAt J p).symm y) (frame p y i)) _
  · exact hZ.byParts 0

/-- Zero-trace data are multiplied by smooth functions. -/
theorem ztm_mul {ρ : M → ℂ} (hρ : ContMDiff J C ∞ ρ) {w : M → ℂ} {A : Form (m + 1) M}
    (h : ZTM w A) :
    ZTM (fun x => ρ x * w x)
      (fun x => ρ x • A x + w x • (show TangentSpace J x →L[ℝ] ℂ from mfderiv J C ρ x)) := by
  intro p
  have hT := chartTarget_relOpen (n := m + 1) p
  have h1 := zt_mul hT (contDiffOn_comp_symm hρ p) (h p)
  refine ZT.congr hT (fun y _ => rfl) (fun i y hy => ?_) h1
  show _ = (ρ ((extChartAt J p).symm y) • A ((extChartAt J p).symm y) +
      w ((extChartAt J p).symm y) • (show TangentSpace J ((extChartAt J p).symm y) →L[ℝ] ℂ from
        mfderiv J C ρ ((extChartAt J p).symm y))) (frame p y i)
  have e : dpart i (ρ ∘ (extChartAt J p).symm) y =
      (show ℂ from mfderiv J C ρ ((extChartAt J p).symm y) (frame p y i)) :=
    (dhk_eq_fderivWithin ρ p hy i).symm
  show (ρ ∘ (extChartAt J p).symm) y * A ((extChartAt J p).symm y) (frame p y i) +
      dpart i (ρ ∘ (extChartAt J p).symm) y * w ((extChartAt J p).symm y) =
    ρ ((extChartAt J p).symm y) * A ((extChartAt J p).symm y) (frame p y i) +
      w ((extChartAt J p).symm y) * (show ℂ from mfderiv J C ρ ((extChartAt J p).symm y) (frame p y i))
  rw [e]
  simp only [Function.comp_apply]
  congr 1
  exact mul_comm _ _

theorem hasMFDerivAt_mul' {f g : M → ℂ} {x : M} {f' g' : TangentSpace J x →L[ℝ] ℂ}
    (hf : HasMFDerivAt J C f x f') (hg : HasMFDerivAt J C g x g') :
    HasMFDerivAt J C (fun y => f y * g y) x (f x • g' + g x • f') := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  have := hf.2.mul hg.2
  have e1 : ∀ k : M → ℂ, writtenInExtChartAt J C x k (extChartAt J x x) = k x := by
    intro k
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id,
      Function.comp_apply, extChartAt_to_inv]
  rw [e1 f, e1 g] at this
  convert this using 1
  · ext z; simp [writtenInExtChartAt]
  · ext v
    rfl

theorem mfderiv_mul' {f g : M → ℂ} {x : M} (hf : MDifferentiableAt J C f x)
    (hg : MDifferentiableAt J C g x) :
    (show TangentSpace J x →L[ℝ] ℂ from mfderiv J C (fun y => f y * g y) x) =
      f x • (show TangentSpace J x →L[ℝ] ℂ from mfderiv J C g x) +
        g x • (show TangentSpace J x →L[ℝ] ℂ from mfderiv J C f x) :=
  (hasMFDerivAt_mul' hf.hasMFDerivAt hg.hasMFDerivAt).mfderiv

theorem ztm_congr {w w' : M → ℂ} {A A' : Form (m + 1) M} (hw : ∀ x, w x = w' x)
    (hA : ∀ x, A x = A' x) (h : ZTM w A) : ZTM w' A' := by
  have e1 : w = w' := funext hw
  have e2 : A = A' := funext hA
  subst e1; subst e2; exact h

end Bridge

end LocalCalderon
