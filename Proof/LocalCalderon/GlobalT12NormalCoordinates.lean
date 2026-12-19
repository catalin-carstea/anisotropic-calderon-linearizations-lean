module

public import Proof.LocalCalderon.GlobalT12NormalSlice
public import Proof.LocalCalderon.GlobalCapChart
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import Mathlib

/-! # T12: the vertical slice estimate in the Euclidean boundary model -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
open LocalCalderon.Global.Cap

variable {n : ℕ} [NeZero n]

/-- The product coordinates with height first and the tangential plane second. -/
def normalSplit (n : ℕ) [NeZero n] : (ℝ × Zt n) ≃L[ℝ] E n :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ (Zt n)).trans (splitL n).symm

theorem normalSplit_apply (p : ℝ × Zt n) :
    normalSplit n p = (p.2 : E n) + p.1 • axis (0 : Fin n) := rfl

/-- A vertical interval times a portion of the tangential plane. -/
def normalBox (I : Set ℝ) (U : Set (Zt n)) : Set (E n) :=
  (normalSplit n).symm ⁻¹' (I ×ˢ U)

theorem isOpen_normalBox {I : Set ℝ} {U : Set (Zt n)}
    (hI : IsOpen I) (hU : IsOpen U) : IsOpen (normalBox I U) :=
  (hI.prod hU).preimage (normalSplit n).symm.continuous

private theorem memLp_comp_equiv_restrict
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) {μ : Measure E} [μ.IsAddHaarMeasure] {ν : Measure F} [ν.IsAddHaarMeasure]
    {u : F → ℝ} {S : Set F} (hu : MemLp u 2 (ν.restrict S)) :
    MemLp (u ∘ e) 2 (μ.restrict (e ⁻¹' S)) := by
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  apply MemLp.comp_of_map _ e.continuous.measurable.aemeasurable
  change MemLp u 2 (Measure.map e.toHomeomorph (μ.restrict (e.toHomeomorph ⁻¹' S)))
  rw [← e.toHomeomorph.measurableEmbedding.restrict_map]
  change MemLp u 2 ((μ.map e).restrict S)
  rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) ν, Measure.restrict_smul]
  exact hu.smul_measure_nnreal

/-- Apply the vertical slice estimate directly in the chart axes. Only the derivative in
direction `axis 0` is required to be square integrable up to the face. -/
theorem memLp_normalBox {r : ℝ} (hr : 0 < r) {U : Set (Zt n)} (hU : IsOpen U)
    {u : E n → ℝ} {D : E n → E n →L[ℝ] ℝ}
    (hD : TauCeti.HasWeakFDerivOn volume
      ⟨normalBox (Ioo 0 r) U, isOpen_normalBox isOpen_Ioo hU⟩ u D)
    (hg : MemLp (fun x => D x (axis 0)) 2 (volume.restrict (normalBox (Ioo 0 r) U)))
    (hu : MemLp u 2 (volume.restrict (normalBox (Ioo (r / 2) r) U))) :
    MemLp u 2 (volume.restrict (normalBox (Ioo 0 r) U)) := by
  let e := normalSplit n
  let ν : Measure (Zt n) := Measure.addHaar
  let μ : Measure (ℝ × Zt n) := (volume : Measure ℝ).prod ν
  have he₀ : e (1, 0) = axis (0 : Fin n) := by simp [e, normalSplit_apply]
  have he (I : Set ℝ) : e ⁻¹' normalBox I U = I ×ˢ U := by
    ext p
    change e.symm (e p) ∈ I ×ˢ U ↔ _
    rw [e.symm_apply_apply]
  have hmap : MapsTo e (Ioo 0 r ×ˢ U) (normalBox (Ioo 0 r) U) := fun x hx =>
    (Set.ext_iff.mp (he (Ioo 0 r)) x).2 hx
  have hcomp := hD.comp_continuousLinearEquiv_of_isAddHaarMeasure (μ := μ) e
    (U := ⟨Ioo 0 r ×ˢ U, isOpen_Ioo.prod hU⟩) hmap
  have hLine := hcomp.hasWeakLineDerivOn ((1 : ℝ), (0 : Zt n))
  have hLine' : TauCeti.HasWeakLineDerivOn μ ⟨Ioo 0 r ×ˢ U, isOpen_Ioo.prod hU⟩
      (u ∘ e) (fun x => D (e x) (axis 0)) (1, 0) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he₀] using hLine
  have hg' := memLp_comp_equiv_restrict (μ := μ) e hg
  have hu' := memLp_comp_equiv_restrict (μ := μ) e hu
  rw [he] at hg' hu'
  have hfinal := memLp_comp_equiv_restrict (μ := (volume : Measure (E n))) e.symm
    (memLp_of_normal_slice ν hr hU hLine' hg' hu')
  simpa [Function.comp_def, normalBox, e] using hfinal

end LocalCalderon.Global.T12
