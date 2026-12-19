module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalPatchReg
public import Proof.LocalCalderon.GlobalPatchMetric
public import Proof.LocalCalderon.ProductUCPTranspose
public import Proof.LocalCalderon.Thm21LeavesMag
import Mathlib

/-! # G11, step 2c: the patch operator `J · P_{g,A,q}` is admissible -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

section

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem patchOp_admissible {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) :
    (patchOp c g A q).Admissible (c.U : Set (E n)) := by
  have hU : IsOpen (c.U : Set (E n)) := c.U.isOpen
  have hse : SmoothElliptic (c.U : Set (E n)) (pullMetric g c.φ) :=
    ⟨fun i k => GP.pullMetric_contDiffOn g c i k, fun y hy => GP.pullMetric_posDef g c hy⟩
  have hAc : ∀ i, ContDiffOn ℝ ∞ (fun y => pullForm A c.φ y i) (c.U : Set (E n)) :=
    fun i => GP.pullForm_contDiffOn c hA i
  have hDg : ∀ j k, ContDiffOn ℝ ∞ (fun x => ((Thm21.Dg (pullMetric g c.φ) x j k : ℝ) : ℂ))
      (c.U : Set (E n)) := fun j k => Thm21.contDiffOn_Dg_cplx hse j k
  refine ⟨fun i k => ?_, fun i => ?_, ?_, fun _ => 1, Thm21.Dg (pullMetric g c.φ), contDiffOn_const,
    fun _ _ => one_ne_zero, ⟨fun i k => Thm21.contDiffOn_Dg hse i k, fun x hx => ?_⟩,
    fun x _ => by simp [patchOp, Thm21.magOp]⟩
  · exact hDg i k
  · show ContDiffOn ℝ ∞ (fun x => -(∑ j, Thm21.d1 (fun z => ((Thm21.Dg (pullMetric g c.φ) z j i : ℝ) : ℂ)) j x) -
      2 * Complex.I * ∑ j, ((Thm21.Dg (pullMetric g c.φ) x j i : ℝ) : ℂ) * pullForm A c.φ x j)
      (c.U : Set (E n))
    exact (ContDiffOn.neg (ContDiffOn.sum fun j _ =>
      Thm21.PU.contDiffOn_d1 hU (hDg j i) j)).sub
      (contDiffOn_const.mul (ContDiffOn.sum fun j _ => (hDg j i).mul (hAc j)))
  · have h1 : ContDiffOn ℝ ∞ (fun x => -(Complex.I * ∑ j, ∑ k, Thm21.d1
        (fun z => ((Thm21.Dg (pullMetric g c.φ) z j k : ℝ) : ℂ) * pullForm A c.φ z k) j x) +
        ∑ j, ∑ k, ((Thm21.Dg (pullMetric g c.φ) x j k : ℝ) : ℂ) * pullForm A c.φ x j *
          pullForm A c.φ x k) (c.U : Set (E n)) := by
      refine (contDiffOn_const.mul ?_).neg.add ?_
      · exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
          Thm21.PU.contDiffOn_d1 hU ((hDg j k).mul (hAc k)) j
      · exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
          ((hDg j k).mul (hAc j)).mul (hAc k)
    have h2 : LInfLoc (c.U : Set (E n)) (fun x =>
        ((Thm21.Jg (pullMetric g c.φ) x : ℝ) : ℂ) * (q ∘ c.φ) x) :=
      Thm21.PU.LInfLoc.cmul (GP.lInfLoc hμ c hq)
        (Complex.continuous_ofReal.comp_continuousOn (Thm21.contDiffOn_Jg hse).continuousOn)
    exact Thm21.PU.LInfLoc.add' (Thm21.PU.lInfLoc_of_continuousOn h1.continuousOn) h2
  · have hJ : 0 < Thm21.Jg (pullMetric g c.φ) x := Real.sqrt_pos.2 (hse.2 x hx).det_pos
    exact ((hse.2 x hx).inv).smul hJ

end

end LocalCalderon.Global.G11
