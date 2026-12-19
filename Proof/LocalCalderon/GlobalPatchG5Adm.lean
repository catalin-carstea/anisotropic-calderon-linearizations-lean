module

public import Proof.LocalCalderon.ProductUCPTranspose
public import Proof.LocalCalderon.Thm21LeavesMag
import Mathlib

/-! # G5: the magnetic operator is admissible -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Topology ENNReal

section Adm

variable {n : ℕ}

theorem GP.contDiffOn_inv_entry {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i j) U := by
  have hdet := Thm21.contDiffOn_det_of_entries hg.1
  have : ∀ x ∈ U, (g x)⁻¹ i j = ((g x).det)⁻¹ * (g x).adjugate i j := by
    intro x hx
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  refine ContDiffOn.congr ?_ this
  exact (hdet.inv fun x hx => (hg.2 x hx).det_pos.ne').mul (Thm21.contDiffOn_adjugate_entry hg.1 i j)

theorem GP.magOp_admissible {U : Set (E n)} (hU : IsOpen U) {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    {q : E n → ℂ} (hq : LInfLoc U q) : (Thm21.magOp g A q).Admissible U := by
  have hJ : ContDiffOn ℝ ∞ (fun x => ((Thm21.Jg g x : ℝ) : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (Thm21.contDiffOn_Jg hg)
  have hD := fun j k => Thm21.contDiffOn_Dg_cplx hg j k
  have hd1 : ∀ j k, ContDiffOn ℝ ∞ (Thm21.d1 (fun z => ((Thm21.Dg g z j k : ℝ) : ℂ)) j) U :=
    fun j k => Thm21.PU.contDiffOn_d1 hU (hD j k) j
  have hDA : ∀ j k, ContDiffOn ℝ ∞ (fun z => ((Thm21.Dg g z j k : ℝ) : ℂ) * A z k) U :=
    fun j k => (hD j k).mul (hA k)
  have hdDA : ∀ j k, ContDiffOn ℝ ∞ (Thm21.d1 (fun z => ((Thm21.Dg g z j k : ℝ) : ℂ) * A z k) j) U :=
    fun j k => Thm21.PU.contDiffOn_d1 hU (hDA j k) j
  refine ⟨fun i k => hD i k, fun k => ?_, ?_, fun x => (Thm21.Jg g x : ℂ),
    fun x => (g x)⁻¹, hJ, fun x hx => ?_, ⟨fun i j => GP.contDiffOn_inv_entry hg i j,
      fun x hx => (hg.2 x hx).inv⟩, fun x hx => ?_⟩
  · show ContDiffOn ℝ ∞ (fun x => -(∑ j, Thm21.d1 (fun z => ((Thm21.Dg g z j k : ℝ) : ℂ)) j x) -
      2 * Complex.I * ∑ j, ((Thm21.Dg g x j k : ℝ) : ℂ) * A x j) U
    refine (ContDiffOn.sum fun j _ => hd1 j k).neg.sub ?_
    exact contDiffOn_const.mul (ContDiffOn.sum fun j _ => (hD j k).mul (hA j))
  · have hS : ContDiffOn ℝ ∞ (fun x => -(Complex.I * ∑ j, ∑ k,
        Thm21.d1 (fun z => ((Thm21.Dg g z j k : ℝ) : ℂ) * A z k) j x) +
        (∑ j, ∑ k, ((Thm21.Dg g x j k : ℝ) : ℂ) * A x j * A x k)) U := by
      refine (contDiffOn_const.mul (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
        hdDA j k)).neg.add ?_
      exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ((hD j k).mul (hA j)).mul (hA k)
    exact Thm21.PU.LInfLoc.add' (Thm21.PU.lInfLoc_of_continuousOn hS.continuousOn)
      (Thm21.PU.LInfLoc.cmul hq hJ.continuousOn)
  · intro h
    have h1 : ((Thm21.Jg g x : ℝ) : ℂ) = 0 := h
    have h' : Thm21.Jg g x = 0 := Complex.ofReal_eq_zero.mp h1
    exact (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne' h'
  · ext i k
    simp [Thm21.magOp, Thm21.Dg, Thm21.cplx, Matrix.smul_apply]

end Adm

end LocalCalderon.Global
