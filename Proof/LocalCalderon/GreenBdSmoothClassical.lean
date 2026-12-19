module

public import Proof.LocalCalderon.GreenBdSmoothJet
public import Proof.LocalCalderon.Sobolev
public import Proof.LocalCalderon.Thm21Defs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff ENNReal

variable {n : ℕ}

theorem jet_two_eq (w : E n → ℂ) (i j : Fin n) (z : E n) :
    jet w 2 ![i, j] z = fderiv ℝ (fderiv ℝ w) z (axis i) (axis j) := by
  have := iteratedFDeriv_two_apply (𝕜 := ℝ) w z (fun l : Fin 2 => axis (![i, j] l))
  simpa [jet] using this

theorem jet_one_eq (w : E n → ℂ) (i : Fin n) (z : E n) :
    jet w 1 ![i] z = fderiv ℝ w z (axis i) := by
  have := iteratedFDeriv_one_apply (𝕜 := ℝ) (f := w) (x := z) (m := fun l : Fin 1 => axis (![i] l))
  simpa [jet] using this

theorem jet_zero_eq (w : E n → ℂ) (z : E n) : jet w 0 (fun j => (j.elim0 : Fin n)) z = w z := by
  simp [jet]

/-- A smooth function in `H²_loc` solving a continuous-coefficient equation almost everywhere
solves it classically. -/
theorem classical_eq_of_h2 {Ω : Opens (E n)} {N : Op n} (hNa : ∀ i k, ContinuousOn (fun x => N.a x i k) Ω)
    (hNb : ∀ i, ContinuousOn (fun x => N.b x i) Ω) (hNc : ContinuousOn N.c Ω)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hH : H2Loc Ω u Du D2u)
    (heq : ∀ᵐ y ∂volume.restrict (Ω : Set (E n)), N.jet u Du D2u y = 0) :
    ∀ x ∈ (Ω : Set (E n)), N.app u x = 0 := by
  have hd1 : ContDiffOn ℝ ∞ (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (m := ∞) (by simp)
  have hd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ u)) Ω :=
    hd1.fderiv_of_isOpen Ω.isOpen (m := ∞) (by simp)
  have hDu : Du =ᵐ[volume.restrict (Ω : Set (E n))] fderiv ℝ u :=
    hH.1.2.2.ae_eq_fderiv
      (hd1.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
      (fun x hx => (hu.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have hD2u : D2u =ᵐ[volume.restrict (Ω : Set (E n))] fderiv ℝ (fderiv ℝ u) :=
    (hH.2.2.congr_ae hDu).ae_eq_fderiv
      (hd2.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
      (fun x hx => (hd1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp))
  have hae : N.jet u Du D2u =ᵐ[volume.restrict (Ω : Set (E n))] N.app u := by
    filter_upwards [hDu, hD2u] with y h1 h2
    simp only [Op.jet, Op.app, h1, h2]
  have hcont : ContinuousOn (N.app u) Ω := by
    unfold Op.app Op.jet
    refine ContinuousOn.add (ContinuousOn.add ?_ ?_) (hNc.mul hu.continuousOn)
    · refine (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ => ?_).neg
      exact (hNa i k).mul
        (((hd2.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const))
    · exact continuousOn_finsetSum _ fun i _ => (hNb i).mul
        (hd1.continuousOn.clm_apply continuousOn_const)
  have h3 : N.app u =ᵐ[volume.restrict (Ω : Set (E n))] fun _ => (0 : ℂ) := by
    filter_upwards [hae, heq] with y h1 h2
    rw [← h1]; exact h2
  have h0 := Measure.eqOn_open_of_ae_eq h3 Ω.isOpen hcont continuousOn_const
  exact fun x hx => h0 hx

end LocalCalderon.Thm21.GB.SM
