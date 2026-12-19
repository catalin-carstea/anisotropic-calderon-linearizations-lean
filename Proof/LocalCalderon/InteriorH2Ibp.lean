module

public import Proof.LocalCalderon.InteriorH2Setup
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! Integration by parts against complex test functions for weak derivatives. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem integrable_mul_cs {u : E n → ℂ} {V : Set (E n)} (hu : LocallyIntegrableOn u V volume)
    {X : E n → ℂ} (hX : Continuous X) (hXc : HasCompactSupport X) (hXV : tsupport X ⊆ V) :
    Integrable (fun x => u x * X x) volume := by
  have hK : IsCompact (tsupport X) := hXc
  have h1 : IntegrableOn u (tsupport X) volume := (hu.mono_set hXV).integrableOn_isCompact hK
  have h2 := h1.mul_continuousOn hX.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport X) ?_).1 h2
  intro x hx
  exact subset_tsupport X (right_ne_zero_of_mul hx)

theorem ibp_weak {V : TopologicalSpace.Opens (E n)} {u u' : E n → ℂ} {v : E n}
    (h : TauCeti.HasWeakLineDerivOn volume V u u' v) {θ : E n → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V) :
    ∫ x, u x * fderiv ℝ θ x v = -∫ x, u' x * θ x := by
  have hu := h.locallyIntegrableOn
  have hu' := h.locallyIntegrableOn_deriv
  have hiff := (TauCeti.hasWeakLineDerivOn_iff (μ := volume) (Ω := V) (v := v) (u := u) (u' := u')
    hu hu').1 h
  -- real and imaginary parts of the test function
  have hRe : ContDiff ℝ ∞ (fun x => (θ x).re) := Complex.reCLM.contDiff.comp hθ
  have hIm : ContDiff ℝ ∞ (fun x => (θ x).im) := Complex.imCLM.contDiff.comp hθ
  have sRe : HasCompactSupport (fun x => (θ x).re) := hθc.comp_left (g := Complex.re) (by simp)
  have sIm : HasCompactSupport (fun x => (θ x).im) := hθc.comp_left (g := Complex.im) (by simp)
  have tRe : tsupport (fun x => (θ x).re) ⊆ V := (closure_mono (fun x hx => by
    intro h0; apply hx; simp [h0])).trans hθV
  have tIm : tsupport (fun x => (θ x).im) ⊆ V := (closure_mono (fun x hx => by
    intro h0; apply hx; simp [h0])).trans hθV
  have e1 := hiff _ hRe sRe tRe
  have e2 := hiff _ hIm sIm tIm
  have dθ : ∀ x, DifferentiableAt ℝ θ x := fun x => (hθ.differentiable (by simp)) x
  have lRe : ∀ x, lineDeriv ℝ (fun x => (θ x).re) x v = (fderiv ℝ θ x v).re := by
    intro x
    have hd : HasFDerivAt (fun x => (θ x).re) (Complex.reCLM.comp (fderiv ℝ θ x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (dθ x).hasFDerivAt
    rw [(hd.differentiableAt).lineDeriv_eq_fderiv, hd.fderiv]
    simp
  have lIm : ∀ x, lineDeriv ℝ (fun x => (θ x).im) x v = (fderiv ℝ θ x v).im := by
    intro x
    have hd : HasFDerivAt (fun x => (θ x).im) (Complex.imCLM.comp (fderiv ℝ θ x)) x :=
      Complex.imCLM.hasFDerivAt.comp x (dθ x).hasFDerivAt
    rw [(hd.differentiableAt).lineDeriv_eq_fderiv, hd.fderiv]
    simp
  simp only [lRe, lIm, Complex.real_smul] at e1 e2
  -- integrability
  have cdθ : Continuous (fun x => fderiv ℝ θ x v) :=
    (hθ.continuous_fderiv (by simp)).clm_apply continuous_const
  have sdθ : HasCompactSupport (fun x => fderiv ℝ θ x v) := by
    have := (hθc.fderiv (𝕜 := ℝ))
    exact this.comp_left (g := fun L : E n →L[ℝ] ℂ => L v) (by simp)
  have tdθ : tsupport (fun x => fderiv ℝ θ x v) ⊆ V :=
    (closure_minimal (fun x hx => tsupport_fderiv_subset ℝ
      (subset_tsupport _ (fun h0 => (show fderiv ℝ θ x v ≠ 0 from hx) (by simp [h0])))) (isClosed_tsupport θ)).trans hθV
  have tcomp : ∀ (X : E n → ℂ) (g : ℂ → ℂ), g 0 = 0 → tsupport (fun x => g (X x)) ⊆ tsupport X :=
    fun X g hg => closure_mono (fun x hx h0 => hx (by simp [h0, hg]))
  have ccomp : ∀ (X : E n → ℂ) (g : ℂ → ℂ), g 0 = 0 → HasCompactSupport X →
      HasCompactSupport (fun x => g (X x)) := fun X g hg hX => hX.comp_left hg
  -- pieces
  set X1 : E n → ℂ := fun x => (((fderiv ℝ θ x v).re : ℝ) : ℂ) with hX1
  set X2 : E n → ℂ := fun x => (((fderiv ℝ θ x v).im : ℝ) : ℂ) with hX2
  set Y1 : E n → ℂ := fun x => (((θ x).re : ℝ) : ℂ) with hY1
  set Y2 : E n → ℂ := fun x => (((θ x).im : ℝ) : ℂ) with hY2
  have g1 : ∀ z : ℂ, (fun w : ℂ => ((w.re : ℝ) : ℂ)) 0 = 0 := by simp
  have g2 : ∀ z : ℂ, (fun w : ℂ => ((w.im : ℝ) : ℂ)) 0 = 0 := by simp
  have cX1 : Continuous X1 := Complex.continuous_ofReal.comp (Complex.continuous_re.comp cdθ)
  have cX2 : Continuous X2 := Complex.continuous_ofReal.comp (Complex.continuous_im.comp cdθ)
  have cY1 : Continuous Y1 := Complex.continuous_ofReal.comp (Complex.continuous_re.comp hθ.continuous)
  have cY2 : Continuous Y2 := Complex.continuous_ofReal.comp (Complex.continuous_im.comp hθ.continuous)
  have iX1 := integrable_mul_cs hu cX1 (ccomp _ (fun w => ((w.re : ℝ) : ℂ)) (by simp) sdθ)
    ((tcomp _ (fun w => ((w.re : ℝ) : ℂ)) (by simp)).trans tdθ)
  have iX2 := integrable_mul_cs hu cX2 (ccomp _ (fun w => ((w.im : ℝ) : ℂ)) (by simp) sdθ)
    ((tcomp _ (fun w => ((w.im : ℝ) : ℂ)) (by simp)).trans tdθ)
  have iY1 := integrable_mul_cs hu' cY1 (ccomp _ (fun w => ((w.re : ℝ) : ℂ)) (by simp) hθc)
    ((tcomp _ (fun w => ((w.re : ℝ) : ℂ)) (by simp)).trans hθV)
  have iY2 := integrable_mul_cs hu' cY2 (ccomp _ (fun w => ((w.im : ℝ) : ℂ)) (by simp) hθc)
    ((tcomp _ (fun w => ((w.im : ℝ) : ℂ)) (by simp)).trans hθV)
  have l1 : ∫ x, u x * fderiv ℝ θ x v =
      (∫ x, u x * X1 x) + Complex.I * ∫ x, u x * X2 x := by
    rw [← integral_const_mul, ← integral_add iX1 (iX2.const_mul Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hX1, hX2]
    conv_lhs => rw [← Complex.re_add_im (fderiv ℝ θ x v)]
    ring
  have l2 : ∫ x, u' x * θ x = (∫ x, u' x * Y1 x) + Complex.I * ∫ x, u' x * Y2 x := by
    rw [← integral_const_mul, ← integral_add iY1 (iY2.const_mul Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hY1, hY2]
    conv_lhs => rw [← Complex.re_add_im (θ x)]
    ring
  have m1 : ∫ x, u x * X1 x = -∫ x, u' x * Y1 x := by
    have := e1
    simp only [hX1, hY1]
    rw [show (fun x => u x * (((fderiv ℝ θ x v).re : ℝ) : ℂ)) =
      fun x => (((fderiv ℝ θ x v).re : ℝ) : ℂ) * u x from funext fun x => mul_comm _ _,
      show (fun x => u' x * (((θ x).re : ℝ) : ℂ)) =
      fun x => (((θ x).re : ℝ) : ℂ) * u' x from funext fun x => mul_comm _ _]
    exact this
  have m2 : ∫ x, u x * X2 x = -∫ x, u' x * Y2 x := by
    have := e2
    simp only [hX2, hY2]
    rw [show (fun x => u x * (((fderiv ℝ θ x v).im : ℝ) : ℂ)) =
      fun x => (((fderiv ℝ θ x v).im : ℝ) : ℂ) * u x from funext fun x => mul_comm _ _,
      show (fun x => u' x * (((θ x).im : ℝ) : ℂ)) =
      fun x => (((θ x).im : ℝ) : ℂ) * u' x from funext fun x => mul_comm _ _]
    exact this
  rw [l1, l2, m1, m2]; ring

end LocalCalderon.Thm21.IH
