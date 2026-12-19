module

public import Proof.LocalCalderon.GlobalN1Principal
import Mathlib

/-! # Complex coefficients determined by real squared test amplitudes -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set MeasureTheory Filter
open scoped ContDiff Topology

variable {m : ℕ}

theorem eqOn_zero_of_complex_squared_test_pairings {V : Set (E m)} (hV : IsOpen V)
    {D : E m → ℂ} (hD : ContinuousOn D V)
    (htests : ∀ a : E m → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ V →
      (∫ z in V, (a z : ℂ)^2 * D z) = 0) : EqOn D 0 V := by
  have hint (a : E m → ℝ) (ha : ContDiff ℝ ∞ a) (hac : HasCompactSupport a) (haV : tsupport a ⊆ V) :
      IntegrableOn (fun z => (a z : ℂ)^2 * D z) V := by
    let f : E m → ℂ := fun z => (a z : ℂ)^2 * D z
    have hc : Continuous f := by
      apply continuous_iff_continuousAt.mpr
      intro z
      by_cases hz : z ∈ V
      · exact ((Complex.continuous_ofReal.comp ha.continuous).continuousAt.pow 2).mul
          (hD.continuousAt (hV.mem_nhds hz))
      · have hnt : z ∉ tsupport a := fun hz' => hz (haV hz')
        refine (show ContinuousAt (fun _ : E m => (0 : ℂ)) z from continuousAt_const).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds hnt] with x hx
        simp [f, image_eq_zero_of_notMem_tsupport hx]
    have hs : HasCompactSupport f :=
      hac.mono' (fun _ hz => subset_tsupport _ (fun hh => hz (by simp [f, hh])))
    exact (hc.integrable_of_hasCompactSupport hs).integrableOn
  have hRe : EqOn (fun z => (D z).re) 0 V := by
    refine eqOn_of_squared_test_pairings hV Subset.rfl
      (Complex.continuous_re.comp_continuousOn hD) continuousOn_const ?_
    intro a ha hac haV
    have h := congrArg Complex.re (htests a ha hac haV)
    have h' := (integral_re (hint a ha hac haV)).trans h
    simpa [← Complex.ofReal_pow, Complex.mul_re] using h'
  have hIm : EqOn (fun z => (D z).im) 0 V := by
    refine eqOn_of_squared_test_pairings hV Subset.rfl
      (Complex.continuous_im.comp_continuousOn hD) continuousOn_const ?_
    intro a ha hac haV
    have h := congrArg Complex.im (htests a ha hac haV)
    have h' := (integral_im (hint a ha hac haV)).trans h
    simpa [← Complex.ofReal_pow, Complex.mul_im] using h'
  intro z hz
  exact Complex.ext (hRe hz) (hIm hz)

end LocalCalderon.GlobalN1
