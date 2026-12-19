module

public import Proof.LocalCalderon.GlobalPatchG3Alg
import Mathlib

/-! # G3, integration by parts for complex test functions and for `magOp` -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions

section Ibp

variable {n : ℕ}

theorem GP.integrable_mul_cts {U : Set (E n)} {f T : E n → ℂ}
    (hf : LocallyIntegrableOn f U volume) (hT : Continuous T) (hc : HasCompactSupport T)
    (hs : tsupport T ⊆ U) : Integrable (fun x => T x * f x) := by
  have h1 : IntegrableOn f (tsupport T) volume := hf.integrableOn_compact_subset hs hc
  have h2 : IntegrableOn (fun x => T x * f x) (tsupport T) volume :=
    h1.continuousOn_mul hT.continuousOn hc
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport T)]
  · exact h2
  · intro x hx
    exact subset_tsupport _ (by simpa using left_ne_zero_of_mul hx)

theorem GP.weak_ibp_complex {U : Opens (E n)} {w D : E n → ℂ} {k : Fin n}
    (h : TauCeti.HasWeakLineDerivOn volume U w D (axis k)) {T : E n → ℂ}
    (hT : ContDiff ℝ ∞ T) (hc : HasCompactSupport T) (hs : tsupport T ⊆ U) :
    ∫ x, fderiv ℝ T x (axis k) * w x = -∫ x, T x * D x := by
  have hw := h.locallyIntegrableOn
  have hD := h.locallyIntegrableOn_deriv
  have hre : ContDiff ℝ ∞ (fun x => (T x).re) := Complex.reCLM.contDiff.comp hT
  have him : ContDiff ℝ ∞ (fun x => (T x).im) := Complex.imCLM.contDiff.comp hT
  have hsupp : ∀ (L : ℂ →L[ℝ] ℝ), HasCompactSupport (fun x => L (T x)) ∧
      tsupport (fun x => L (T x)) ⊆ U := fun L =>
    ⟨hc.comp_left (map_zero L), (closure_mono (fun x hx => by
      simpa using fun h0 => hx (by simp [h0]))).trans hs⟩
  rw [TauCeti.hasWeakLineDerivOn_iff hw hD] at h
  have h1 := h _ hre (hsupp Complex.reCLM).1 (hsupp Complex.reCLM).2
  have h2 := h _ him (hsupp Complex.imCLM).1 (hsupp Complex.imCLM).2
  have hTd : ∀ x, DifferentiableAt ℝ T x := fun x => hT.differentiable (by simp) x
  have hlr : ∀ x, lineDeriv ℝ (fun x => (T x).re) x (axis k) = (fderiv ℝ T x (axis k)).re := fun x => by
    have hd : DifferentiableAt ℝ (fun x => (T x).re) x := Complex.reCLM.differentiableAt.comp x (hTd x)
    rw [hd.lineDeriv_eq_fderiv]
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis k))
      ((Complex.reCLM.hasFDerivAt.comp x (hTd x).hasFDerivAt).fderiv) |>.trans (by simp)
  have hli : ∀ x, lineDeriv ℝ (fun x => (T x).im) x (axis k) = (fderiv ℝ T x (axis k)).im := fun x => by
    have hd : DifferentiableAt ℝ (fun x => (T x).im) x := Complex.imCLM.differentiableAt.comp x (hTd x)
    rw [hd.lineDeriv_eq_fderiv]
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis k))
      ((Complex.imCLM.hasFDerivAt.comp x (hTd x).hasFDerivAt).fderiv) |>.trans (by simp)
  let φr : 𝓓(U, ℝ) := ⟨_, hre, (hsupp Complex.reCLM).1, (hsupp Complex.reCLM).2⟩
  let φi : 𝓓(U, ℝ) := ⟨_, him, (hsupp Complex.imCLM).1, (hsupp Complex.imCLM).2⟩
  have hφr : (φr : E n → ℝ) = fun x => (T x).re := rfl
  have hφi : (φi : E n → ℝ) = fun x => (T x).im := rfl
  have i1 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hw φr (axis k)
  have i2 := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hw φi (axis k)
  have i3 : Integrable (fun x => (T x).re • D x) := by
    have := φr.integrable_smul hD; exact this
  have i4 : Integrable (fun x => (T x).im • D x) := by
    have := φi.integrable_smul hD; exact this
  rw [hφr] at i1; rw [hφi] at i2
  simp only [hlr, hli] at i1 i2 h1 h2
  have e1 : ∀ x, fderiv ℝ T x (axis k) * w x = (fderiv ℝ T x (axis k)).re • w x +
      Complex.I • ((fderiv ℝ T x (axis k)).im • w x) := fun x => by
    conv_lhs => rw [← Complex.re_add_im (fderiv ℝ T x (axis k))]
    simp only [Complex.real_smul, smul_eq_mul]; ring
  have e2 : ∀ x, T x * D x = (T x).re • D x + Complex.I • ((T x).im • D x) := fun x => by
    conv_lhs => rw [← Complex.re_add_im (T x)]
    simp only [Complex.real_smul, smul_eq_mul]; ring
  simp only [e1, e2]
  have i2' : Integrable (fun x => Complex.I • (((fderiv ℝ T x (axis k)).im) • w x)) := i2.smul Complex.I
  have i4' : Integrable (fun x => Complex.I • (((T x).im) • D x)) := i4.smul Complex.I
  rw [integral_add i1 i2', integral_add i3 i4', integral_smul,
    integral_smul, h1, h2, smul_neg]
  abel

theorem GP.contDiff_indicator {U : Set (E n)} (hU : IsOpen U) {T : E n → ℂ} {K : Set (E n)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hT : ContDiffOn ℝ ∞ T U) (hz : ∀ z ∉ K, T z = 0) :
    ContDiff ℝ ∞ (U.indicator T) ∧ HasCompactSupport (U.indicator T) ∧
      tsupport (U.indicator T) ⊆ K := by
  have hsup : tsupport (U.indicator T) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    by_contra hxK
    exact hx (by
      by_cases hxU : x ∈ U
      · simp [hxU, hz x hxK]
      · simp [hxU])
  refine ⟨?_, hK.of_isClosed_subset (isClosed_tsupport _) hsup, hsup⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hzU : z ∈ U
  · exact ((hT.contDiffAt (hU.mem_nhds hzU))).congr_of_eventuallyEq
      (by filter_upwards [hU.mem_nhds hzU] with y hy using Set.indicator_of_mem hy T)
  · have hzK : z ∉ K := fun h => hzU (hKU h)
    refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℂ)) ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    by_cases hyU : y ∈ U
    · simp [hyU, hz y hy]
    · simp [hyU]

end Ibp

end LocalCalderon.Global
