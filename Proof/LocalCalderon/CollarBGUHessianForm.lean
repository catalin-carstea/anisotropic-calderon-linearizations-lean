module

public import Proof.LocalCalderon.CollarBGUDistanceJets
import Proof.LocalCalderon.CollarBGUHessianVanishing
import TauCeti.Analysis.Calculus.IteratedFDeriv.Bilinear.Basic
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter TauCeti TauCeti.Manifold
open scoped ContDiff Topology Matrix
variable {n : ℕ}

local instance hess_dual_normed (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
local instance hess_dual_space (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
local instance hess_form_normed (n : ℕ) :
    NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance
local instance hess_form_space (n : ℕ) :
    NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

local instance hess_end_normed (n : ℕ) : NormedAddCommGroup (E n →L[ℝ] E n) := inferInstance
local instance hess_end_space (n : ℕ) : NormedSpace ℝ (E n →L[ℝ] E n) := inferInstance
local instance hess_gamma_normed (n : ℕ) :
    NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E n) := inferInstance
local instance hess_gamma_space (n : ℕ) :
    NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E n) := inferInstance
local instance hess_contract_normed (n : ℕ) :
    NormedAddCommGroup ((E n →L[ℝ] E n →L[ℝ] E n) →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :=
  inferInstance
local instance hess_contract_space (n : ℕ) :
    NormedSpace ℝ ((E n →L[ℝ] E n →L[ℝ] E n) →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) :=
  inferInstance

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- Apply a covector to the output of an operator-valued bilinear form. -/
def hessChristoffelContraction (n : ℕ) :
    (E n →L[ℝ] ℝ) →L[ℝ] (E n →L[ℝ] E n →L[ℝ] E n) →L[ℝ]
      E n →L[ℝ] E n →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ (E n) (E n →L[ℝ] E n) (E n →L[ℝ] ℝ)).comp
    (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ)

/-- The covariant Hessian, minus twice the metric, as a field of bilinear forms. -/
def hessDefect (G : GMetric n) (f : E n → ℝ) (y : E n) :
    E n →L[ℝ] E n →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ f) y -
    hessChristoffelContraction n (fderiv ℝ f y) (christoffelSecondKind (gcl G) y) -
    (2 : ℝ) • gcl G y

theorem hessDefect_apply (G : GMetric n) (f : E n → ℝ) {y : E n} (hf : ContDiffAt ℝ 2 f y)
    (u v : E n) :
    hessDefect G f y u v = covHess G.g f y (fun i => u i) (fun i => v i) - 2 * gIn G.g y u v := by
  change fderiv ℝ (fderiv ℝ f) y u v -
    fderiv ℝ f y (christoffelSecondKind (gcl G) y u v) - 2 * gcl G y u v = _
  rw [christoffelSecondKind_gcl, gcl_apply, fderiv_fderiv_apply_axes hf,
    apply_eq_sum_axis (fderiv ℝ f y) (chr G.g y u v)]
  simp only [covHess, chr_apply, d1, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem contDiff_christoffel_global (G : GMetric n) :
    ContDiff ℝ ∞ (christoffelSecondKind (gcl G)) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    contDiffAt_christoffelSecondKind (m := ∞) (n := ∞) (contDiff_gcl G).contDiffAt
      (by simp) (gcl_nondeg G y)

theorem hessDefect_contDiffAt (G : GMetric n) (f : E n → ℝ) (y : E n)
    (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (hessDefect G f) y := by
  have h₁ : ContDiffAt ℝ ∞ (fderiv ℝ f) y := hf.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) y := h₁.fderiv_right (by simp)
  have h₃ : ContDiffAt ℝ ∞
      (fun q => hessChristoffelContraction n (fderiv ℝ f q) (christoffelSecondKind (gcl G) q)) y :=
    (((hessChristoffelContraction n).contDiff.contDiffAt).comp y h₁).clm_apply
      (contDiff_christoffel_global G).contDiffAt
  exact (h₂.sub h₃).sub ((contDiff_gcl G).contDiffAt.const_smul (2 : ℝ))

/-- A second derivative bound on the defect uses metric jets up to two,
Christoffel jets up to two, and squared-distance jets up to four. -/
theorem hessDefect_second_jet_le (G : GMetric n) (f : E n → ℝ) (y : E n)
    (hf : ContDiffAt ℝ ∞ f y) (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ j, 1 ≤ j → j ≤ 4 → ‖iteratedFDeriv ℝ j f y‖ ≤ A)
    (hΓ : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (christoffelSecondKind (gcl G)) y‖ ≤ B)
    (hG : ‖iteratedFDeriv ℝ 2 (gcl G) y‖ ≤ C) :
    ‖iteratedFDeriv ℝ 2 (hessDefect G f) y‖ ≤ A + 4 * A * B + 2 * C := by
  let T := hessChristoffelContraction n
  have hT : ‖T‖ ≤ 1 := by
    unfold T hessChristoffelContraction
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      simpa only [one_mul] using mul_le_mul (ContinuousLinearMap.norm_compL_le _ _ _ _)
        (ContinuousLinearMap.norm_compL_le _ _ _ _)
        (norm_nonneg (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ)) zero_le_one)
  have h₁ : ContDiffAt ℝ 2 (fderiv ℝ f) y := hf.fderiv_right (by simp)
  have h₂ : ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ f)) y :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have h₃ : ContDiffAt ℝ 2 (christoffelSecondKind (gcl G)) y :=
    ((contDiff_christoffel_global G).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  let g := fun x => T (fderiv ℝ f x) (christoffelSecondKind (gcl G) x)
  have hg : ContDiffAt ℝ 2 g y := (T.contDiff.contDiffAt.comp y h₁).clm_apply h₃
  have hgb : ‖iteratedFDeriv ℝ 2 g y‖ ≤ 4 * A * B := by
    refine (T.norm_iteratedFDeriv_le_of_bilinear_of_contDiffAt h₁ h₃ (n := 2) le_rfl).trans ?_
    have hh i (hi : i ∈ Finset.range (2 + 1)) : i ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hsum := Finset.sum_le_sum (s := Finset.range (2 + 1)) fun i hi => by
      have hF' : ‖iteratedFDeriv ℝ i (fderiv ℝ f) y‖ ≤ A := by
        rw [norm_iteratedFDeriv_fderiv]
        exact hF _ (by omega) (by have := hh i hi; omega)
      have hΓ' := hΓ (2 - i) (by omega)
      exact (show ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i (fderiv ℝ f) y‖ *
          ‖iteratedFDeriv ℝ (2 - i) (christoffelSecondKind (gcl G)) y‖ ≤
          ((2 : ℕ).choose i : ℝ) * A * B by gcongr)
    have hsum' := mul_le_mul_of_nonneg_left hsum (norm_nonneg T)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose] at hsum'
    norm_num at hsum'
    have hAB : 0 ≤ (4 : ℝ) * A * B := by positivity
    exact hsum'.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hT hAB)
  have hD : iteratedFDeriv ℝ 2 (hessDefect G f) y =
      iteratedFDeriv ℝ 2 (fderiv ℝ (fderiv ℝ f)) y - iteratedFDeriv ℝ 2 g y -
      (2 : ℝ) • iteratedFDeriv ℝ 2 (gcl G) y := by
    have hc : ContDiffAt ℝ 2 (gcl G) y := ((contDiff_gcl G).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
    change iteratedFDeriv ℝ 2 ((fderiv ℝ (fderiv ℝ f) - g) - (2 : ℝ) • gcl G) y = _
    have hsub := iteratedFDeriv_sub_apply
      (f := fderiv ℝ (fderiv ℝ f) - g) (g := (2 : ℝ) • gcl G)
      (h₂.sub hg) (hc.const_smul (2 : ℝ))
    have hh := iteratedFDeriv_sub_apply h₂ hg
    have hsmul := iteratedFDeriv_const_smul_apply (a := (2 : ℝ)) hc
    exact hsub.trans (by rw [hh, hsmul])
  rw [hD]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ hgb)) ?_)
  · rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hF 4 (by norm_num) le_rfl
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left hG (by norm_num)

end LocalCalderon.Thm21.Geom.BG
