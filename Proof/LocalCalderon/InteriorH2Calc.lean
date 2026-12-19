module

public import Proof.LocalCalderon.Thm21Defs
public import TauCeti.Analysis.Sobolev.Mollification.Friedrichs
import Mathlib

/-! Calculus toolbox for the interior `H²` regularity of admissible operators: coordinate
derivatives `d1`, integration by parts for compactly supported `C¹` functions, mollifier
derivatives. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ComplexConjugate

variable {n : ℕ}

/-- Mollification by a real kernel. -/
abbrev mol (ρ : E n → ℝ) (g : E n → ℂ) : E n → ℂ :=
  ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

theorem conv_d1 {ρ : E n → ℝ} (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) {g : E n → ℂ}
    (hg : LocallyIntegrable g volume) (k : Fin n) :
    d1 (mol ρ g) k = mol (d1 ρ k) g := by
  funext x
  exact hρc.fderiv_convolution_left_apply _ hρ hg x (axis k)

theorem contDiff_mol {ρ : E n → ℝ} (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    {g : E n → ℂ} (hg : LocallyIntegrable g volume) : ContDiff ℝ ∞ (mol ρ g) :=
  hρc.contDiff_convolution_left _ hρ hg

theorem hasCompactSupport_d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    (hf : HasCompactSupport f) (k : Fin n) : HasCompactSupport (d1 f k) :=
  hf.fderiv_apply (𝕜 := ℝ) (axis k)

theorem contDiff_d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    {N : ℕ∞} (hf : ContDiff ℝ (N + 1) f) (k : Fin n) : ContDiff ℝ N (d1 f k) := by
  unfold d1
  exact (hf.fderiv_right (m := N) le_rfl).clm_apply contDiff_const

theorem contDiff_d1_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    (hf : ContDiff ℝ ∞ f) (k : Fin n) : ContDiff ℝ ∞ (d1 f k) := by
  unfold d1
  exact (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem d1_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E n → F} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    d1 (fun z => f z + g z) k x = d1 f k x + d1 g k x := by
  unfold d1; rw [(hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv]; rfl

theorem d1_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E n → F} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    d1 (fun z => f z - g z) k x = d1 f k x - d1 g k x := by
  unfold d1; rw [(hf.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv]; rfl

theorem d1_mul {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : E n → 𝔸} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    d1 (fun z => f z * g z) k x = d1 f k x * g x + f x * d1 g k x := by
  unfold d1; rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]; simp [mul_comm]; ring_nf

theorem d1_const_mul {g : E n → ℂ} {x : E n} (c : ℂ) (k : Fin n) :
    d1 (fun z => c * g z) k x = c * d1 g k x := by
  unfold d1
  by_cases hg : DifferentiableAt ℝ g x
  · rw [(hg.hasFDerivAt.const_mul c).fderiv]; simp
  · by_cases hc : c = 0
    · simp [hc]
    · have : ¬ DifferentiableAt ℝ (fun z => c * g z) x := fun h => hg (by
        have := h.const_mul c⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ hc] using this)
      rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt this]; simp

theorem d1_ofReal {r : E n → ℝ} {x : E n} (hr : DifferentiableAt ℝ r x) (k : Fin n) :
    d1 (fun z => (r z : ℂ)) k x = ((d1 r k x : ℝ) : ℂ) := by
  unfold d1
  have := (Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt).fderiv
  simpa [Function.comp_def] using congrArg (fun L => L (axis k)) this

theorem d1_real_mul {r : E n → ℝ} {g : E n → ℂ} {x : E n}
    (hr : DifferentiableAt ℝ r x) (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    d1 (fun z => (r z : ℂ) * g z) k x = ((d1 r k x : ℝ) : ℂ) * g x + (r x : ℂ) * d1 g k x := by
  have hr' : DifferentiableAt ℝ (fun z => (r z : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hr
  rw [d1_mul hr' hg, d1_ofReal hr]

theorem d1_conj {g : E n → ℂ} {x : E n} (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    d1 (fun z => conj (g z)) k x = conj (d1 g k x) := by
  unfold d1
  have := (Complex.conjCLE.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  simpa [Function.comp_def] using congrArg (fun L => L (axis k)) this

/-- Integration by parts for a `C¹` function against a compactly supported `C¹` function. -/
theorem ibp {f g : E n → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (k : Fin n) :
    ∫ x, f x * d1 g k x = - ∫ x, d1 f k x * g x := by
  have hf' : Continuous (d1 f k) := (contDiff_d1 (N := 0) (by simpa using hf) k).continuous
  have hg' : Continuous (d1 g k) := (contDiff_d1 (N := 0) (by simpa using hg) k).continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => (hf.differentiable one_ne_zero) x) (fun x _ => (hg.differentiable one_ne_zero) x)
  · exact (hf'.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  · exact (hf.continuous.mul hg').integrable_of_hasCompactSupport (hgc.fderiv_apply (𝕜 := ℝ) _).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left

end LocalCalderon.Thm21.IH
