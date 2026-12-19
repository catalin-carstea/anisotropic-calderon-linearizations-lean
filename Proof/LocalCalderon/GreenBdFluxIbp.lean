/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

-- Adapted from TauCeti/Analysis/PDE/EnergyForm/WeakDivergence.lean (Tau Ceti).

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace

namespace LocalCalderon.Thm21.GB

open TauCeti TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- **Integration by parts against a flux with weak divergence.** Let the energy density of `a`
be essentially bounded on `Ω`, let `u ∈ H¹(Ω)`, and suppose that for every `i` the flux
component `Fᵢ = ∑ⱼ aⁱʲ ∂ⱼu` has the weak derivative `dᵢ ∈ L²(Ω)` along the `i`-th coordinate
vector `eᵢ`. Then for every `v ∈ H¹₀(Ω)`,

`∫_Ω ⟨∇v, a ∇u⟩ = ∫_Ω (-∑ᵢ dᵢ) v`. -/
theorem green_energyFormH1_eq_setIntegral_neg_sum_of_hasWeakLineDerivOn
    (hcoeff : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega))
    {u : W1p mu Omega 2} {d : ι → Lp ℝ 2 (mu.restrict Omega)}
    (hd : ∀ i, HasWeakLineDerivOn mu Omega
      (fun x ↦ ∑ j, a x i j * ⟪W1p.gradient u x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ) (d i)
      (EuclideanSpace.basisFun ι ℝ i))
    (v : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, (-∑ i, d i x) * W1p.value (v : W1p mu Omega 2) x ∂mu := by
  set e := EuclideanSpace.basisFun ι ℝ
  set g : Lp ℝ 2 (mu.restrict Omega) := -∑ i, d i
  have hg : ∀ᵐ x ∂mu.restrict Omega, g x = -∑ i, d i x :=
    Lp.coeFn_neg_ae_eq_of_ae_eq (Lp.coeFn_fun_finsetSum Finset.univ d)
  have key := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction (b := 0) (c := 0)
    hcoeff g u).2 fun φ ↦ ?_
  · rw [key v]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient u x) ∂mu
      = ∫ x in Omega, ∑ i, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (e i) •
          ∑ j, a x i j * ⟪W1p.gradient u x, e j⟫_ℝ ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx, ← sum_inner_mul_matrixBilinearForm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_mul, (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
          inner_gradient_left]
        congr 1
        exact matrixBilinearForm_basisFun_left i (W1p.gradient u x)
    _ = ∑ i, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (e i) •
          ∑ j, a x i j * ⟪W1p.gradient u x, e j⟫_ℝ ∂mu := by
        rw [integral_finsetSum _ fun i _ ↦
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hd i).locallyIntegrableOn φ
            (e i)).restrict]
        exact Finset.sum_congr rfl fun i _ ↦
          setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (e i)
    _ = ∑ i, -∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • d i x ∂mu :=
        Finset.sum_congr rfl fun i _ ↦ ((hasWeakLineDerivOn_iff_testFunction.1 (hd i)).2.2.2 φ)
    _ = ∑ i, ∫ x in Omega, -((φ : EuclideanSpace ℝ ι → ℝ) x • d i x) ∂mu :=
        Finset.sum_congr rfl fun i _ ↦ by rw [integral_neg, setIntegral_smul_eq_integral_smul φ]
    _ = ∫ x in Omega, ∑ i, -((φ : EuclideanSpace ℝ ι → ℝ) x • d i x) ∂mu :=
        (integral_finsetSum _ fun i _ ↦
          (φ.integrable_smul (hd i).locallyIntegrableOn_deriv).restrict.neg).symm
    _ = ∫ x in Omega, g x * φ x ∂mu := by
        refine integral_congr_ae ?_
        filter_upwards [hg] with x hx
        simp only [hx, smul_eq_mul, Finset.sum_neg_distrib, neg_mul, Finset.sum_mul, mul_comm]

end LocalCalderon.Thm21.GB
