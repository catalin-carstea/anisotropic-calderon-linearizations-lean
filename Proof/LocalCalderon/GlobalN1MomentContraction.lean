module

public import Proof.LocalCalderon.GlobalN1WeightedSlices
import Mathlib

/-! # Contraction of the leading phase and Laplace moments -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Matrix
open scoped ContDiff Matrix.Norms.Operator

variable {m : ℕ}

namespace Collar

theorem tangentialDensity_entry_jet (C : Collar m) (x : Fin m → ℝ) (i j : Fin m) (k : ℕ) :
    iteratedDeriv k (fun t => (WeightedJet.tangentialDensity (C.h x t) i j : ℂ)) 0 =
      (iteratedDeriv k (WeightedJet.tangentialDensity ∘ C.h x) 0 i j : ℂ) := by
  let L := Complex.ofRealCLM.comp (matrixEntry i j)
  exact iteratedDeriv_clm_apply L ((C.contDiffAt_weightedTangent x).of_le (by simp))

theorem tangentialDensity_contraction_jet (C D : Collar m) (x ξ : Fin m → ℝ) (k : ℕ) :
    let ΔG := iteratedDeriv k (WeightedJet.tangentialDensity ∘ C.h x) 0 -
      iteratedDeriv k (WeightedJet.tangentialDensity ∘ D.h x) 0
    (∑ j, ∑ i,
      (iteratedDeriv k (fun t => (WeightedJet.tangentialDensity (C.h x t) i j : ℂ)) 0 -
        iteratedDeriv k (fun t => (WeightedJet.tangentialDensity (D.h x t) i j : ℂ)) 0) *
        (Complex.I * (ξ i : ℂ)) * (Complex.I * ((-ξ) j : ℂ))) =
      ((ξ ⬝ᵥ (ΔG *ᵥ ξ) : ℝ) : ℂ) := by
  dsimp only
  simp only [tangentialDensity_entry_jet, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Matrix.sub_apply, Complex.ofReal_sub, Pi.neg_apply, Complex.ofReal_neg,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  linear_combination
    -(↑((iteratedDeriv k (WeightedJet.tangentialDensity ∘ C.h x) 0) i j) -
      ↑((iteratedDeriv k (WeightedJet.tangentialDensity ∘ D.h x) 0) i j)) *
      (ξ i : ℂ) * (ξ j : ℂ) * Complex.I_sq

theorem contDiffAt_weightedMagnetic (C : Collar m) (x : Fin m → ℝ) (j : Fin m) :
    ContDiffAt ℝ ∞ (C.weightedMagneticSlice x j) 0 := by
  unfold weightedMagneticSlice
  exact ContDiffAt.sum fun i _ =>
    (Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      ((matrixEntry i j).contDiff.contDiffAt.comp 0 (C.contDiffAt_weightedTangent x))).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i).contDiff.contDiffAt.comp 0
        (C.contDiff_a_slice x).contDiffAt)

theorem magnetic_contraction (C : Collar m) (x ξ : Fin m → ℝ) (t : ℝ) :
    (∑ j, (2 * (ξ j : ℂ)) * C.weightedMagneticSlice x j t) =
      2 * ∑ i, C.a x t i * ((WeightedJet.tangentialDensity (C.h x t) *ᵥ ξ) i : ℝ) := by
  simp only [weightedMagneticSlice, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem magnetic_contraction_jet (C : Collar m) (x ξ : Fin m → ℝ) (n : ℕ) :
    (∑ j, (2 * (ξ j : ℂ)) * iteratedDeriv n (C.weightedMagneticSlice x j) 0) =
      iteratedDeriv n (fun t => 2 * ∑ i, C.a x t i *
        ((WeightedJet.tangentialDensity (C.h x t) *ᵥ ξ) i : ℝ)) 0 := by
  rw [← show (fun t => ∑ j, (2 * (ξ j : ℂ)) * C.weightedMagneticSlice x j t) = _ from
    funext (C.magnetic_contraction x ξ)]
  have hs (j : Fin m) : ContDiffAt ℝ n
      (fun t => (2 * (ξ j : ℂ)) * C.weightedMagneticSlice x j t) 0 :=
    contDiffAt_const.mul ((C.contDiffAt_weightedMagnetic x j).of_le (by simp))
  rw [iteratedDeriv_fun_sum (fun j _ => hs j)]
  exact Finset.sum_congr rfl fun j _ =>
    (iteratedDeriv_const_mul _ ((C.contDiffAt_weightedMagnetic x j).of_le (by simp))).symm

/-- The sum of the principal, magnetic and electric Laplace moments is the
normalized coefficient times the common density and the common Laplace scale. -/
theorem leadingMoment_of_modal_contraction {C D : Collar m} {k : ℕ} (hk : 0 < k)
    {x : Fin m → ℝ} (h : C.JetsBelow D k x) (ξ : Fin m → ℝ) (hξ : ξ ≠ 0) :
    let ρ := Real.sqrt (ξ ⬝ᵥ ((C.h x 0)⁻¹ *ᵥ ξ))
    let J := WeightedJet.normalDensity (C.h x 0)
    let ΔN := iteratedDeriv k (WeightedJet.normalDensity ∘ C.h x) 0 -
      iteratedDeriv k (WeightedJet.normalDensity ∘ D.h x) 0
    let ΔG := iteratedDeriv k (WeightedJet.tangentialDensity ∘ C.h x) 0 -
      iteratedDeriv k (WeightedJet.tangentialDensity ∘ D.h x) 0
    let ΔA := fun j => iteratedDeriv (k - 1) (C.weightedMagneticSlice x j) 0 -
      iteratedDeriv (k - 1) (D.weightedMagneticSlice x j) 0
    let ΔQ := if 2 ≤ k then iteratedDeriv (k - 2) (C.weightedElectricSlice x) 0 -
      iteratedDeriv (k - 2) (D.weightedElectricSlice x) 0 else 0
    ((ρ ^ 2 * ΔN + ξ ⬝ᵥ (ΔG *ᵥ ξ) : ℝ) : ℂ) / (2 * (ρ : ℂ)) ^ (k + 1) +
      (∑ j, (2 * (ξ j : ℂ)) * ΔA j) / (2 * (ρ : ℂ)) ^ k + ΔQ / (2 * (ρ : ℂ)) ^ (k - 1) =
      ((J : ℂ) / (2 * (ρ : ℂ)) ^ (k - 1)) * C.leadingMoment D k x ξ := by
  let ρ := Real.sqrt (ξ ⬝ᵥ ((C.h x 0)⁻¹ *ᵥ ξ))
  let J := WeightedJet.normalDensity (C.h x 0)
  let p : ℂ := 2 * (ρ : ℂ)
  have hpos := ((C.h_pos x 0 le_rfl).inv).dotProduct_mulVec_pos hξ
  have hρ : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hJ : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (C.h_pos x 0 le_rfl).det_pos).ne'
  have hp : p ≠ 0 := mul_ne_zero (by norm_num) hρ
  have ha : (∑ j, (2 * (ξ j : ℂ)) * (iteratedDeriv (k - 1) (C.weightedMagneticSlice x j) 0 -
      iteratedDeriv (k - 1) (D.weightedMagneticSlice x j) 0)) =
      iteratedDeriv (k - 1) (fun t => 2 * ∑ i, C.a x t i *
        ((WeightedJet.tangentialDensity (C.h x t) *ᵥ ξ) i : ℝ)) 0 -
      iteratedDeriv (k - 1) (fun t => 2 * ∑ i, D.a x t i *
        ((WeightedJet.tangentialDensity (D.h x t) *ᵥ ξ) i : ℝ)) 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, magnetic_contraction_jet]
  have he : (if 2 ≤ k then iteratedDeriv (k - 2) (C.weightedElectricSlice x) 0 -
      iteratedDeriv (k - 2) (D.weightedElectricSlice x) 0 else 0) =
      if 2 ≤ k then iteratedDeriv (k - 2) (C.weightedPotentialSlice x) 0 -
        iteratedDeriv (k - 2) (D.weightedPotentialSlice x) 0 else 0 := by
    by_cases hh : 2 ≤ k
    · simpa only [hh, ite_true] using h.weightedElectric_diff (n := k - 2) (by omega)
    · simp [hh]
  dsimp only
  rw [ha, he]
  unfold leadingMoment
  dsimp only
  let ΔN := iteratedDeriv k (WeightedJet.normalDensity ∘ C.h x) 0 -
    iteratedDeriv k (WeightedJet.normalDensity ∘ D.h x) 0
  let ΔG := iteratedDeriv k (WeightedJet.tangentialDensity ∘ C.h x) 0 -
    iteratedDeriv k (WeightedJet.tangentialDensity ∘ D.h x) 0
  let G : ℂ := ↑(ρ ^ 2 * ΔN + ξ ⬝ᵥ (ΔG *ᵥ ξ) : ℝ)
  let A := iteratedDeriv (k - 1) (fun t => 2 * ∑ i, C.a x t i *
      ((WeightedJet.tangentialDensity (C.h x t) *ᵥ ξ) i : ℝ)) 0 -
    iteratedDeriv (k - 1) (fun t => 2 * ∑ i, D.a x t i *
      ((WeightedJet.tangentialDensity (D.h x t) *ᵥ ξ) i : ℝ)) 0
  let Q := if 2 ≤ k then iteratedDeriv (k - 2) (C.weightedPotentialSlice x) 0 -
    iteratedDeriv (k - 2) (D.weightedPotentialSlice x) 0 else 0
  change G / p ^ (k + 1) + A / p ^ k + Q / p ^ (k - 1) =
    (J / p ^ (k - 1)) * (G / (4 * (ρ : ℂ) ^ 2 * J) + A / (p * J) + Q / J)
  have h₁ : p ^ (k + 1) = p ^ (k - 1) * p ^ 2 := by
    rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
  have h₂ : p ^ k = p ^ (k - 1) * p := by
    simpa only [show k - 1 + 1 = k by omega, pow_one] using (pow_add p (k - 1) 1)
  rw [h₁, h₂]
  have hscale : (4 * (ρ : ℂ) ^ 2) = p ^ 2 := by dsimp [p]; ring
  rw [hscale]
  field_simp [hp, hJ]

end Collar
end LocalCalderon.GlobalN1
