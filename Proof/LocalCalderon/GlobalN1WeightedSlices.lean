module

public import Proof.LocalCalderon.GlobalN1JetInduction
import Proof.LocalCalderon.GlobalN1BNormal
import Mathlib

/-! # Finite-order agreement of weighted coefficients in a normal collar -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Matrix
open scoped ContDiff Matrix.Norms.Operator

variable {m : ℕ}

theorem iteratedDeriv_clm_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {f : ℝ → X} {t : ℝ}
    {n : ℕ} (hf : ContDiffAt ℝ n f t) :
    iteratedDeriv n (L ∘ f) t = L (iteratedDeriv n f t) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  exact congrArg (fun D : ℝ [×n]→L[ℝ] Y => D (fun _ => (1 : ℝ)))
    (L.iteratedFDeriv_comp_left hf le_rfl)

def matrixEntry (i j : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A => A i j
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

namespace Collar

def weightedMagneticSlice (C : Collar m) (x : Fin m → ℝ) (j : Fin m) (t : ℝ) : ℂ :=
  ∑ i, (WeightedJet.tangentialDensity (C.h x t) i j : ℂ) * C.a x t i

def weightedPotentialSlice (C : Collar m) (x : Fin m → ℝ) (t : ℝ) : ℂ :=
  (WeightedJet.normalDensity (C.h x t) : ℂ) * C.q x t

def quadraticMagneticSlice (C : Collar m) (x : Fin m → ℝ) (t : ℝ) : ℂ :=
  ∑ j, ∑ i, (WeightedJet.tangentialDensity (C.h x t) i j : ℂ) * C.a x t i * C.a x t j

def weightedElectricSlice (C : Collar m) (x : Fin m → ℝ) (t : ℝ) : ℂ :=
  C.weightedPotentialSlice x t + C.quadraticMagneticSlice x t

private theorem contDiffAt_normalDensity {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosDef) :
    ContDiffAt ℝ ∞ WeightedJet.normalDensity B :=
  (Normal.contDiff_det_of_entries (fun i j => (matrixEntry i j).contDiff)).contDiffAt.sqrt hB.det_pos.ne'

private theorem contDiffAt_tangentialDensity {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.PosDef) :
    ContDiffAt ℝ ∞ WeightedJet.tangentialDensity B := by
  apply (contDiffAt_normalDensity hB).smul
  change ContDiffAt ℝ ∞ (fun A : Matrix (Fin m) (Fin m) ℝ => A⁻¹) B
  obtain ⟨u, rfl⟩ := B.isUnit_iff_isUnit_det.mpr hB.det_pos.ne'.isUnit
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using contDiffAt_ringInverse ℝ (n := ∞) u

theorem contDiffAt_weightedNormal (C : Collar m) (x : Fin m → ℝ) :
    ContDiffAt ℝ ∞ (WeightedJet.normalDensity ∘ C.h x) 0 :=
  (contDiffAt_normalDensity (C.h_pos x 0 le_rfl)).comp 0 (C.contDiff_h_slice x).contDiffAt

theorem contDiffAt_weightedTangent (C : Collar m) (x : Fin m → ℝ) :
    ContDiffAt ℝ ∞ (WeightedJet.tangentialDensity ∘ C.h x) 0 :=
  (contDiffAt_tangentialDensity (C.h_pos x 0 le_rfl)).comp 0 (C.contDiff_h_slice x).contDiffAt

theorem JetsBelow.normalDensity_jet {C D : Collar m} {k n : ℕ} {x : Fin m → ℝ}
    (h : C.JetsBelow D k x) (hn : n < k) :
    iteratedDeriv n (WeightedJet.normalDensity ∘ C.h x) 0 =
      iteratedDeriv n (WeightedJet.normalDensity ∘ D.h x) 0 :=
  WeightedJet.iteratedDeriv_comp_eq ((contDiffAt_normalDensity (C.h_pos x 0 le_rfl)).of_le (by simp))
    ((C.contDiff_h_slice x).contDiffAt.of_le (by simp)) ((D.contDiff_h_slice x).contDiffAt.of_le (by simp))
    (fun j hj => h.1 j (hj.trans_lt hn))

theorem JetsBelow.tangentialDensity_jet {C D : Collar m} {k n : ℕ} {x : Fin m → ℝ}
    (h : C.JetsBelow D k x) (hn : n < k) :
    iteratedDeriv n (WeightedJet.tangentialDensity ∘ C.h x) 0 =
      iteratedDeriv n (WeightedJet.tangentialDensity ∘ D.h x) 0 :=
  WeightedJet.iteratedDeriv_comp_eq ((contDiffAt_tangentialDensity (C.h_pos x 0 le_rfl)).of_le (by simp))
    ((C.contDiff_h_slice x).contDiffAt.of_le (by simp)) ((D.contDiff_h_slice x).contDiffAt.of_le (by simp))
    (fun j hj => h.1 j (hj.trans_lt hn))

private theorem iteratedDeriv_pair_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : ℝ → X} {b : ℝ → Y} {n : ℕ}
    (ha : ContDiffAt ℝ n a 0) (hb : ContDiffAt ℝ n b 0) :
    iteratedDeriv n (fun t => (a t, b t)) 0 = (iteratedDeriv n a 0, iteratedDeriv n b 0) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_prodMk ha hb le_rfl]
  rfl

private theorem JetsBelow.weightedTangent_magnetic_pair {C D : Collar m} {k n : ℕ}
    {x : Fin m → ℝ} (h : C.JetsBelow D k x) (hn : n < k - 1) :
    iteratedDeriv n (fun t => (WeightedJet.tangentialDensity (C.h x t), C.a x t)) 0 =
      iteratedDeriv n (fun t => (WeightedJet.tangentialDensity (D.h x t), D.a x t)) 0 := by
  change iteratedDeriv n (fun t => ((WeightedJet.tangentialDensity ∘ C.h x) t, C.a x t)) 0 =
    iteratedDeriv n (fun t => ((WeightedJet.tangentialDensity ∘ D.h x) t, D.a x t)) 0
  rw [iteratedDeriv_pair_apply ((C.contDiffAt_weightedTangent x).of_le (by simp))
      ((C.contDiff_a_slice x).contDiffAt.of_le (by simp)),
    iteratedDeriv_pair_apply ((D.contDiffAt_weightedTangent x).of_le (by simp))
      ((D.contDiff_a_slice x).contDiffAt.of_le (by simp)), h.tangentialDensity_jet (by omega), h.2.1 n hn]

theorem JetsBelow.weightedMagnetic_jet {C D : Collar m} {k n : ℕ} {x : Fin m → ℝ}
    (h : C.JetsBelow D k x) (hn : n < k - 1) (i : Fin m) :
    iteratedDeriv n (C.weightedMagneticSlice x i) 0 = iteratedDeriv n (D.weightedMagneticSlice x i) 0 := by
  let W : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℂ) → ℂ :=
    fun p => ∑ j, (p.1 j i : ℂ) * p.2 j
  have hW : ContDiff ℝ ∞ W := by
    exact ContDiff.sum fun j _ =>
      (Complex.ofRealCLM.contDiff.comp ((matrixEntry j i).contDiff.comp contDiff_fst)).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j).contDiff.comp contDiff_snd)
  change iteratedDeriv n (W ∘ fun t => (WeightedJet.tangentialDensity (C.h x t), C.a x t)) 0 =
    iteratedDeriv n (W ∘ fun t => (WeightedJet.tangentialDensity (D.h x t), D.a x t)) 0
  exact WeightedJet.iteratedDeriv_comp_eq (hW.contDiffAt.of_le (by simp))
    (((C.contDiffAt_weightedTangent x).prodMk (C.contDiff_a_slice x).contDiffAt).of_le (by simp))
    (((D.contDiffAt_weightedTangent x).prodMk (D.contDiff_a_slice x).contDiffAt).of_le (by simp))
    (fun j hj => h.weightedTangent_magnetic_pair (hj.trans_lt hn))

theorem JetsBelow.quadraticMagnetic_jet {C D : Collar m} {k n : ℕ} {x : Fin m → ℝ}
    (h : C.JetsBelow D k x) (hn : n < k - 1) :
    iteratedDeriv n (C.quadraticMagneticSlice x) 0 = iteratedDeriv n (D.quadraticMagneticSlice x) 0 := by
  let W : Matrix (Fin m) (Fin m) ℝ × (Fin m → ℂ) → ℂ :=
    fun p => ∑ j, ∑ i, (p.1 i j : ℂ) * p.2 i * p.2 j
  let e (i : Fin m) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i
  have hW : ContDiff ℝ ∞ W := by
    exact ContDiff.sum fun j _ => ContDiff.sum fun i _ =>
      ((Complex.ofRealCLM.contDiff.comp ((matrixEntry i j).contDiff.comp contDiff_fst)).mul
        ((e i).contDiff.comp contDiff_snd)).mul ((e j).contDiff.comp contDiff_snd)
  change iteratedDeriv n (W ∘ fun t => (WeightedJet.tangentialDensity (C.h x t), C.a x t)) 0 =
    iteratedDeriv n (W ∘ fun t => (WeightedJet.tangentialDensity (D.h x t), D.a x t)) 0
  exact WeightedJet.iteratedDeriv_comp_eq (hW.contDiffAt.of_le (by simp))
    (((C.contDiffAt_weightedTangent x).prodMk (C.contDiff_a_slice x).contDiffAt).of_le (by simp))
    (((D.contDiffAt_weightedTangent x).prodMk (D.contDiff_a_slice x).contDiffAt).of_le (by simp))
    (fun j hj => h.weightedTangent_magnetic_pair (hj.trans_lt hn))

private theorem contDiffAt_weightedPotential (C : Collar m) (x : Fin m → ℝ) :
    ContDiffAt ℝ ∞ (C.weightedPotentialSlice x) 0 :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (C.contDiffAt_weightedNormal x)).mul
    (C.contDiff_q_slice x).contDiffAt

private theorem contDiffAt_quadraticMagnetic (C : Collar m) (x : Fin m → ℝ) :
    ContDiffAt ℝ ∞ (C.quadraticMagneticSlice x) 0 := by
  let e (i : Fin m) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) i
  unfold quadraticMagneticSlice
  exact ContDiffAt.sum fun j _ => ContDiffAt.sum fun i _ =>
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      ((matrixEntry i j).contDiff.contDiffAt.comp 0 (C.contDiffAt_weightedTangent x))).mul
      ((e i).contDiff.contDiffAt.comp 0 (C.contDiff_a_slice x).contDiffAt)).mul
        ((e j).contDiff.contDiffAt.comp 0 (C.contDiff_a_slice x).contDiffAt)

theorem JetsBelow.weightedElectric_diff {C D : Collar m} {k n : ℕ} {x : Fin m → ℝ}
    (h : C.JetsBelow D k x) (hn : n < k - 1) :
    iteratedDeriv n (C.weightedElectricSlice x) 0 - iteratedDeriv n (D.weightedElectricSlice x) 0 =
      iteratedDeriv n (C.weightedPotentialSlice x) 0 - iteratedDeriv n (D.weightedPotentialSlice x) 0 := by
  change iteratedDeriv n (fun t => C.weightedPotentialSlice x t + C.quadraticMagneticSlice x t) 0 -
    iteratedDeriv n (fun t => D.weightedPotentialSlice x t + D.quadraticMagneticSlice x t) 0 = _
  rw [iteratedDeriv_fun_add ((C.contDiffAt_weightedPotential x).of_le (by simp))
      ((C.contDiffAt_quadraticMagnetic x).of_le (by simp)),
    iteratedDeriv_fun_add ((D.contDiffAt_weightedPotential x).of_le (by simp))
      ((D.contDiffAt_quadraticMagnetic x).of_le (by simp)), h.quadraticMagnetic_jet hn]
  abel

theorem JetsBelow.weightedElectric_jet {C D : Collar m} {k n : ℕ} {x : Fin m → ℝ}
    (h : C.JetsBelow D k x) (hn : n < k - 2) :
    iteratedDeriv n (C.weightedElectricSlice x) 0 = iteratedDeriv n (D.weightedElectricSlice x) 0 := by
  apply sub_eq_zero.mp
  rw [h.weightedElectric_diff (by omega)]
  change iteratedDeriv n (fun t => (WeightedJet.normalDensity (C.h x t) : ℂ) * C.q x t) 0 -
    iteratedDeriv n (fun t => (WeightedJet.normalDensity (D.h x t) : ℂ) * D.q x t) 0 = _
  rw [WeightedJet.electric_highest_jet ((C.contDiff_h_slice x).contDiffAt.of_le (by simp))
    ((D.contDiff_h_slice x).contDiffAt.of_le (by simp)) (C.h_pos x 0 le_rfl).det_pos
    ((C.contDiff_q_slice x).contDiffAt.of_le (by simp)) ((D.contDiff_q_slice x).contDiffAt.of_le (by simp))
    (fun j hj => h.1 j (by omega)) (fun j hj => h.2.2 j (hj.trans hn)), h.2.2 n hn, sub_self, mul_zero]

end Collar
end LocalCalderon.GlobalN1
