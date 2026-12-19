module

public import Proof.LocalCalderon.GlobalN1SignedNormalReads
public import Proof.LocalCalderon.GlobalN1NativeNormalJets
public import Proof.LocalCalderon.GlobalN1WeightedSlices
import Mathlib

/-! # From local signed coefficient comparisons to all native boundary jets -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Matrix
open LocalCalderon.Global LocalCalderon.Global.Cap
open scoped ContDiff Manifold Matrix.Norms.Operator

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  [IsManifold (𝓡∂ (m + 1)) ∞ M] [IsManifold (𝓡∂ (m + 1)) ∞ N]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "X" => ((Fin m → ℝ) × ℝ)

namespace SignedNormalCollar

theorem real_potential_normal_jets {L : ProductBoundaryChart (m + 1) M} {g : Metric (m + 1) M}
    {A : Form (m + 1) M} {q : M → ℂ} {center : F} (S : SignedNormalCollar L g A q center)
    {x : Fin m → ℝ} (hx : plainCollar m (x, 0) ∈ Metric.ball center S.r)
    (hflat : FlatAgree (fun z => (q (modelChartInverse L z)).re) 0 (plainCollar m (x, 0))) :
    ∀ k, (iteratedDeriv k (S.collar.q x) 0).re = 0 := by
  intro k
  let w : X → ℝ := fun p => (S.collar.q p.1 p.2).re
  have hw : ContDiff ℝ ∞ w := Complex.reCLM.contDiff.comp S.collar.q_smooth
  have he : EqOn (fun z => (q (modelChartInverse L z)).re) (w ∘ (plainCollar m).symm)
      (Metric.ball center S.r ∩ range J) := by
    rw [← C1.halfSpace_eq_range]
    exact fun y hy => congrArg Complex.re (S.potential_eq hy).symm
  have h := native_normal_jet_of_signed hw Metric.isOpen_ball he hx (plainCollar_height (x, 0)) k
  rw [hflat k, iteratedFDerivWithin_zero, Pi.zero_apply, zero_apply] at h
  rw [(plainCollar m).symm_apply_apply] at h
  change 0 = iteratedDeriv k (Complex.reCLM ∘ S.collar.q x) 0 at h
  exact (iteratedDeriv_clm_apply Complex.reCLM
    ((S.collar.contDiff_q_slice x).contDiffAt.of_le (by simp : (k : ℕ∞ω) ≤ ∞))).symm.trans h.symm

end SignedNormalCollar

/-- Agreement of the normal coefficients throughout the common face gives full
native jet agreement at every face point of the common signed neighborhood. -/
theorem native_jets_of_signed_collar_jets
    {L : ProductBoundaryChart (m + 1) M} {R : ProductBoundaryChart (m + 1) N}
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {A : Form (m + 1) M} {A' : Form (m + 1) N} {q : M → ℂ} {q' : N → ℂ} {center : F}
    (S : SignedNormalCollar L g A q center) (T : SignedNormalCollar R g' A' q' center)
    {U : Set F} (hU : IsOpen U) (hUL : U ⊆ Metric.ball center S.r) (hUR : U ⊆ Metric.ball center T.r)
    (h : ∀ k x, plainCollar m (x, 0) ∈ U →
      iteratedDeriv k (S.collar.h x) 0 = iteratedDeriv k (T.collar.h x) 0 ∧
      iteratedDeriv k (S.collar.a x) 0 = iteratedDeriv k (T.collar.a x) 0 ∧
      iteratedDeriv k (S.collar.q x) 0 = iteratedDeriv k (T.collar.q x) 0) :
    ∀ y ∈ U, y 0 = 0 →
      (∀ i j, FlatAgree (fun z => modelChartGramWithin g L z i j)
        (fun z => modelChartGramWithin g' R z i j) y) ∧
      (∀ i, FlatAgree (fun z => modelChartMagneticWithin L A z i)
        (fun z => modelChartMagneticWithin R A' z i) y) ∧
      FlatAgree (q ∘ modelChartInverse L) (q' ∘ modelChartInverse R) y := by
  have hLift {x : F} (hx : x ∈ U ∩ range J) :
      x ∈ Metric.ball center S.r ∩ halfSpace (m + 1) :=
    ⟨hUL hx.1, (C1.halfSpace_eq_range (n := m + 1)).symm ▸ hx.2⟩
  have hRift {x : F} (hx : x ∈ U ∩ range J) :
      x ∈ Metric.ball center T.r ∩ halfSpace (m + 1) :=
    ⟨hUR hx.1, (C1.halfSpace_eq_range (n := m + 1)).symm ▸ hx.2⟩
  intro y hy hy₀
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    let w₁ : X → ℝ := fun p => normalMetricBlock (S.collar.h p.1 p.2) i j
    let w₂ : X → ℝ := fun p => normalMetricBlock (T.collar.h p.1 p.2) i j
    have hw₁ : ContDiff ℝ ∞ w₁ := by
      have e : (fun y => S.gram y i j) ∘ plainCollar m = w₁ := by
        funext p
        simp [SignedNormalCollar.gram, w₁]
      exact e ▸ (S.gram_smooth i j).comp (plainCollar m).contDiff
    have hw₂ : ContDiff ℝ ∞ w₂ := by
      have e : (fun y => T.gram y i j) ∘ plainCollar m = w₂ := by
        funext p
        simp [SignedNormalCollar.gram, w₂]
      exact e ▸ (T.gram_smooth i j).comp (plainCollar m).contDiff
    refine flatAgree_of_signed_normal_jets hw₁ hw₂ hU
      (fun z hz => congrArg (fun G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => G i j) (S.gram_eq (hLift hz)).symm)
      (fun z hz => congrArg (fun G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => G i j) (T.gram_eq (hRift hz)).symm)
      ?_ y hy hy₀
    intro k x hx
    change iteratedDeriv k (fun t => normalMetricBlock (S.collar.h x t) i j) 0 =
      iteratedDeriv k (fun t => normalMetricBlock (T.collar.h x t) i j) 0
    refine Fin.cases ?_ ?_ i
    · exact Fin.cases rfl (fun _ => rfl) j
    · intro a
      refine Fin.cases rfl ?_ j
      intro b
      change iteratedDeriv k (matrixEntry a b ∘ S.collar.h x) 0 =
        iteratedDeriv k (matrixEntry a b ∘ T.collar.h x) 0
      have hS := iteratedDeriv_clm_apply (matrixEntry a b) (n := k)
        ((S.collar.contDiff_h_slice x).contDiffAt (x := 0) |>.of_le (by simp))
      have hT := iteratedDeriv_clm_apply (matrixEntry a b) (n := k)
        ((T.collar.contDiff_h_slice x).contDiffAt (x := 0) |>.of_le (by simp))
      exact hS.trans ((congrArg (matrixEntry a b) (h k x hx).1).trans hT.symm)
  · intro i
    let w₁ : X → ℂ := fun p => normalMagneticBlock (S.collar.a p.1 p.2) i
    let w₂ : X → ℂ := fun p => normalMagneticBlock (T.collar.a p.1 p.2) i
    have hw₁ : ContDiff ℝ ∞ w₁ := by
      change ContDiff ℝ ∞ (fun p : X => normalMagneticBlock (S.collar.a p.1 p.2) i)
      cases i using Fin.cases with
      | zero => exact contDiff_const
      | succ j => exact S.collar.a_smooth j
    have hw₂ : ContDiff ℝ ∞ w₂ := by
      change ContDiff ℝ ∞ (fun p : X => normalMagneticBlock (T.collar.a p.1 p.2) i)
      cases i using Fin.cases with
      | zero => exact contDiff_const
      | succ j => exact T.collar.a_smooth j
    refine flatAgree_of_signed_normal_jets hw₁ hw₂ hU
      (fun _ hz => congrFun (S.magnetic_eq (hLift hz)).symm i)
      (fun _ hz => congrFun (T.magnetic_eq (hRift hz)).symm i) ?_ y hy hy₀
    intro k x hx
    change iteratedDeriv k (fun t : ℝ => normalMagneticBlock (S.collar.a x t) i) 0 =
      iteratedDeriv k (fun t : ℝ => normalMagneticBlock (T.collar.a x t) i) 0
    refine Fin.cases rfl ?_ i
    intro a
    let e := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) a
    change iteratedDeriv k (e ∘ S.collar.a x) 0 = iteratedDeriv k (e ∘ T.collar.a x) 0
    have hS := iteratedDeriv_clm_apply e (n := k)
      ((S.collar.contDiff_a_slice x).contDiffAt (x := 0) |>.of_le (by simp))
    have hT := iteratedDeriv_clm_apply e (n := k)
      ((T.collar.contDiff_a_slice x).contDiffAt (x := 0) |>.of_le (by simp))
    exact hS.trans ((congrArg e (h k x hx).2.1).trans hT.symm)
  · exact flatAgree_of_signed_normal_jets S.collar.q_smooth T.collar.q_smooth hU
      (fun _ hz => (S.potential_eq (hLift hz)).symm) (fun _ hz => (T.potential_eq (hRift hz)).symm)
      (fun k x hx => (h k x hx).2.2) y hy hy₀

end LocalCalderon.GlobalN1
