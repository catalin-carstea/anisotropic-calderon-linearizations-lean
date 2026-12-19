module

public import Proof.LocalCalderon.GlobalN1NativeJetTransport
public import Proof.LocalCalderon.GlobalN1Model
import TauCeti.Analysis.Matrix.PosDef
import Mathlib

/-! # Positive signed extensions of the actual tangential collar metric -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Matrix
open LocalCalderon.Global LocalCalderon.Global.Cap
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

def plainCollar (m : ℕ) : ((Fin m → ℝ) × ℝ) ≃L[ℝ] E (m + 1) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans (euclideanCollar m)

@[simp] theorem plainCollar_height (p : (Fin m → ℝ) × ℝ) :
    plainCollar m p 0 = p.2 := rfl

@[simp] theorem plainCollar_tangent (p : (Fin m → ℝ) × ℝ) (i : Fin m) :
    plainCollar m p i.succ = p.1 i := rfl

theorem exists_global_posdef_germ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [HasContDiffBump X] {H : X → Matrix (Fin m) (Fin m) ℝ}
    (hH : ∀ i j, ContDiff ℝ ∞ (fun x => H x i j)) (hSym : ∀ x, (H x).IsHermitian)
    {x₀ : X} (hpos : (H x₀).PosDef) {O : Set X} (hO : IsOpen O) (hxO : x₀ ∈ O) :
    ∃ (H₀ : X → Matrix (Fin m) (Fin m) ℝ) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ O ∧
      (∀ x, (H₀ x).PosDef) ∧ (∀ i j, ContDiff ℝ ∞ (fun x => H₀ x i j)) ∧
      EqOn H₀ H (Metric.ball x₀ r) := by
  let f : X → selfAdjoint (Matrix (Fin m) (Fin m) ℝ) := fun x => ⟨H x, hSym x⟩
  let Ω : Set X := O ∩ f ⁻¹' {A : selfAdjoint (Matrix (Fin m) (Fin m) ℝ) | (A.1 : Matrix (Fin m) (Fin m) ℝ).PosDef}
  have hf : Continuous f := (continuous_matrix fun i j => (hH i j).continuous).subtype_mk _
  have hΩ : IsOpen Ω := hO.inter (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hf)
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ x₀ ⟨hxO, hpos⟩
  let b : ContDiffBump x₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  let G : X → Matrix (Fin m) (Fin m) ℝ := fun x => b x • H x + (1 - b x) • 1
  refine ⟨G, r / 3, by positivity, (Metric.ball_subset_ball (by linarith)).trans
    (hrΩ.trans inter_subset_left), ?_, ?_, ?_⟩
  · intro x
    by_cases h0 : b x = 0
    · simpa [G, h0] using (Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef)
    · have hxb : x ∈ Metric.ball x₀ r := by
        apply Metric.ball_subset_ball (by linarith : r / 2 ≤ r)
        have hb : x ∈ Function.support b := h0
        rw [b.support_eq] at hb
        exact hb
      have hp := (hrΩ hxb).2
      have hbp : 0 < b x := lt_of_le_of_ne b.nonneg (Ne.symm h0)
      exact (show (H x).PosDef from hp).smul hbp
        |>.add_posSemidef ((Matrix.PosDef.one : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef).posSemidef.smul
          (sub_nonneg.mpr b.le_one))
  · intro i j
    exact (b.contDiff.mul (hH i j)).add ((contDiff_const.sub b.contDiff).mul contDiff_const)
  · intro x hx
    have h1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [G, h1]

theorem modelChartGramWithin_posDef (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    {y : F} (hy : y ∈ modelChartTarget D) : (modelChartGramWithin g D y).PosDef :=
  metricGramOfDerivative_posDef g _ (modelChartInverse_mfderivWithin_injective D hy)

theorem exists_signed_collar (D : ProductBoundaryChart (m + 1) M) (g : Metric (m + 1) M)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {y₀ : F} (hy₀ : y₀ ∈ modelChartTarget D) :
    ∃ (C : Collar m) (r : ℝ), 0 < r ∧
      (∀ p : (Fin m → ℝ) × ℝ, (C.h p.1 p.2).PosDef) ∧
      (Metric.ball y₀ r ∩ range J) ⊆ modelChartTarget D ∧
      ∀ p : (Fin m → ℝ) × ℝ, plainCollar m p ∈ Metric.ball y₀ r ∩ range J →
        (∀ i j, C.h p.1 p.2 i j = modelChartGramWithin g D (plainCollar m p) i.succ j.succ) ∧
        (∀ i, C.a p.1 p.2 i = modelChartMagneticWithin D A (plainCollar m p) i.succ) ∧
        C.q p.1 p.2 = q (modelChartInverse D (plainCollar m p)) := by
  obtain ⟨r, G, B, Q, hr, _, hrT, hG, hB, hQ, hGe, hBe, hQe⟩ :=
    exists_signed_modelChart_data D g hA hq hy₀
  let H : F → Matrix (Fin m) (Fin m) ℝ := fun y =>
    fun i j => (1 / 2 : ℝ) * (G y i.succ j.succ + G y j.succ i.succ)
  have hH (i j : Fin m) : ContDiff ℝ ∞ (fun y => H y i j) :=
    contDiff_const.mul ((hG i.succ j.succ).add (hG j.succ i.succ))
  have hS (y : F) : (H y).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, H]
    rw [add_comm]
  have hsym (y : F) (i j : Fin (m + 1)) :
      modelChartGramWithin g D y i j = modelChartGramWithin g D y j i := g.symm _ _ _
  have hHe (y : F) (hy : y ∈ Metric.ball y₀ r ∩ halfSpace (m + 1)) (i j : Fin m) :
      H y i j = modelChartGramWithin g D y i.succ j.succ := by
    change (1 / 2 : ℝ) * (G y i.succ j.succ + G y j.succ i.succ) = _
    rw [hGe hy, hsym y j.succ i.succ]
    ring
  have hHpos : (H y₀).PosDef := by
    have h0 : y₀ ∈ Metric.ball y₀ r ∩ halfSpace (m + 1) :=
      ⟨Metric.mem_ball_self hr, (modelChartTarget_eq D ▸ hy₀).2⟩
    have he : H y₀ = (modelChartGramWithin g D y₀).submatrix Fin.succ Fin.succ :=
      Matrix.ext (hHe y₀ h0)
    rw [he]
    exact (modelChartGramWithin_posDef D g hy₀).submatrix (Fin.succ_injective m)
  obtain ⟨H₀, r₀, hr₀, hr₀r, hHp, hHs, hHe₀⟩ :=
    exists_global_posdef_germ hH hS hHpos Metric.isOpen_ball (Metric.mem_ball_self hr)
  let C : Collar m := {
    h := fun x t => H₀ (plainCollar m (x, t))
    a := fun x t i => B (plainCollar m (x, t)) i.succ
    q := fun x t => Q (plainCollar m (x, t))
    h_smooth := fun i j => (hHs i j).comp (plainCollar m).contDiff
    a_smooth := fun i => (hB i.succ).comp (plainCollar m).contDiff
    q_smooth := hQ.comp (plainCollar m).contDiff
    h_pos := fun x t _ => hHp (plainCollar m (x, t)) }
  refine ⟨C, r₀, hr₀, fun p => hHp (plainCollar m p), ?_, ?_⟩
  · rw [← C1.halfSpace_eq_range (n := m + 1)]
    exact fun y hy => hrT ⟨hr₀r hy.1, hy.2⟩
  · intro p hp
    have hpp : plainCollar m p ∈ Metric.ball y₀ r ∩ halfSpace (m + 1) :=
      ⟨hr₀r hp.1, (C1.halfSpace_eq_range (n := m + 1)).symm ▸ hp.2⟩
    refine ⟨fun i j => ?_, fun i => congrFun (hBe hpp) i.succ, hQe hpp⟩
    change H₀ (plainCollar m p) i j = _
    rw [hHe₀ hp.1]
    exact hHe _ hpp i j

end LocalCalderon.GlobalN1
