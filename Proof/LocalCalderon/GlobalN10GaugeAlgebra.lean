module

public import Proof.LocalCalderon.GlobalN10InteriorGauge
import Proof.LocalCalderon.GlobalN10ConformalLaplace
import Proof.LocalCalderon.GaugeSufficiencyPoint
import Proof.LocalCalderon.GlobalPatchVolume
import Proof.LocalCalderon.GlobalT6
import Mathlib

/-! # N0: compose and invert the differential gauge identities -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {m : ℕ} {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) P] [IsManifold (𝓡∂ (m + 1)) ∞ P]

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MeasurableSpace P] [BorelSpace P] [T2Space P] [CompactSpace P]

local notation "J" => 𝓡∂ (m + 1)
local notation "T" => TangentSpace (𝓡∂ (m + 1))
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem potential_compose {c s β Lc Ls Lcs : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hL : Lcs = s * Lc + c ^ β * Ls) {q₁ q₂ q₃ : ℂ}
    (h₁ : q₂ = ((c ^ (-β) : ℝ) : ℂ) * (-(Lc : ℂ) + q₁ * (c : ℂ)))
    (h₂ : q₃ = ((s ^ (-β) : ℝ) : ℂ) * (-(Ls : ℂ) + q₂ * (s : ℂ))) :
    q₃ = (((c * s) ^ (-β) : ℝ) : ℂ) * (-(Lcs : ℂ) + q₁ * ((c * s : ℝ) : ℂ)) := by
  have h1 : (c ^ (-β) : ℝ) * c ^ β = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  have h1C : ((c ^ (-β) : ℝ) : ℂ) * ((c ^ β : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, h1, Complex.ofReal_one]
  rw [h₂, h₁, hL, Real.mul_rpow hc.le hs.le]
  push_cast
  linear_combination (((s ^ (-β) : ℝ) : ℂ) * (Ls : ℂ)) * h1C

omit [MeasurableSpace P] [BorelSpace P] [T2Space P] [CompactSpace P] in
theorem gaugeAt_compose (hn : 3 ≤ m + 1)
    {g₁ : Metric (m + 1) M} {g₂ : Metric (m + 1) N} {g₃ : Metric (m + 1) P}
    {A₁ : Form (m + 1) M} {A₂ : Form (m + 1) N} {A₃ : Form (m + 1) P}
    {q₁ : M → ℂ} {q₂ : N → ℂ} {q₃ : P → ℂ}
    (Φ : M ≃ₘ⟮J, J⟯ N) (Ψ : N ≃ₘ⟮J, J⟯ P)
    {c₁ : M → ℝ} {c₂ : N → ℝ} {κ₁ : M → ℂ} {κ₂ : N → ℂ}
    (hc₁ : ContMDiff J Rr ∞ c₁) (hc₂ : ContMDiff J Rr ∞ c₂)
    (hκ₁ : ContMDiff J Cc ∞ κ₁) (hκ₂ : ContMDiff J Cc ∞ κ₂)
    (hp₁ : ∀ x, 0 < c₁ x ∧ κ₁ x ≠ 0) (hp₂ : ∀ x, 0 < c₂ x ∧ κ₂ x ≠ 0)
    (h₁ : ∀ x, GaugeAt g₁ g₂ A₁ A₂ q₁ q₂ Φ c₁ κ₁ x)
    (h₂ : ∀ y, GaugeAt g₂ g₃ A₂ A₃ q₂ q₃ Ψ c₂ κ₂ y) :
    ∀ x, GaugeAt g₁ g₃ A₁ A₃ q₁ q₃ (Φ.trans Ψ)
      (fun x => c₁ x * c₂ (Φ x)) (fun x => κ₁ x * κ₂ (Φ x)) x := by
  intro x
  have hcomp : mfderiv J J (Φ.trans Ψ) x = (mfderiv J J Ψ (Φ x)).comp (mfderiv J J Φ x) :=
    mfderiv_comp x (Ψ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) x)
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    rw [hcomp]
    change g₃.inner (Ψ (Φ x))
      (mfderiv J J Ψ (Φ x) (mfderiv J J Φ x v))
      (mfderiv J J Ψ (Φ x) (mfderiv J J Φ x w)) = _
    rw [(h₂ (Φ x)).1, (h₁ x).1, Real.mul_rpow (hp₁ x).1.le (hp₂ (Φ x)).1.le]
    ring
  · intro v
    rw [hcomp]
    change A₃ (Ψ (Φ x)) (mfderiv J J Ψ (Φ x) (mfderiv J J Φ x v)) = _
    have hκc := mfderiv_comp x (hκ₂.mdifferentiableAt (x := Φ x) (by simp))
      (Φ.mdifferentiable (by simp) x)
    have hp := mfderiv_mul_C (hκ₁.mdifferentiableAt (x := x) (by simp))
      ((hκ₂.comp Φ.contMDiff).mdifferentiableAt (x := x) (by simp)) v
    rw [(h₂ (Φ x)).2.1, (h₁ x).2.1,
      show (fun z => κ₁ z * κ₂ (Φ z)) = (fun z => κ₁ z * (κ₂ ∘ Φ) z) from rfl, hp, hκc]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    field_simp [(hp₁ x).2, (hp₂ (Φ x)).2]
    ring
  · have hL := laplace_conformal_product hn g₁ g₂ Φ.contMDiff hc₁ (fun x => (hp₁ x).1)
      (fun x => (h₁ x).1) hc₂ x
    have hq₁ := (h₁ x).2.2
    have hq₂ := (h₂ (Φ x)).2.2
    change q₃ (Ψ (Φ x)) = _
    simp only [neg_div] at hq₁ hq₂ ⊢
    exact potential_compose (hp₁ x).1 (hp₂ (Φ x)).1 hL hq₁ hq₂

theorem potential_inverse {c β Lc Ls : ℝ} (hc : 0 < c)
    (hL : 0 = c⁻¹ * Lc + c ^ β * Ls) {q₁ q₂ : ℂ}
    (h : q₂ = ((c ^ (-β) : ℝ) : ℂ) * (-(Lc : ℂ) + q₁ * (c : ℂ))) :
    q₁ = (((c⁻¹) ^ (-β) : ℝ) : ℂ) * (-(Ls : ℂ) + q₂ * ((c⁻¹ : ℝ) : ℂ)) := by
  have hP : (c ^ β : ℝ) * c ^ (-β) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  have hPC : ((c ^ β : ℝ) : ℂ) * ((c ^ (-β) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hP, Complex.ofReal_one]
  have hLC := congrArg Complex.ofReal hL
  push_cast at hLC
  rw [Real.inv_rpow hc.le, Real.rpow_neg hc.le, inv_inv, h]
  push_cast
  field_simp [Complex.ofReal_ne_zero.2 hc.ne'] at hLC ⊢
  linear_combination -hLC + ((Lc : ℂ) - q₁ * (c : ℂ)) * hPC

theorem gaugeAt_inverse (hn : 3 ≤ m + 1) {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {A : Form (m + 1) M} {A' : Form (m + 1) N} {q : M → ℂ} {q' : N → ℂ}
    (Φ : M ≃ₘ⟮J, J⟯ N) {c : M → ℝ} {κ : M → ℂ}
    (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J Cc ∞ κ)
    (h0 : ∀ x, 0 < c x ∧ κ x ≠ 0)
    (hG : ∀ x, GaugeAt g g' A A' q q' Φ c κ x) :
    ∀ y, GaugeAt g' g A' A q' q Φ.symm (fun y => (c (Φ.symm y))⁻¹)
      (fun y => (κ (Φ.symm y))⁻¹) y := by
  let s : N → ℝ := fun y => (c (Φ.symm y))⁻¹
  have hs : ContMDiff J Rr ∞ s := by
    intro y
    exact (contDiffAt_inv ℝ (h0 (Φ.symm y)).1.ne').contMDiffAt.comp y
      ((hc.comp Φ.symm.contMDiff) y)
  have hki : ContMDiff J Cc ∞ (fun y => (κ (Φ.symm y))⁻¹) :=
    contMDiff_inv_C (hκ.comp Φ.symm.contMDiff) (fun y => (h0 _).2)
  intro y
  let x := Φ.symm y
  have hx : Φ x = y := Φ.apply_symm_apply y
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    have h := (hG x).1 (mfderiv J J Φ.symm y v) (mfderiv J J Φ.symm y w)
    have hD (v : T y) : (mfderiv J J Φ x (mfderiv J J Φ.symm y v) : E (m + 1)) = v :=
      mfderiv_symm_apply_mfderiv Φ.symm y v
    rw [hD v, hD w, GP.inner_congr_point g' hx] at h
    rw [h, Real.inv_rpow (h0 x).1.le, ← mul_assoc,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos (h0 x).1 _).ne', one_mul]
  · intro v
    have h := (hG x).2.1 (mfderiv J J Φ.symm y v)
    have hD : (mfderiv J J Φ x (mfderiv J J Φ.symm y v) : E (m + 1)) = v :=
      mfderiv_symm_apply_mfderiv Φ.symm y v
    rw [hD, form_congr_point A' hx] at h
    have hd : (show ℂ from mfderiv J Cc (fun z => (κ (Φ.symm z))⁻¹) y v) =
        -((κ x)⁻¹ * (κ x)⁻¹ * (show ℂ from mfderiv J Cc κ x (mfderiv J J Φ.symm y v))) := by
      have he := mfderiv_inv_C ((hκ.comp Φ.symm.contMDiff).mdifferentiableAt (x := y) (by simp))
        (hki.mdifferentiableAt (by simp)) (h0 x).2 v
      have hcomp : mfderiv J Cc (κ ∘ (Φ.symm : N → M)) y =
          (mfderiv J Cc κ x).comp (mfderiv J J Φ.symm y) :=
        mfderiv_comp y (hκ.mdifferentiableAt (x := x) (by simp))
          (Φ.symm.mdifferentiable (by simp) y)
      rw [hcomp] at he
      exact he
    rw [hd, h, inv_inv]
    field_simp [(h0 x).2]
    ring
  · have hL := laplace_conformal_product hn g g' Φ.contMDiff hc (fun x => (h0 x).1)
      (fun x => (hG x).1) hs x
    have hcs : (fun z => c z * s (Φ z)) = 1 := by
      funext z
      simp only [s, Φ.symm_apply_apply, Pi.one_apply, mul_inv_cancel₀ (h0 z).1.ne']
    have hzero : laplace g (1 : M → ℝ) x = 0 := by
      have hconst : ContMDiff J Rr ∞ (1 : M → ℝ) := contMDiff_const
      rw [laplace_eq_T6 g hconst]
      let := g.rb
      have := g.isContinuousRiemannianBundle
      have := g.isContMDiffRiemannianBundle_one
      exact TauCeti.Manifold.laplaceBeltrami_const J 1 x
    rw [hcs, hzero, hx] at hL
    change 0 = (c x)⁻¹ * laplace g c x +
      c x ^ ((((m + 1 : ℕ) : ℝ) + 2) / (((m + 1 : ℕ) : ℝ) - 2)) * laplace g' s y at hL
    have h := (hG x).2.2
    rw [hx, neg_div] at h
    change q x = _ * (-(laplace g' s y : ℂ) + q' y * (s y : ℂ))
    rw [neg_div]
    exact potential_inverse (h0 x).1 hL h

end LocalCalderon.Global.N10
