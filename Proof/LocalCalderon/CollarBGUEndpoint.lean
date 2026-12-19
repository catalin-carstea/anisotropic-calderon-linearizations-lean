module

public import Proof.LocalCalderon.CollarBGUFlow
public import Proof.LocalCalderon.CollarBGUGronwall
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open Set
open scoped NNReal

/-- A scaled second-order flow has a normalized endpoint map whose deviation
from the identity has Lipschitz constant at most `δ K exp (δ K)`. -/
theorem normalized_endpoint_approximation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X × X → X × X) (s : Set X) (T : Set (X × X)) (x : X)
    (δ : ℝ) (hδ : 0 < δ) (K : ℝ≥0)
    (hF : LipschitzOnWith K F T) (hfst : ∀ z ∈ T, (F z).1 = z.2)
    (α : X → ℝ → X × X)
    (h₀ : ∀ w ∈ s, α w 0 = (x, w))
    (hT : ∀ w ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, α w t ∈ T)
    (hd : ∀ w ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (α w) (δ • F (α w t)) t) :
    ApproximatesLinearOn (fun w => δ⁻¹ • ((α w 1).1 - x))
      (ContinuousLinearMap.id ℝ X)
      s ⟨δ * K * Real.exp (δ * K), by positivity⟩ := by
  intro v hv w hw
  let β : ℝ → X × X := fun t => α v t - α w t
  have hβ t (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt β (δ • (F (α v t) - F (α w t))) t := by
    rw [smul_sub]
    exact (hd v hv t ht).sub (hd w hw t ht)
  have hnorm t (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖δ • (F (α v t) - F (α w t))‖ ≤ (δ * K) * ‖β t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    simpa [dist_eq_norm, β] using
      (lipschitzOnWith_iff_dist_le_mul.mp hF) (α v t) (hT v hv t ht) (α w t) (hT w hw t ht)
  have hβ₀ : β 0 = (0, v - w) := by simp [β, h₀ v hv, h₀ w hw]
  have hsol t (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖β t‖ ≤ ‖v - w‖ * Real.exp (δ * K) := by
    have hh := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := β) (f' := fun r => δ • (F (α v r) - F (α w r))) (ε := 0)
      (fun r hr => (hβ r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hβ r ⟨hr.1, hr.2.le⟩).hasDerivWithinAt)
      (δ := ‖v - w‖) (by simp [hβ₀, Prod.norm_def])
      (K := δ * K) (fun r hr => by simpa using hnorm r ⟨hr.1, hr.2.le⟩) t ht
    rw [gronwallBound_ε0, sub_zero] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    exact mul_le_of_le_one_right (by positivity) ht.2
  have hvelocity t (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(β t).2 - (v - w)‖ ≤ δ * K * Real.exp (δ * K) * ‖v - w‖ := by
    have hd₂ r (hr : r ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun t => (β t).2) (δ • (F (α v r) - F (α w r))).2
          (Icc (0 : ℝ) 1) r :=
      ((ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt r (hβ r hr)).hasDerivWithinAt
    have h₂ := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun r => (β r).2) (a := 0) (b := 1)
      (C := δ * K * Real.exp (δ * K) * ‖v - w‖) hd₂
      (fun r hr => calc
        _ ≤ ‖δ • (F (α v r) - F (α w r))‖ := norm_snd_le _
        _ ≤ (δ * K) * (‖v - w‖ * Real.exp (δ * K)) :=
          (hnorm r ⟨hr.1, hr.2.le⟩).trans (mul_le_mul_of_nonneg_left (hsol r ⟨hr.1, hr.2.le⟩) (by positivity))
        _ = _ := by ring) t ht
    simpa [hβ₀, sub_zero] using h₂.trans
      (mul_le_of_le_one_right (by positivity) (show t - 0 ≤ 1 by simpa using ht.2))
  let e : ℝ → X := fun t => δ⁻¹ • (β t).1 - t • (v - w)
  have he t (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt e ((β t).2 - (v - w)) t := by
    have hp := (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt t (hβ t ht)
    change HasDerivAt (fun r => (β r).1)
      (δ • ((F (α v t)).1 - (F (α w t)).1)) t at hp
    rw [hfst _ (hT v hv t ht), hfst _ (hT w hw t ht)] at hp
    have hh := (hp.const_smul δ⁻¹).sub ((hasDerivAt_id t).smul_const (v - w))
    change HasDerivAt e
      (δ⁻¹ • (δ • (β t).2) - (1 : ℝ) • (v - w)) t at hh
    simpa only [smul_smul, inv_mul_cancel₀ hδ.ne', one_smul] using hh
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (he t ht).hasDerivWithinAt) (fun t ht => hvelocity t ⟨ht.1, ht.2.le⟩)
  have he₀ : e 0 = 0 := by simp [e, hβ₀]
  rw [he₀, sub_zero] at hh
  change ‖δ⁻¹ • ((α v 1).1 - x) - δ⁻¹ • ((α w 1).1 - x) - (v - w)‖ ≤
    δ * K * Real.exp (δ * K) * ‖v - w‖
  simpa [e, β, ← smul_sub, NNReal.coe_mk] using hh

end LocalCalderon.Thm21.Geom.BG
