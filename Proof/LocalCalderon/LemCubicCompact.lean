module

public import Proof.LocalCalderon.LemCubicSymbol
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom

variable {n : ℕ}

/-- Uniform symbol separation on a compact coefficient family, conditional on
pointwise injectivity.  The tensor norm here is the finite-product norm. -/
theorem cubicPrincipal_compact_unit_bound
    (S : Set (Fin n → Fin n → ℂ)) (hS : IsCompact S)
    (hinj : ∀ G ∈ S, ∀ T : cubicSymmetric n,
      cubicPrincipal G (T : Fin n → Fin n → Fin n → Fin n → ℂ) = 0 → T = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G ∈ S, ∀ T : cubicSymmetric n,
      ‖T‖ = 1 → ε ≤ ‖cubicPrincipal G (T : Fin n → Fin n → Fin n → Fin n → ℂ)‖ := by
  let U : Set (cubicSymmetric n) := Metric.sphere 0 1
  have hc : IsCompact (S ×ˢ U) := hS.prod (isCompact_sphere 0 1)
  let f : (Fin n → Fin n → ℂ) × cubicSymmetric n → ℝ :=
    fun p => ‖cubicPrincipal p.1 (p.2 : Fin n → Fin n → Fin n → Fin n → ℂ)‖
  have hf : Continuous f := by
    dsimp [f]
    apply Continuous.norm
    apply continuous_pi fun a => continuous_pi fun b => continuous_pi fun i => continuous_pi fun j => ?_
    simp only [cubicPrincipal, LinearMap.coe_mk, AddHom.coe_mk]
    have hT (k i a b : Fin n) : Continuous (fun p :
        (Fin n → Fin n → ℂ) × cubicSymmetric n =>
          (p.2 : Fin n → Fin n → Fin n → Fin n → ℂ) k i a b) := by
      exact (continuous_apply b).comp ((continuous_apply a).comp
        ((continuous_apply i).comp ((continuous_apply k).comp
          (continuous_subtype_val.comp continuous_snd))))
    have hG (i j : Fin n) : Continuous (fun p :
        (Fin n → Fin n → ℂ) × cubicSymmetric n => p.1 i j) := by
      exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    exact ((continuous_finsetSum _ fun k _ => (hG k j).mul (hT k i a b)).add
      (continuous_finsetSum _ fun k _ => (hG i k).mul (hT k j a b))).sub
      (((continuous_const.mul (continuous_finsetSum _ fun k _ => hT k k a b))).mul (hG i j))
  have hp : ∀ p ∈ S ×ˢ U, 0 < f p := by
    intro ⟨G,T⟩ hp
    apply norm_pos_iff.mpr
    intro h
    have hz := hinj G hp.1 T h
    have ht : ‖T‖ = 1 := by simpa [U, Metric.mem_sphere, dist_eq_norm] using hp.2
    rw [hz, norm_zero] at ht
    norm_num at ht
  obtain ⟨ε, hε, hb⟩ := hc.exists_forall_le' hf.continuousOn hp
  refine ⟨ε, hε, ?_⟩
  intro G hG T hT
  exact hb (G,T) ⟨hG, by simpa [U, Metric.mem_sphere, dist_eq_norm] using hT⟩

/-- Uniform inverse estimate for any compact family with pointwise injective symbol. -/
theorem cubicPrincipal_compact_bound
    (S : Set (Fin n → Fin n → ℂ)) (hS : IsCompact S)
    (hinj : ∀ G ∈ S, ∀ T : cubicSymmetric n,
      cubicPrincipal G (T : Fin n → Fin n → Fin n → Fin n → ℂ) = 0 → T = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ G ∈ S, ∀ T : cubicSymmetric n,
      ‖T‖ ≤ C * ‖cubicPrincipal G (T : Fin n → Fin n → Fin n → Fin n → ℂ)‖ := by
  obtain ⟨ε, hε, hunit⟩ := cubicPrincipal_compact_unit_bound S hS hinj
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  intro G hG T
  by_cases hT : T = 0
  · simp [hT]
  have hn : 0 < ‖T‖ := norm_pos_iff.mpr hT
  let z : ℂ := (‖T‖ : ℂ)⁻¹
  have hz : ‖z‖ = ‖T‖⁻¹ := by simp [z, Real.norm_of_nonneg (le_of_lt hn)]
  have hu : ‖z • T‖ = 1 := by rw [norm_smul, hz, inv_mul_cancel₀ (ne_of_gt hn)]
  have h := hunit G hG (z • T) hu
  have hm : cubicPrincipal G ((z • T : cubicSymmetric n) : Fin n → Fin n → Fin n → Fin n → ℂ) =
      z • cubicPrincipal G (T : Fin n → Fin n → Fin n → Fin n → ℂ) := by
    exact map_smul _ _ _
  rw [hm, norm_smul, hz] at h
  have hh : ε * ‖T‖ ≤ ‖cubicPrincipal G (T : Fin n → Fin n → Fin n → Fin n → ℂ)‖ := by
    simpa [mul_comm] using (le_inv_mul_iff₀ hn).mp h
  exact (le_inv_mul_iff₀ hε).2 hh

end LocalCalderon.Thm21.Geom
