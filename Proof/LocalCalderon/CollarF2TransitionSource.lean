module
public import Proof.LocalCalderon.CollarF2SourceProduct
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CollarD4Dist
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.ENodeGlue
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set MeasureTheory ENNReal LocalCalderon.Thm21

/-- On the interior part of the intermediate annulus the energy weight
dominates the source weight in the Caccioppoli estimate. -/
theorem transition_source_domain {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ p ∈ C.midP m s, p.2 ∈ interior C.Y →
        p ∈ C.Ωs m s ∧
          (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) ≤
            (8 / 3 : ℝ) ^ ((n : ℝ) - 1 / 2) * C.W₀ m s p := by
  obtain ⟨m₁, hcmp⟩ := D4Local.short_dist_local (n := n) K (1 / 4) (by norm_num)
  obtain ⟨m₂, hsmall⟩ := radius_small (n := n) ((1 / 4 : ℝ) ^ 18) (by positivity)
  refine ⟨max m₁ m₂, fun m hm s hs C hC p hp hy => ?_⟩
  have hr := BG.Collar_r_pos C hs.1 p.2 (m := m)
  have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos hr _
  have hzlt : C.z m s p.2 < 1 / 4 := by
    have h := Real.rpow_lt_rpow hr.le (hsmall m ((le_max_right _ _).trans hm) s hs C p.2 hp.1)
      (by norm_num : 0 < (1 / 18 : ℝ))
    have hpow : ((1 / 4 : ℝ) ^ (18 : ℕ)) ^ (1 / 18 : ℝ) = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    rwa [hpow] at h
  have hrz : C.r m s p.2 ≤ C.z m s p.2 / 4 := by
    have hpow : C.z m s p.2 ^ (18 : ℕ) = C.r m s p.2 := by
      unfold Collar.z
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    have hl := pow_le_pow_of_le_one hz.le (by linarith : C.z m s p.2 ≤ 1)
      (by norm_num : 1 ≤ (17 : ℕ))
    rw [pow_one] at hl
    rw [← hpow, pow_succ]
    have := mul_le_mul_of_nonneg_right (hl.trans hzlt.le) hz.le
    linarith
  have hfinite := (hp.2.2.trans ENNReal.ofReal_lt_top).ne
  have hd : C.z m s p.2 / 2 < C.d p.1 p.2 :=
    (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hfinite).1 hp.2.1
  have hne : p.1 ≠ p.2 := by
    intro h
    have hself := C.enode_ed_self (C.Y_sub_Ω hp.1)
    have hh := hp.2.1
    rw [h, hself] at hh
    exact not_lt_bot hh
  have hnear : C.ed p.1 p.2 ≤ ENNReal.ofReal (10 * C.z m s p.2) :=
    hp.2.2.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hcomp := (abs_le.mp (hcmp m ((le_max_left _ _).trans hm) s hs C hC
    p.1 p.2 hp.1 hne hnear)).1
  have hl : 3 / 4 * (C.d p.1 p.2 / C.r m s p.2) ≤ C.ell m s p := by linarith
  have hdiv : C.z m s p.2 / C.r m s p.2 / 2 < C.d p.1 p.2 / C.r m s p.2 := by
    rw [div_right_comm]
    exact (div_lt_div_iff_of_pos_right hr).2 hd
  have hratio : 4 ≤ C.z m s p.2 / C.r m s p.2 := by
    apply (le_div_iff₀ hr).2
    linarith
  have hℓ : 1 < C.ell m s p := by linarith
  refine ⟨⟨hy, (C.enode_midP_sub_domain m s hp).1, hℓ,
    hp.2.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩, ?_⟩
  have hk : 0 ≤ (n : ℝ) - 1 / 2 := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  unfold Collar.W₀
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8 / 3) (zero_le_one.trans hℓ.le)]
  exact Real.rpow_le_rpow (div_nonneg hz.le hr.le) (by linarith) hk

/-- The Caccioppoli source term, including the square of the center cutoff,
is controlled by the actual annulus data. -/
theorem transition_source_of_traceHyp_ordered {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ)
    (σ θ : ℝ) (hreg : Regime n σ θ) :
    ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ CF : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ (CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
          (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
          (Adom : Set (E n)) (J a : E n → ℂ),
          MeasurableSet Adom → tsupport C.χ ⊆ Adom →
          C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
          (∫⁻ p in C.midP m s, ENNReal.ofReal (C.χ p.2 ^ 2 *
            (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) * ‖F₀ p‖ ^ 2)) ≤
            ENNReal.ofReal (CF ^ 2 * M) * C.As2 m s θ Adom J a := by
  obtain ⟨m₁, M, hM, hsrc⟩ := weighted_cutoff_source_ordered hn K σ θ hreg
  obtain ⟨m₂, hmid⟩ := transition_source_domain hn K
  let D : ℝ := (8 / 3 : ℝ) ^ ((n : ℝ) - 1 / 2)
  have hD : 0 ≤ D := Real.rpow_nonneg (by norm_num) _
  refine ⟨max m₁ m₂, D * M, mul_nonneg hD hM,
    fun m hm CF s hs C hC CH Cprep L₁ L₂ H F₀ DH D2H Adom J a hAd hAdχ hTrace => ?_⟩
  let S := C.midP m s ∩ Prod.snd ⁻¹' tsupport C.χ
  have hSm : MeasurableSet S := (C.midP_measurableSet m s).inter
    ((isClosed_tsupport _).measurableSet.preimage measurable_snd)
  have hS : S ⊆ C.Ωs m s := fun p hp =>
    (hmid m ((le_max_right _ _).trans hm) s hs C hC p hp.1 (C.χ_supp hp.2)).1
  let f (p : P n) := ENNReal.ofReal (C.W₀ m s p * ‖(C.χ p.2 : ℂ) * 1 * F₀ p‖ ^ 2)
  let g (p : P n) := ENNReal.ofReal (C.χ p.2 ^ 2 *
    (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) * ‖F₀ p‖ ^ 2)
  have hg : ∀ p ∈ C.midP m s, g p ≤ S.indicator (fun q => ENNReal.ofReal D * f q) p := by
    intro p hp
    by_cases hχ : p.2 ∈ tsupport C.χ
    · have hps : p ∈ S := ⟨hp, hχ⟩
      have hW := (hmid m ((le_max_right _ _).trans hm) s hs C hC p hp (C.χ_supp hχ)).2
      rw [indicator_of_mem hps]
      dsimp [g, f]
      rw [mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (C.χ_range _).1,
        mul_pow, ← ENNReal.ofReal_mul hD]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW (sq_nonneg (C.χ p.2))) (sq_nonneg ‖F₀ p‖)]
    · have hps : p ∉ S := fun h => hχ h.2
      simp [g, hps, image_eq_zero_of_notMem_tsupport hχ]
  have hrest : (∫⁻ p in C.midP m s, S.indicator (fun q => ENNReal.ofReal D * f q) p) =
      ∫⁻ p in S, ENNReal.ofReal D * f p := by
    rw [lintegral_indicator hSm, Measure.restrict_restrict hSm, inter_eq_left.mpr
      (show S ⊆ C.midP m s from fun _ h => h.1)]
  refine (setLIntegral_mono' (C.midP_measurableSet m s) hg).trans ?_
  rw [hrest, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc (CF ^ 2) D M, mul_comm (CF ^ 2) D, mul_assoc D, ENNReal.ofReal_mul hD, mul_assoc]
  apply mul_le_mul_right
  refine (lintegral_mono_set hS).trans ?_
  exact hsrc m ((le_max_left _ _).trans hm) CF s hs C hC CH Cprep L₁ L₂ H F₀ DH D2H
    Adom J a (fun _ => 1) hAd hAdχ (fun _ => by simp) hTrace

theorem transition_source_of_traceHyp {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ)
    (σ θ CF : ℝ) (hreg : Regime n σ θ) :
    ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ (CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
          (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
          (Adom : Set (E n)) (J a : E n → ℂ),
          MeasurableSet Adom → tsupport C.χ ⊆ Adom →
          C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
          (∫⁻ p in C.midP m s, ENNReal.ofReal (C.χ p.2 ^ 2 *
            (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) * ‖F₀ p‖ ^ 2)) ≤
            ENNReal.ofReal M * C.As2 m s θ Adom J a := by
  obtain ⟨m₀, M, hM, h⟩ := transition_source_of_traceHyp_ordered hn K σ θ hreg
  exact ⟨m₀, CF ^ 2 * M, by positivity, fun m hm => h m hm CF⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.transition_source_domain
#print axioms LocalCalderon.Thm21.Geom.Trace.transition_source_of_traceHyp
#print axioms LocalCalderon.Thm21.Geom.Trace.transition_source_of_traceHyp_ordered
