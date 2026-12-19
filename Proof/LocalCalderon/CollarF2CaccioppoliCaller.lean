module
public import Proof.LocalCalderon.CollarF2PulseTransfer
import Proof.LocalCalderon.CollarF2Preparation
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.CollarD4Comp
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TopologicalSpace ENNReal LocalCalderon.Thm21
open scoped ContDiff Topology
variable {n : ℕ}

private theorem transitionProfile_bounded :
    ∃ (ξ : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ ξ ∧ (∀ t, ξ t ∈ Icc 0 1) ∧
      (∀ t ∈ Icc 1 2, ξ t = 1) ∧ tsupport ξ ⊆ Ioo (3 / 4 : ℝ) (5 / 2) ∧
      (∀ j ≤ 1, ∀ t, ‖iteratedFDeriv ℝ j ξ t‖ ≤ M) := by
  obtain ⟨ξ, hξ, hξr, hξ1, hξs⟩ := exists_transition_profile
  have hcompact : IsCompact (tsupport ξ) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport ξ) (hξs.trans Ioo_subset_Icc_self)
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image (hξ.continuous_fderiv (by simp)).norm.continuousOn
  refine ⟨ξ, max 1 B, hξ, hξr, hξ1, hξs, fun j hj t => ?_⟩
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hξr t).1]
    exact (hξr t).2.trans (le_max_left _ _)
  · rw [norm_iteratedFDeriv_one]
    by_cases ht : t ∈ tsupport ξ
    · exact (hB ⟨t, ht, rfl⟩).trans (le_max_right _ _)
    · rw [fderiv_of_notMem_tsupport ℝ ht, norm_zero]
      exact zero_le_one.trans (le_max_left _ _)

/-- The actual weak annulus estimate eliminates the closed transition gradient.
Its hypotheses record the genuine factor equations and local L² source explicitly. -/
theorem transition_caccioppoli_of_weak_jets_ordered (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (hKc : 0 ≤ Kc)
    (σ θ : ℝ) (hreg : Regime n σ θ) :
    ∃ m₀ : ℕ, ∃ D ≥ 0, ∀ m ≥ m₀, ∀ CF Cprep : ℝ, ∃ B ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (CH : ℝ) (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (Adom : Set (E n)) (J a : E n → ℂ),
        MeasurableSet Adom → tsupport C.χ ⊆ Adom →
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        (∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp F₀ 2 (volume.restrict Q)) →
        (∀ᵐ p ∂(volume.restrict (C.Ωs m s)),
          factorJet L₁ Prod.fst axisLeft H DH D2H p = 0 ∧
          factorJet L₂ Prod.snd axisRight H DH D2H p = F₀ p) →
        transitionCommIntegral C m s H DH ≤
          ENNReal.ofReal B * C.As2 m s θ Adom J a + ENNReal.ofReal D * transitionIntegral C m s H := by
  by_cases hK : 0 < K 0
  · obtain ⟨ξ, M, hξ, hξr, hξone, hξs, hM⟩ := transitionProfile_bounded
    let q := transitionExponent n
    obtain ⟨m₁, L, B₁, hL, hB₁, hpulse⟩ := weak_pulse_exact K Kc hKc hn hξ hξr hξs hM q
    obtain ⟨m₂, Bs, hBs, hsrc⟩ := transition_source_of_traceHyp_ordered hn K σ θ hreg
    obtain ⟨m₃, hsplit⟩ := transitionComm_integral_eq hn K
    obtain ⟨m₄, _, _, hregular⟩ := transitionPulse_regular (n := n) K hξ hξr hξs hM q
    obtain ⟨m₅, hmidΩ⟩ := transition_source_domain hn K
    obtain ⟨m₆, hdom⟩ := cutoff_domains (n := n) K
    let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
    let V := ‖(PU.pe n).symm.toContinuousLinearMap‖
    let P := ((n + n : ℕ) : ℝ) * ‖(PU.pe n).toContinuousLinearMap‖
    let lo := (K 0)⁻¹ ^ n / (1 + (n : ℝ) ^ 2 * K 0)
    let b := ((n + n : ℕ) : ℝ) ^ 2 * (up * K 0)
    let E₁ := 8 * b ^ 2 * (L * V) ^ 2 / lo + 2 * B₁ ^ 2 / lo + 2 * up * Kc + 1 / 2
    let E₂ := 8 * b ^ 2 / lo
    let U := P ^ 2 * (2 / lo)
    let D := U * E₁ + 1
    have hlo : 0 < lo := by dsimp [lo]; positivity
    have hup : 0 ≤ up := by dsimp [up]; positivity
    have hE₁ : 0 ≤ E₁ := by dsimp [E₁]; positivity
    have hE₂ : 0 ≤ E₂ := by dsimp [E₂]; positivity
    have hU : 0 ≤ U := by dsimp [U]; positivity
    have hD : 0 ≤ D := by dsimp [D]; positivity
    refine ⟨max m₁ (max m₂ (max m₃ (max m₄ (max m₅ m₆)))), D, hD, fun m hm CF Cprep => ?_⟩
    have hm₂ := (le_max_right m₁ _).trans hm
    have hm₃ := (le_max_right m₂ _).trans hm₂
    have hm₄ := (le_max_right m₃ _).trans hm₃
    have hm₅ := (le_max_right m₄ _).trans hm₄
    obtain ⟨B₃, hB₃, hprep⟩ := cutoff_preparation_mass (n := n) (K := K) m q
      (transitionExponent_nonpos hn)
    let B₂ := CF ^ 2 * Bs
    have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
    let B := U * (E₂ * (V ^ 2 * (B₃ * max 0 Cprep)) + (1 / 2 : ℝ) * (up ^ 2 * B₂))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨B, hB, fun s hs C hC L₁ L₂ hL₁ hL₂ CH H F₀ DH D2H Adom J a hAd hAdχ hT hF₀ hPDE => ?_⟩
    let ψ₀ := transitionPulse C m s ξ q
    let S := tsupport ψ₀
    let e := (PU.pe n).symm
    let ψ := ψ₀ ∘ PU.peInv
    obtain ⟨hψ₀, hψ₀c, hS, -⟩ := hregular m ((le_max_left _ _).trans hm₄) s hs C hC
    have hψc : HasCompactSupport ψ := hψ₀c.comp_homeomorph e.toHomeomorph
    have hSχ : S ⊆ Prod.snd ⁻¹' tsupport C.χ := by
      apply closure_minimal _ ((isClosed_tsupport _).preimage continuous_snd)
      intro p hp
      exact subset_tsupport _ (fun h => hp (by simp [ψ₀, transitionPulse, h]))
    have hSΩ : S ⊆ C.Ωs m s := fun p hp =>
      (hmidΩ m ((le_max_left _ _).trans hm₅) s hs C hC p (hS hp) (C.χ_supp (hSχ hp))).1
    have hST := hSΩ.trans (hdom m ((le_max_right _ _).trans hm₅) s hs C hC).2.1
    have hsupp : tsupport ψ = e ⁻¹' S := by
      unfold ψ S tsupport
      rw [Function.support_comp_eq_preimage]
      exact (e.toHomeomorph.preimage_closure (Function.support ψ₀)).symm
    obtain ⟨O, hTO, hloc, hw, hw'⟩ := hT.1
    obtain ⟨-, -, hLp⟩ := weak_jets_to_euclidean hw hw' hloc
    have hGi := (hLp _ hψc.isCompact (fun p hp => by
      have hp' : PU.peInv p ∈ S := by rwa [hsupp] at hp
      exact hTO (hST hp'))).2.1
    have hG := compact_gradient_square hψc.isCompact hGi
      (hψ₀.continuous.comp e.continuous) subset_rfl
    have hgrad := transitionGradient_le_pulse C m hs.1 hξone DH hG
    have hpulse' := hpulse m ((le_max_left _ _).trans hm) s hs C hC L₁ L₂ hL₁ hL₂
      σ CF CH Cprep H F₀ DH D2H J a hT hF₀ hPDE
    have hSmeas := hψ₀c.isCompact.measurableSet
    obtain ⟨hvals, hcent, hsource⟩ := pulse_rhs_bounds C m hs.1 hSmeas hS H F₀ hup (show 0 ≤ V from norm_nonneg _)
    have hsrc' := hsrc m ((le_max_left _ _).trans hm₂) CF s hs C hC CH Cprep L₁ L₂
      H F₀ DH D2H Adom J a hAd hAdχ hT
    have hprep' := hprep C hC s hs.1 S hSmeas hST H DH Cprep hT.2.2.2.2.1 hT.2.2.2.2.2
    let Sdata := C.As2 m s θ Adom J a
    let I := transitionIntegral C m s H
    let Ga := ∫ x, (ψ x * jetGradientNorm (fromProductD1 DH) x) ^ 2
    let Ja := ∫ p in S, (C.χ p.2 * C.r m s p.2 ^ q / C.z m s p.2 * ‖H p‖) ^ 2
    let Ca := ∫ p in S, (V * (C.r m s p.2 ^ q * ‖fderiv ℝ (fun r : Thm21.P n => C.χ r.2) p‖) * ‖H p‖) ^ 2
    let Fa := ∫ p in S, (C.χ p.2 * C.r m s p.2 ^ q * C.z m s p.2 * (up * ‖F₀ p‖)) ^ 2
    have hJa : 0 ≤ Ja := integral_nonneg (fun _ => sq_nonneg _)
    have hCa : 0 ≤ Ca := integral_nonneg (fun _ => sq_nonneg _)
    have hFa : 0 ≤ Fa := integral_nonneg (fun _ => sq_nonneg _)
    have hreal : Ga ≤ (2 / lo) * (E₁ * Ja + E₂ * Ca + (1 / 2 : ℝ) * Fa) := hpulse'
    have hGa := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / lo),
      ENNReal.ofReal_add (add_nonneg (mul_nonneg hE₁ hJa) (mul_nonneg hE₂ hCa)) (by positivity),
      ENNReal.ofReal_add (mul_nonneg hE₁ hJa) (mul_nonneg hE₂ hCa),
      ENNReal.ofReal_mul hE₁, ENNReal.ofReal_mul hE₂,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hGa
    have hCprep : ENNReal.ofReal Cprep ≤ ENNReal.ofReal (max 0 Cprep) * Sdata :=
      (ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans
        (by have h : (1 : ℝ≥0∞) ≤ Sdata := le_self_add
            simpa only [mul_one] using mul_le_mul_right h (ENNReal.ofReal (max 0 Cprep)))
    have hcent' : ENNReal.ofReal Ca ≤ ENNReal.ofReal (V ^ 2) *
        (ENNReal.ofReal B₃ * (ENNReal.ofReal (max 0 Cprep) * Sdata)) :=
      hcent.trans (mul_le_mul_right (hprep'.trans (mul_le_mul_right hCprep _)) _)
    have hsource' : ENNReal.ofReal Fa ≤ ENNReal.ofReal (up ^ 2) * (ENNReal.ofReal B₂ * Sdata) :=
      hsource.trans (mul_le_mul_right hsrc' _)
    have hg : transitionGradientIntegral C m s DH ≤ ENNReal.ofReal U *
        (ENNReal.ofReal E₁ * I +
          ENNReal.ofReal E₂ * (ENNReal.ofReal (V ^ 2) *
            (ENNReal.ofReal B₃ * (ENNReal.ofReal (max 0 Cprep) * Sdata))) +
          ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (up ^ 2) * (ENNReal.ofReal B₂ * Sdata))) := by
      refine hgrad.trans ((mul_le_mul_right (hGa.trans (mul_le_mul_right
        (add_le_add (add_le_add (mul_le_mul_right hvals _) (mul_le_mul_right hcent' _))
          (mul_le_mul_right hsource' _)) _)) _).trans_eq ?_)
      rw [show ENNReal.ofReal U = ENNReal.ofReal (P ^ 2) * ENNReal.ofReal (2 / lo) from
        ENNReal.ofReal_mul (sq_nonneg P), mul_assoc]
    rw [hsplit m ((le_max_left _ _).trans hm₃) s hs C hC σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a hT]
    refine (add_le_add_left hg I).trans_eq ?_
    change _ = ENNReal.ofReal B * Sdata + ENNReal.ofReal D * I
    dsimp only [B, D]
    rw [ENNReal.ofReal_mul hU, ENNReal.ofReal_add
      (by positivity : 0 ≤ E₂ * (V ^ 2 * (B₃ * max 0 Cprep)))
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (up ^ 2 * B₂)),
      ENNReal.ofReal_mul hE₂, ENNReal.ofReal_mul (sq_nonneg V), ENNReal.ofReal_mul hB₃,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ENNReal.ofReal_mul (sq_nonneg up),
      ENNReal.ofReal_add (mul_nonneg hU hE₁) zero_le_one, ENNReal.ofReal_mul hU,
      ENNReal.ofReal_one]
    simp only [mul_add, add_mul, one_mul]
    ac_rfl
  · exact ⟨0, 0, le_rfl, fun _ _ _ _ => ⟨0, le_rfl,
      fun _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩⟩

theorem transition_caccioppoli_of_weak_jets (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (hKc : 0 ≤ Kc)
    (σ θ CF Cprep : ℝ) (hreg : Regime n σ θ) :
    ∃ m₀ : ℕ, ∃ D ≥ 0, ∀ m ≥ m₀, ∃ B ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (CH : ℝ) (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (Adom : Set (E n)) (J a : E n → ℂ),
        MeasurableSet Adom → tsupport C.χ ⊆ Adom →
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        (∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp F₀ 2 (volume.restrict Q)) →
        (∀ᵐ p ∂(volume.restrict (C.Ωs m s)),
          factorJet L₁ Prod.fst axisLeft H DH D2H p = 0 ∧
          factorJet L₂ Prod.snd axisRight H DH D2H p = F₀ p) →
        transitionCommIntegral C m s H DH ≤
          ENNReal.ofReal B * C.As2 m s θ Adom J a + ENNReal.ofReal D * transitionIntegral C m s H := by
  obtain ⟨m₀, D, hD, h⟩ := transition_caccioppoli_of_weak_jets_ordered hn K Kc hKc σ θ hreg
  exact ⟨m₀, D, hD, fun m hm => h m hm CF Cprep⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.transition_caccioppoli_of_weak_jets
#print axioms LocalCalderon.Thm21.Geom.Trace.transition_caccioppoli_of_weak_jets_ordered
