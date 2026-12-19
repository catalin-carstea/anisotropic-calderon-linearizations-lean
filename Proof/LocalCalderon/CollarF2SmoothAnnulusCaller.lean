module

public import Proof.LocalCalderon.CollarF2MetricFlux
import Proof.LocalCalderon.CollarF2NormalizedOp
public import Proof.LocalCalderon.CollarF2Pulse
import Proof.LocalCalderon.CollarF2DensityJets
import Proof.LocalCalderon.ENodeE1Cut
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.InteriorH2Calc
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory LocalCalderon.Thm21
open scoped ContDiff Topology
variable {n : ℕ}

/-- Smooth Caccioppoli on the collar for actual normalized slice operators.
The support condition is imposed on the entire test support in the Euclidean
product chart. The density is extended only for the integration by parts. -/
theorem smooth_annulus_of_slice_equations (K : ℕ → ℝ) (Kc : ℝ) (hKc : 0 ≤ Kc) :
    ∃ B ≥ 0, ∀ (C : Collar n), C.Bounded K → ∀ L₁ L₂ : Op n,
      C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ → ∀ (m : ℕ) (s : ℝ),
      ∀ (Φ : P n → ℂ), ContDiff ℝ 2 Φ → ∀ (F₀ : P n → ℂ) (ψ P j z F : E (n + n) → ℝ) (L : ℝ),
        0 ≤ L → ContDiff ℝ 1 ψ → HasCompactSupport ψ →
        (∀ x ∈ tsupport ψ, PU.peInv x ∈ C.midP m s) →
        (∀ x ∈ tsupport ψ, inX L₁.app Φ (PU.peInv x) = 0 ∧
          inY L₂.app Φ (PU.peInv x) = F₀ (PU.peInv x)) →
        let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
        let H := Φ ∘ (PU.pe n).symm
        (∀ᵐ x, 0 ≤ ψ x ∧ ψ x ≤ P x ∧ 0 < z x ∧ z x ≤ 1 ∧ 0 ≤ F x) →
        (∀ᵐ x, ‖fderiv ℝ ψ x‖ ≤ L * (P x / z x) + j x) →
        (∀ᵐ x, x ∈ tsupport ψ → up * ‖F₀ (PU.peInv x)‖ ≤ F x) →
        Integrable (fun x => (ψ x * coordinateGradientNorm H x) ^ 2) →
        Integrable (fun x => (P x / z x * ‖H x‖) ^ 2) →
        Integrable (fun x => (j x * ‖H x‖) ^ 2) →
        Integrable (fun x => (P x * z x * F x) ^ 2) →
        let lo := (K 0)⁻¹ ^ n / (1 + (n : ℝ) ^ 2 * K 0)
        let a := ((n + n : ℕ) : ℝ) ^ 2 * (up * K 0)
        (∫ x, (ψ x * coordinateGradientNorm H x) ^ 2) ≤
          (2 / lo) * ((8 * a ^ 2 * L ^ 2 / lo + 2 * B ^ 2 / lo + 2 * up * Kc + 1 / 2) *
            (∫ x, (P x / z x * ‖H x‖) ^ 2) +
            (8 * a ^ 2 / lo) * (∫ x, (j x * ‖H x‖) ^ 2) +
            (1 / 2 : ℝ) * ∫ x, (P x * z x * F x) ^ 2) := by
  obtain ⟨B, hB, hforcing⟩ := normalized_slice_divergence_bound (n := n) K Kc hKc
  refine ⟨B, hB, fun C hC L₁ L₂ hL₁ hL₂ m s Φ hΦ F₀ ψ P j z F L hL hψ hψc
    hmid hPDE hweights hDψ hF₀ hGi hUi hJi hFi => ?_⟩
  let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
  let H := Φ ∘ (PU.pe n).symm
  have hK := D4Local.K0_pos C hC
  have hH₂ : ContDiff ℝ 2 H := hΦ.comp (PU.pe n).symm.contDiff
  have hΩ (x : E (n + n)) (hx : x ∈ tsupport ψ) :
      (PU.peInv x).1 ∈ C.Ω ∧ (PU.peInv x).2 ∈ C.Ω := by
    have hp := hmid x hx
    exact ⟨E12.e12_mem_Ω_of_ed_lt C (hp.2.2.trans ENNReal.ofReal_lt_top), C.Y_sub_Ω hp.1⟩
  obtain ⟨A, hA, hAeq⟩ := normalizedProductMatrix_extension C hψc hΩ
  have hQ (i : Fin (n + n)) : ContDiff ℝ 1 (complexFlux A H i) := by
    unfold complexFlux
    exact ContDiff.sum fun j _ =>
      (Complex.ofRealCLM.contDiff.comp ((hA i j).of_le (by simp))).mul (IH.contDiff_d1 (N := 1) (hH₂.of_le (by decide)) j)
  let R (x : E (n + n)) := (tsupport ψ).indicator (fun x => -(∑ i, d1 (complexFlux A H i) i x)) x
  have hRtest (x : E (n + n)) (hx : x ∈ tsupport ψ) :
      -(∑ i, d1 (complexFlux A H i) i x) = R x := (indicator_of_mem hx (fun x => -(∑ i, d1 (complexFlux A H i) i x))).symm
  have hREST : ∀ᵐ x, ‖R x‖ ≤ F x + B * coordinateGradientNorm H x + (2 * up * Kc) * ‖H x‖ := by
    filter_upwards [hweights, hF₀] with x hx hFx
    by_cases hp : x ∈ tsupport ψ
    · let p := PU.peInv x
      have he : PU.pe n p = x := (PU.pe n).apply_symm_apply x
      have hbnd := hforcing C hC L₁ L₂ hL₁ hL₂ p (hΩ x hp).1 (hΩ x hp).2 Φ hΦ.contDiffAt
        (F₀ p) (hPDE x hp).1 (hPDE x hp).2 A
        (fun i j => ((hA i j).differentiable (by simp)) _)
        (by rw [he]; exact hAeq x hp)
      dsimp only at hbnd
      rw [he] at hbnd
      rw [← hRtest x hp]
      exact hbnd.trans (add_le_add (add_le_add (hFx hp) le_rfl) le_rfl)
    · simp only [R, indicator_of_notMem hp, norm_zero]
      exact add_nonneg (add_nonneg hx.2.2.2.2 (mul_nonneg hB (Real.sqrt_nonneg _)))
        (by dsimp [up]; positivity)
  have hH₁ := hH₂.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  obtain ⟨hEi, hTi⟩ := smooth_weighted_test_integrable hQ hH₁ hψ hψc hRtest
  exact normalized_transition_caccioppoli C hC m s hL hB
    (by positivity) hH₁ hψ hψc hQ hRtest
    (fun x hx => hmid x (subset_tsupport ψ hx))
    (fun x hx => (hAeq x (subset_tsupport ψ hx)).self_of_nhds)
    hweights hDψ hREST hEi hTi hGi hUi hJi hFi


/-- The normalized Caccioppoli estimate for the compact cutoff from (outer).
Its data integrals can be supplied by any pointwise majorants of the displayed
pulse weights on the compact support. -/
theorem smooth_pulse_caccioppoli (K : ℕ → ℝ) (Kc : ℝ) (hKc : 0 ≤ Kc)
    {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) (hξr : ∀ t, ξ t ∈ Icc 0 1)
    (hξs : tsupport ξ ⊆ Ioo (3 / 4 : ℝ) (5 / 2))
    {M : ℝ} (hM : ∀ j ≤ 1, ∀ t, ‖iteratedFDeriv ℝ j ξ t‖ ≤ M) (q : ℝ) :
    ∃ m₀ : ℕ, ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧ ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → ∀ L₁ L₂ : Op n,
        C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (Φ : P n → ℂ), ContDiff ℝ 2 Φ → ∀ (F₀ : P n → ℂ),
        (∀ p ∈ tsupport (transitionPulse C m s ξ q),
          inX L₁.app Φ p = 0 ∧ inY L₂.app Φ p = F₀ p) →
      ∀ (P j z F : E (n + n) → ℝ),
        let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
        let V := ‖(PU.pe n).symm.toContinuousLinearMap‖
        let ψ := transitionPulse C m s ξ q ∘ (PU.pe n).symm
        let H := Φ ∘ (PU.pe n).symm
        (∀ᵐ x, 0 ≤ ψ x ∧ ψ x ≤ P x ∧ 0 < z x ∧ z x ≤ 1 ∧
          0 ≤ F x ∧ 0 ≤ L * V * (P x / z x) + j x) →
        (∀ᵐ x, x ∈ tsupport ψ →
          z x = C.z m s (PU.peInv x).2 ∧
          C.χ (PU.peInv x).2 * C.r m s (PU.peInv x).2 ^ q ≤ P x ∧
          V * (C.r m s (PU.peInv x).2 ^ q *
            ‖fderiv ℝ (fun p : Thm21.P n => C.χ p.2) (PU.peInv x)‖) ≤ j x ∧
          up * ‖F₀ (PU.peInv x)‖ ≤ F x) →
        Integrable (fun x => (ψ x * coordinateGradientNorm H x) ^ 2) →
        Integrable (fun x => (P x / z x * ‖H x‖) ^ 2) →
        Integrable (fun x => (j x * ‖H x‖) ^ 2) →
        Integrable (fun x => (P x * z x * F x) ^ 2) →
        let lo := (K 0)⁻¹ ^ n / (1 + (n : ℝ) ^ 2 * K 0)
        let a := ((n + n : ℕ) : ℝ) ^ 2 * (up * K 0)
        (∫ x, (ψ x * coordinateGradientNorm H x) ^ 2) ≤
          (2 / lo) * ((8 * a ^ 2 * (L * V) ^ 2 / lo + 2 * B ^ 2 / lo + 2 * up * Kc + 1 / 2) *
            (∫ x, (P x / z x * ‖H x‖) ^ 2) +
            (8 * a ^ 2 / lo) * (∫ x, (j x * ‖H x‖) ^ 2) +
            (1 / 2 : ℝ) * ∫ x, (P x * z x * F x) ^ 2) := by
  obtain ⟨m₀, L, hL, hpulse⟩ := transitionPulse_regular (n := n) K hξ hξr hξs hM q
  obtain ⟨B, hB, hann⟩ := smooth_annulus_of_slice_equations (n := n) K Kc hKc
  refine ⟨m₀, L, B, hL, hB, fun m hm s hs C hC L₁ L₂ hL₁ hL₂ Φ hΦ F₀ hPDE
    P j z F hweights hdom hGi hUi hJi hFi => ?_⟩
  let V := ‖(PU.pe n).symm.toContinuousLinearMap‖
  let ψ₀ := transitionPulse C m s ξ q
  let ψ := ψ₀ ∘ (PU.pe n).symm
  obtain ⟨hψ₀, hψ₀c, hmid, hDψ₀⟩ := hpulse m hm s hs C hC
  have hψ : ContDiff ℝ 1 ψ := (hψ₀.of_le (by simp)).comp (PU.pe n).symm.contDiff
  have hψc : HasCompactSupport ψ := hψ₀c.comp_homeomorph (PU.pe n).symm.toHomeomorph
  have hsupp : tsupport ψ = (PU.pe n).symm ⁻¹' tsupport ψ₀ := by
    unfold tsupport ψ
    rw [Function.support_comp_eq_preimage]
    exact ((PU.pe n).symm.toHomeomorph.preimage_closure (Function.support ψ₀)).symm
  have hsupp' (x : E (n + n)) (hx : x ∈ tsupport ψ) : PU.peInv x ∈ tsupport ψ₀ := by rwa [hsupp] at hx
  refine hann C hC L₁ L₂ hL₁ hL₂ m s Φ hΦ F₀ ψ P j z F (L * V)
    (mul_nonneg hL (norm_nonneg _)) hψ hψc (fun x hx => hmid (hsupp' x hx))
    (fun x hx => hPDE _ (hsupp' x hx)) ?_ ?_ ?_ hGi hUi hJi hFi
  · exact hweights.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩
  · filter_upwards [hweights, hdom] with x hx hdomx
    by_cases hp : x ∈ tsupport ψ
    · obtain ⟨hzx, hPx, hjx, -⟩ := hdomx hp
      have hfd := (((hψ₀.differentiable (by simp)) (PU.peInv x)).hasFDerivAt.comp x
        (PU.pe n).symm.hasFDerivAt).fderiv
      change ‖fderiv ℝ (transitionPulse C m s ξ q ∘ PU.peInv) x‖ ≤ _
      rw [hfd]
      calc
        _ ≤ ‖fderiv ℝ ψ₀ (PU.peInv x)‖ * V := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ _ * V := mul_le_mul_of_nonneg_right (hDψ₀ (PU.peInv x)) (norm_nonneg _)
        _ ≤ (L * V) * (P x / z x) + j x := by
          rw [add_mul]
          have h₁ := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hPx (hzx ▸ hx.2.2.1).le)
            (mul_nonneg hL (show 0 ≤ V from norm_nonneg _))
          rw [← hzx] at h₁
          have h₂ : C.r m s (PU.peInv x).2 ^ q *
              ‖fderiv ℝ (fun p : Thm21.P n => C.χ p.2) (PU.peInv x)‖ * V ≤ j x := by
            rwa [mul_comm _ V]
          refine add_le_add ?_ h₂
          rw [← hzx]
          exact (le_of_eq (by ring : L * (C.χ (PU.peInv x).2 * C.r m s (PU.peInv x).2 ^ q / z x) * V =
            (L * V) * (C.χ (PU.peInv x).2 * C.r m s (PU.peInv x).2 ^ q / z x))).trans h₁
    · rw [(notMem_tsupport_iff_eventuallyEq.1 hp).fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
      exact hx.2.2.2.2.2
  · exact hdom.mono fun x hx hx' => (hx hx').2.2.2

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.smooth_annulus_of_slice_equations

#print axioms LocalCalderon.Thm21.Geom.Trace.smooth_pulse_caccioppoli
