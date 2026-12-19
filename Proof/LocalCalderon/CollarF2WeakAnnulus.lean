module
public import Proof.LocalCalderon.CollarF2WeakCoordinates
import Proof.LocalCalderon.CollarF2DensityJets
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.ENodeE1Cut
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TauCeti TopologicalSpace LocalCalderon.Thm21
open scoped Topology ContDiff ENNReal
variable {n : ℕ}

/-- The normalized annulus Caccioppoli estimate for weak H² kernels. The
forcing is read from the actual factor jets on the test support. -/
theorem weak_annulus_of_factor_jet_equations (K : ℕ → ℝ) (Kc : ℝ) (hKc : 0 ≤ Kc) :
    ∃ B ≥ 0, ∀ (C : Collar n), C.Bounded K → ∀ L₁ L₂ : Op n,
      C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ → ∀ (m : ℕ) (s : ℝ) (O : Opens (P n)),
      ∀ (Φ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (F₀ : P n → ℂ)
        (ψ P j z F : E (n + n) → ℝ) (L : ℝ),
        HasWeakFDerivOn volume O Φ DH → HasWeakFDerivOn volume O DH D2H →
        (∀ (Q : Set (Thm21.P n)), Q ⊆ O → IsCompact Q → MemLp Φ 2 (volume.restrict Q) ∧
          MemLp DH 2 (volume.restrict Q) ∧ MemLp D2H 2 (volume.restrict Q)) →
        0 ≤ L → ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∀ x ∈ tsupport ψ, PU.peInv x ∈ C.midP m s ∧ PU.peInv x ∈ O) →
        (∀ᵐ x, x ∈ tsupport ψ →
          factorJet L₁ Prod.fst axisLeft Φ DH D2H (PU.peInv x) = 0 ∧
          factorJet L₂ Prod.snd axisRight Φ DH D2H (PU.peInv x) = F₀ (PU.peInv x)) →
        let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
        let H := Φ ∘ PU.peInv
        let G := jetGradientNorm (fromProductD1 DH)
        (∀ᵐ x, 0 ≤ ψ x ∧ ψ x ≤ P x ∧ 0 < z x ∧ z x ≤ 1 ∧ 0 ≤ F x) →
        (∀ᵐ x, ‖fderiv ℝ ψ x‖ ≤ L * (P x / z x) + j x) →
        (∀ᵐ x, x ∈ tsupport ψ → up * ‖F₀ (PU.peInv x)‖ ≤ F x) →
        Integrable (fun x => (ψ x * G x) ^ 2) →
        Integrable (fun x => (P x / z x * ‖H x‖) ^ 2) →
        Integrable (fun x => (j x * ‖H x‖) ^ 2) →
        Integrable (fun x => (P x * z x * F x) ^ 2) →
        let lo := (K 0)⁻¹ ^ n / (1 + (n : ℝ) ^ 2 * K 0)
        let a := ((n + n : ℕ) : ℝ) ^ 2 * (up * K 0)
        (∫ x, (ψ x * G x) ^ 2) ≤
          (2 / lo) * ((8 * a ^ 2 * L ^ 2 / lo + 2 * B ^ 2 / lo + 2 * up * Kc + 1 / 2) *
            (∫ x, (P x / z x * ‖H x‖) ^ 2) +
            (8 * a ^ 2 / lo) * (∫ x, (j x * ‖H x‖) ^ 2) +
            (1 / 2 : ℝ) * ∫ x, (P x * z x * F x) ^ 2) := by
  obtain ⟨B, hB, hforcing⟩ := normalized_jet_divergence_bound (n := n) K Kc hKc
  refine ⟨B, hB, fun C hC L₁ L₂ hL₁ hL₂ m s O Φ DH D2H F₀ ψ P j z F L hH hDH hLp
    hL hψ hψc hmid hPDE hweights hDψ hF₀ hGi hUi hJi hFi => ?_⟩
  let up := (1 + (n : ℝ) ^ 2 * K 0) ^ n
  let lo := (K 0)⁻¹ ^ n / (1 + (n : ℝ) ^ 2 * K 0)
  let a := ((n + n : ℕ) : ℝ) ^ 2 * (up * K 0)
  let H := Φ ∘ PU.peInv
  let D1 := fromProductD1 DH
  let D2 := fromProductD2 D2H
  let G := jetGradientNorm D1
  have hK := D4Local.K0_pos C hC
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have ha : 0 ≤ a := by dsimp [a, up]; positivity
  have hup : 0 ≤ up := by dsimp [up]; positivity
  have hΩ (x : E (n + n)) (hx : x ∈ tsupport ψ) :
      (PU.peInv x).1 ∈ C.Ω ∧ (PU.peInv x).2 ∈ C.Ω := by
    have hp := (hmid x hx).1
    exact ⟨E12.e12_mem_Ω_of_ed_lt C (hp.2.2.trans ENNReal.ofReal_lt_top), C.Y_sub_Ω hp.1⟩
  obtain ⟨A, hA, hAeq⟩ := normalizedProductMatrix_extension C hψc hΩ
  obtain ⟨hH', hDH', hLp'⟩ := weak_jets_to_euclidean hH hDH hLp
  let R := fun x => -(∑ i, jetFluxDeriv A D1 D2 i i x)
  let E₀ := fun x => (weakFluxPrincipal A D1 ψ x).re
  let C₀ := fun x => weakFluxCutoff A H D1 ψ x
  let V₀ := fun x => R x * ((ψ x : ℂ) ^ 2 * star (H x))
  let T := fun x => (V₀ x).re - (C₀ x).re
  obtain ⟨hVi, hEi, hCi, htest⟩ := weak_weighted_flux hH' hDH' hLp' hA hψ hψc
    (fun x hx => (hmid x hx).2)
  have hEll : ∀ᵐ x, lo * (ψ x * G x) ^ 2 ≤ E₀ x := hweights.mono fun x hx =>
    (weakFlux_test_bounds C hC (H := H) (G := D1)
      (fun h => hΩ x (subset_tsupport ψ h))
      (fun h => (hAeq x (subset_tsupport ψ h)).self_of_nhds) hx.1).1
  have hC₀ : ∀ᵐ x, ‖C₀ x‖ ≤ 2 * a * ψ x * G x * ‖fderiv ℝ ψ x‖ * ‖H x‖ :=
    hweights.mono fun x hx => (weakFlux_test_bounds C hC (H := H) (G := D1)
      (fun h => hΩ x (subset_tsupport ψ h))
      (fun h => (hAeq x (subset_tsupport ψ h)).self_of_nhds) hx.1).2
  have hG (x : E (n + n)) : 0 ≤ G x := Real.sqrt_nonneg _
  have hterm : ∀ᵐ x, T x ≤ 2 * a * ψ x * G x * (L * (P x / z x) + j x) * ‖H x‖ +
        ψ x ^ 2 * (F x * ‖H x‖ + B * G x * ‖H x‖ + (2 * up * Kc) * ‖H x‖ ^ 2) := by
    filter_upwards [hweights, hDψ, hF₀, hPDE, hC₀] with x hx hdx hFx hPx hCx
    by_cases hp : x ∈ tsupport ψ
    · let p := PU.peInv x
      have he : PU.pe n p = x := (PU.pe n).apply_symm_apply x
      have hbnd := hforcing C hC L₁ L₂ hL₁ hL₂ p (hΩ x hp).1 (hΩ x hp).2
        Φ DH D2H (F₀ p) (hPx hp).1 (hPx hp).2 A
        (fun i j => ((hA i j).differentiable (by simp)) _) (by rw [he]; exact hAeq x hp)
      dsimp only at hbnd
      rw [he] at hbnd
      have hR : ‖R x‖ ≤ F x + B * G x + (2 * up * Kc) * ‖H x‖ :=
        hbnd.trans (add_le_add (add_le_add (hFx hp) le_rfl) le_rfl)
      have hV : (V₀ x).re ≤ ψ x ^ 2 *
          (F x * ‖H x‖ + B * G x * ‖H x‖ + (2 * up * Kc) * ‖H x‖ ^ 2) := by
        refine (Complex.re_le_norm _).trans ?_
        dsimp [V₀]
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.1, Complex.norm_conj]
        have hs := mul_le_mul_of_nonneg_right hR (mul_nonneg (sq_nonneg (ψ x)) (norm_nonneg (H x)))
        exact hs.trans_eq (by ring)
      have hC' : -(C₀ x).re ≤ 2 * a * ψ x * G x *
          (L * (P x / z x) + j x) * ‖H x‖ := by
        have hc : -(C₀ x).re ≤ ‖C₀ x‖ := by simpa only [Complex.neg_re, norm_neg] using (Complex.re_le_norm (-(C₀ x)))
        refine hc.trans ?_
        refine hCx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx ?_) (norm_nonneg _))
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hx.1) (hG x)
      dsimp [T]
      linarith
    · have hzψ : ψ x = 0 := image_eq_zero_of_notMem_tsupport hp
      simp [T, V₀, C₀, weakFluxCutoff, hzψ]
  exact caccioppoli_transition hlo ha hL hB (by positivity)
    (hweights.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
      hG x, norm_nonneg _, hx.2.2.2.2⟩) hEll hterm
    (Complex.reCLM.integrable_comp hEi) ((Complex.reCLM.integrable_comp hVi).sub
      (Complex.reCLM.integrable_comp hCi)) hGi hUi hJi hFi htest

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.weak_annulus_of_factor_jet_equations
