module
public import Proof.LocalCalderon.CollarF2TransitionIntegral
public import Proof.LocalCalderon.CollarF2WeakPulse
import Proof.LocalCalderon.ProductUCPAdm
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CutReg
import Proof.LocalCalderon.CollarF2Preparation
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TopologicalSpace ENNReal LocalCalderon.Thm21
open scoped ContDiff Topology
variable {n : ℕ}

/-- The gradient term in the radial commutator is bounded by the exact
weighted weak test gradient in concatenated coordinates. -/
theorem transitionGradient_le_pulse (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {ξ : ℝ → ℝ} (hξone : ∀ t ∈ Icc (1 : ℝ) 2, ξ t = 1) (DH : P n → P n →L[ℝ] ℂ) :
    let ψ₀ := transitionPulse C m s ξ (transitionExponent n)
    let ψ := ψ₀ ∘ PU.peInv
    let P := ((n + n : ℕ) : ℝ) * ‖(PU.pe n).toContinuousLinearMap‖
    Integrable (fun x => (ψ x * jetGradientNorm (fromProductD1 DH) x) ^ 2) →
    transitionGradientIntegral C m s DH ≤
      ENNReal.ofReal (P ^ 2) *
        ENNReal.ofReal (∫ x, (ψ x * jetGradientNorm (fromProductD1 DH) x) ^ 2) := by
  dsimp only
  intro hI
  let ψ₀ := transitionPulse C m s ξ (transitionExponent n)
  let ψ := ψ₀ ∘ PU.peInv
  let P := ((n + n : ℕ) : ℝ) * ‖(PU.pe n).toContinuousLinearMap‖
  let G := jetGradientNorm (fromProductD1 DH)
  let g := fun x => ENNReal.ofReal ((ψ x * G x) ^ 2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hb (p : Thm21.P n) (hp : p ∈ closedTransitionBand C m s) :
      ENNReal.ofReal (C.χ p.2 ^ 2 * (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
        (C.z m s p.2)⁻¹ ^ 2 * ‖DH p‖ ^ 2) ≤ ENNReal.ofReal (P ^ 2) * g (PU.pe n p) := by
    have hr := BG.Collar_r_pos C hs p.2 (m := m)
    have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos hr _
    have hf := (hp.2.2.trans_lt ENNReal.ofReal_lt_top).ne
    have hl : C.z m s p.2 ≤ C.d p.1 p.2 := (ENNReal.ofReal_le_iff_le_toReal hf).1 hp.2.1
    have hu : C.d p.1 p.2 ≤ 2 * C.z m s p.2 :=
      (ENNReal.le_ofReal_iff_toReal_le hf (by positivity)).1 hp.2.2
    have hξ := hξone _ ⟨(le_div_iff₀ hz).2 (by simpa using hl), (div_le_iff₀ hz).2 hu⟩
    have hψ : ψ (PU.pe n p) = C.χ p.2 * C.r m s p.2 ^ transitionExponent n := by
      have he : PU.peInv (PU.pe n p) = p := (PU.pe n).symm_apply_apply p
      simp only [ψ, Function.comp_apply, he, ψ₀, transitionPulse, hξ, mul_one]
    have hw := (pulse_weight_squares n hr (C.χ p.2)).1
    change (C.χ p.2 * C.r m s p.2 ^ transitionExponent n) ^ 2 =
      C.χ p.2 ^ 2 * (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
        (C.z m s p.2)⁻¹ ^ 2 at hw
    rw [← hw, ← hψ]
    have hg := norm_product_jet_le DH p
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2)
      (sq_nonneg (ψ (PU.pe n p)))
    rw [← ENNReal.ofReal_mul (sq_nonneg P)]
    exact ENNReal.ofReal_le_ofReal (hh.trans_eq (by dsimp [g, G, P]; ring))
  have hm := closedTransitionBand_measurable C m s
  refine (setLIntegral_mono' hm hb).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => sq_nonneg _)]
  have hpre : (∫⁻ p in closedTransitionBand C m s, g (PU.pe n p)) ≤ ∫⁻ p, g (PU.pe n p) := by
    simpa only [Measure.restrict_univ] using
      (lintegral_mono_set (μ := volume) (f := fun p => g (PU.pe n p))
        (subset_univ (closedTransitionBand C m s)))
  exact hpre.trans_eq (PU.pe_measurePreserving.lintegral_comp_emb
    (PU.pe n).toHomeomorph.measurableEmbedding g)

/-- The pulse value, center derivative and source terms are bounded by the
three exact quantities used in the annulus argument. -/
theorem pulse_rhs_bounds (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    {S : Set (P n)} (hSm : MeasurableSet S) (hS : S ⊆ C.midP m s)
    (Φ F₀ : P n → ℂ) {up V : ℝ} (hup : 0 ≤ up) (hV : 0 ≤ V) :
    let q := transitionExponent n
    ENNReal.ofReal (∫ p in S, (C.χ p.2 * C.r m s p.2 ^ q / C.z m s p.2 * ‖Φ p‖) ^ 2) ≤
      transitionIntegral C m s Φ ∧
    ENNReal.ofReal (∫ p in S, (V * (C.r m s p.2 ^ q *
                ‖fderiv ℝ (fun q : P n => C.χ q.2) p‖) * ‖Φ p‖) ^ 2) ≤
      ENNReal.ofReal (V ^ 2) * ∫⁻ p in S,
        ENNReal.ofReal ((C.r m s p.2 ^ q * ‖fderiv ℝ C.χ p.2‖) ^ 2) * ‖Φ p‖ₑ ^ 2 ∧
    ENNReal.ofReal (∫ p in S, (C.χ p.2 * C.r m s p.2 ^ q * C.z m s p.2 * (up * ‖F₀ p‖)) ^ 2) ≤
      ENNReal.ofReal (up ^ 2) * ∫⁻ p in C.midP m s,
        ENNReal.ofReal (C.χ p.2 ^ 2 *
          (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) * ‖F₀ p‖ ^ 2) := by
  let q := transitionExponent n
  have hgrad (p : P n) := pulse_weight_squares n (BG.Collar_r_pos C hs p.2 (m := m)) (C.χ p.2)
  refine ⟨(ofReal_integral_le_lower (fun _ => sq_nonneg _)).trans ?_,
    (ofReal_integral_le_lower (fun _ => sq_nonneg _)).trans ?_,
    (ofReal_integral_le_lower (fun _ => sq_nonneg _)).trans ?_⟩
  · rw [transitionIntegral_real_form C m hs]
    refine le_trans ?_ (lintegral_mono_set hS)
    apply le_of_eq
    apply lintegral_congr
    intro p
    rw [mul_pow]
    rw [show (C.χ p.2 * C.r m s p.2 ^ q / C.z m s p.2) ^ 2 = _ from (hgrad p).2.1]
    simp only [Collar.z]
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro p
    have hc : ‖fderiv ℝ (fun q : P n => C.χ q.2) p‖ ≤ ‖fderiv ℝ C.χ p.2‖ := by
      exact ((C.χ_smooth.differentiable (by simp) p.2).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt).fderiv ▸
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.norm_snd_le ℝ (E n) (E n)) (norm_nonneg (fderiv ℝ C.χ p.2))))
    have hq : 0 ≤ C.r m s p.2 ^ q := Real.rpow_nonneg (BG.Collar_r_pos C hs p.2).le _
    have hsquare := pow_le_pow_left₀ (show 0 ≤ V *
      (C.r m s p.2 ^ q * ‖fderiv ℝ (fun q : P n => C.χ q.2) p‖) * ‖Φ p‖ by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc hq) hV)
        (norm_nonneg _)) 2
    dsimp only
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hsquare.trans_eq (by rw [mul_pow, mul_pow]; ring))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set hS)
    apply le_of_eq
    apply lintegral_congr
    intro p
    rw [← ENNReal.ofReal_mul (sq_nonneg up),
      mul_pow (C.χ p.2 * C.r m s p.2 ^ transitionExponent n * C.z m s p.2),
      mul_pow up]
    rw [show (C.χ p.2 * C.r m s p.2 ^ q * C.z m s p.2) ^ 2 = _ from (hgrad p).2.2]
    congr 1
    simp only [Collar.z]
    ring

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.transitionGradient_le_pulse
#print axioms LocalCalderon.Thm21.Geom.Trace.pulse_rhs_bounds
