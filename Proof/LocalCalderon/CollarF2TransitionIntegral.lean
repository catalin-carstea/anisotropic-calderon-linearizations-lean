module
public import Proof.LocalCalderon.CollarF2RadialComm
import all Proof.LocalCalderon.CollarF2OuterReduce
public import Proof.LocalCalderon.CollarF2OuterReduce
public import Proof.LocalCalderon.CollarF2TransitionSource
import Proof.LocalCalderon.CollarF2WeakPulse
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.ENodeGlueDistance
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TauCeti TopologicalSpace ENNReal LocalCalderon.Thm21
open scoped Topology ContDiff
variable {n : ℕ}

@[expose] noncomputable def transitionGradientIntegral (C : Collar n) (m : ℕ) (s : ℝ)
    (DH : P n → P n →L[ℝ] ℂ) : ℝ≥0∞ :=
  ∫⁻ p in closedTransitionBand C m s, ENNReal.ofReal (C.χ p.2 ^ 2 *
    (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
      (C.z m s p.2)⁻¹ ^ 2 * ‖DH p‖ ^ 2)

/-- The two equivalent forms of the transition mass density. -/
theorem transitionIntegral_real_form (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    (H : P n → ℂ) :
    transitionIntegral C m s H = ∫⁻ p in C.midP m s, ENNReal.ofReal (C.χ p.2 ^ 2 *
      (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
        (C.z m s p.2)⁻¹ ^ 4 * ‖H p‖ ^ 2) := by
  rw [transitionIntegral.eq_1]
  symm
  apply lintegral_congr
  intro p
  have hrp := (BG.Collar_r_pos C hs p.2 (m := m)).le
  have hzp : 0 ≤ C.z m s p.2 := Real.rpow_nonneg hrp _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity : 0 ≤
      C.χ p.2 ^ 2 * ((C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
        C.z m s p.2 ^ (-4 : ℝ)))]
  rw [Real.rpow_neg hzp]
  have he : C.z m s p.2 ^ (4 : ℝ) = C.z m s p.2 ^ (4 : ℕ) := by
    exact_mod_cast Real.rpow_natCast (C.z m s p.2) 4
  rw [he, ← inv_pow]
  congr 1
  ring

/-- The exponent of the inner radius in the square root of the transition
gradient weight. -/
@[expose] noncomputable def transitionExponent (n : ℕ) : ℝ :=
  (((n : ℝ) - 1 / 2 - 2) / 18 - ((n : ℝ) - 1 / 2)) / 2

theorem transitionExponent_nonpos (hn : 2 ≤ n) : transitionExponent n ≤ 0 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [transitionExponent]
  linarith

/-- The real lower integral of a nonnegative function dominates the
nonnegative part of its Bochner integral. -/
theorem ofReal_integral_le_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf)).le
  · simp [integral_undef hi]

/-- The two power-weighted terms of the radial commutator integrate to the
closed transition gradient and the open middle-annulus mass. -/
theorem transitionComm_integral_eq (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ (σ CF CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
        (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J a : E n → ℂ),
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        transitionCommIntegral C m s H DH = transitionGradientIntegral C m s DH +
          transitionIntegral C m s H := by
  obtain ⟨m₁, hmidΩ⟩ := transition_source_domain hn K
  obtain ⟨m₂, hdom⟩ := cutoff_domains (n := n) K
  refine ⟨max m₁ m₂, fun m hm s hs C hC σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a hT => ?_⟩
  let M := C.midP m s
  let S := M ∩ (Prod.snd ⁻¹' tsupport C.χ)
  let B := closedTransitionBand C m s
  have hMm := C.midP_measurableSet m s
  have hSm : MeasurableSet S := hMm.inter ((isClosed_tsupport _).measurableSet.preimage measurable_snd)
  have hBm := closedTransitionBand_measurable C m s
  have hBM := closedTransitionBand_subset_midP C m hs.1
  have hSΩ : S ⊆ C.Ωs m s := fun p hp =>
    (hmidΩ m ((le_max_left _ _).trans hm) s hs C hC p hp.1 (C.χ_supp hp.2)).1
  have hST := hSΩ.trans (hdom m ((le_max_right _ _).trans hm) s hs C hC).2.1
  let w (p : P n) := C.χ p.2 ^ 2 * (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2)
  let f (p : P n) := ENNReal.ofReal (w p * (C.z m s p.2)⁻¹ ^ 2 * ‖DH p‖ ^ 2)
  let g (p : P n) := ENNReal.ofReal (w p * (C.z m s p.2)⁻¹ ^ 4 * ‖H p‖ ^ 2)
  have hpos (p : P n) : 0 ≤ w p := by
    have hrp := (BG.Collar_r_pos C hs.1 p.2 (m := m)).le
    have hzp : 0 ≤ C.z m s p.2 := Real.rpow_nonneg hrp _
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (div_nonneg hzp hrp) _)
  have hfg (p : P n) :
      ENNReal.ofReal (w p * (B.indicator (fun q =>
        (C.z m s q.2)⁻¹ ^ 2 * ‖DH q‖ ^ 2) p + (C.z m s p.2)⁻¹ ^ 4 * ‖H p‖ ^ 2)) =
        B.indicator f p + g p := by
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem hp, mul_add,
        ENNReal.ofReal_add (mul_nonneg (hpos p) (by positivity))
          (mul_nonneg (hpos p) (by positivity))]
      simp only [f, g, mul_assoc]
    · simp [hp, g, mul_assoc]
  have hg : AEMeasurable g (volume.restrict M) := by
    have hrad : ContinuousOn (fun p : P n => C.r m s p.2) S :=
      (C.enode_r_continuousOn m s).comp continuousOn_snd (fun p hp => hp.1.1)
    have hz : ContinuousOn (fun p : P n => C.z m s p.2) S :=
      hrad.rpow_const (fun p _ => Or.inl (BG.Collar_r_pos C hs.1 p.2).ne')
    have hw : ContinuousOn w S :=
      ((C.χ_smooth.continuous.comp continuous_snd).continuousOn.pow 2).mul
        ((hz.div hrad (fun p _ => (BG.Collar_r_pos C hs.1 p.2).ne')).rpow_const
          (fun p _ => Or.inl (div_ne_zero
            (Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 p.2) _).ne'
            (BG.Collar_r_pos C hs.1 p.2).ne')))
    obtain ⟨O, hTO, -, hweak, -⟩ := hT.1
    have hh := hweak.locallyIntegrableOn.aestronglyMeasurable.mono_ac
      (Measure.restrict_mono (hST.trans hTO) le_rfl).absolutelyContinuous
    have hwM : AEMeasurable (fun p => w p * (C.z m s p.2)⁻¹ ^ 4) (volume.restrict S) :=
      (hw.mul ((hz.inv₀ (fun p _ => (Real.rpow_pos_of_pos
          (BG.Collar_r_pos C hs.1 p.2) _).ne')).pow 4)).aemeasurable hSm
    have hgS : AEMeasurable g (volume.restrict S) :=
      (hwM.mul (hh.norm.aemeasurable.pow_const 2)).ennreal_ofReal
    have hInd : AEMeasurable (S.indicator g) volume := (aemeasurable_indicator_iff hSm).2 hgS
    refine hInd.mono_ac (Measure.restrict_le_self (s := M)).absolutelyContinuous |>.congr ?_
    filter_upwards [ae_restrict_mem hMm] with p hp
    by_cases hχ : p.2 ∈ tsupport C.χ
    · exact indicator_of_mem (show p ∈ S from ⟨hp, hχ⟩) g
    · have hg0 : g p = 0 := by simp [g, w, image_eq_zero_of_notMem_tsupport hχ]
      have hps : p ∉ S := fun h => hχ h.2
      rw [indicator_of_notMem hps, hg0]
  have hsplit : transitionCommIntegral C m s H DH = ∫⁻ p in M, (B.indicator f p + g p) :=
    lintegral_congr hfg
  rw [hsplit]
  rw [lintegral_add_right' _ hg, lintegral_indicator hBm, Measure.restrict_restrict hBm,
    inter_eq_left.mpr hBM]
  rw [transitionGradientIntegral, transitionIntegral_real_form C m hs.1]

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.transitionComm_integral_eq

#print axioms LocalCalderon.Thm21.Geom.Trace.transitionIntegral_real_form
