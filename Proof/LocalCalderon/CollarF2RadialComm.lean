module
public import Proof.LocalCalderon.CollarF2NormComm
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.CollarF2SourceGeometry
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CollarF2Omega
import Proof.LocalCalderon.ENodeGlueDistance
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CutRegRadius
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped ContDiff Topology
variable {n : ℕ}

/-- The closed band on which derivatives of the energy cutoff can occur. -/
@[expose] noncomputable def closedTransitionBand (C : Collar n) (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p.2 ∈ C.Y ∧ ENNReal.ofReal (C.z m s p.2) ≤ C.ed p.1 p.2 ∧
     C.ed p.1 p.2 ≤ ENNReal.ofReal (2 * C.z m s p.2)}

theorem closedTransitionBand_measurable (C : Collar n) (m : ℕ) (s : ℝ) :
    MeasurableSet (closedTransitionBand C m s) := by
  let Y := {p : P n | p.2 ∈ C.Y}
  have hY : MeasurableSet Y := C.Y_compact.measurableSet.preimage measurable_snd
  have hz : ContinuousOn (C.z m s) C.Y :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 18)).continuousOn.comp
      (C.enode_r_continuousOn m s) (mapsTo_univ _ _)
  have hz' : ContinuousOn (fun p : P n => C.z m s p.2) Y :=
    hz.comp continuous_snd.continuousOn (fun _ h => h)
  have h₁ : Measurable (fun p : Y => ENNReal.ofReal (C.z m s p.1.2)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hz').domRestrict.measurable
  have h₂ : Measurable (fun p : Y => ENNReal.ofReal (2 * C.z m s p.1.2)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn (hz'.const_mul 2)).domRestrict.measurable
  have he : Measurable (fun p : Y => C.ed p.1.1 p.1.2) :=
    C.enode_ed_measurable.comp measurable_subtypeVal
  have him := (MeasurableEmbedding.subtypeVal hY).measurableSet_image.mpr
    ((measurableSet_le h₁ he).inter (measurableSet_le he h₂))
  convert him using 1
  ext p
  constructor
  · exact fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩
  · rintro ⟨⟨q, hq⟩, h, rfl⟩
    exact ⟨hq, h⟩

theorem closedTransitionBand_subset_midP (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    closedTransitionBand C m s ⊆ C.midP m s := by
  intro p hp
  have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs p.2) _
  exact ⟨hp.1, ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    (show C.z m s p.2 / 2 < C.z m s p.2 by linarith)).trans_le hp.2.1,
    hp.2.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))⟩

/-- The radial commutator is controlled by the transition gradient and mass
with the exact weights of the outer estimate. -/
theorem radialComm_pointwise {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∃ B ≥ 0, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (p : P n), p ∈ C.Ωs m s →
      let k : ℝ := (n : ℝ) - 1 / 2
      ENNReal.ofReal (C.W₀ m s p * (radialCommMajorant C m s H DH p) ^ 2) ≤
        ENNReal.ofReal B * (C.midP m s).indicator (fun q =>
          ENNReal.ofReal (C.χ q.2 ^ 2 * (C.z m s q.2 / C.r m s q.2) ^ k *
            ((closedTransitionBand C m s).indicator (fun w => (C.z m s w.2)⁻¹ ^ 2 * ‖DH w‖ ^ 2) q +
              (C.z m s q.2)⁻¹ ^ 4 * ‖H q‖ ^ 2))) p := by
  obtain ⟨m₁, A, hA, hrad⟩ := energyRadialCutoff_jets (n := n) K
  obtain ⟨m₂, hW⟩ := source_region_weight hn K
  obtain ⟨m₃, hsmall⟩ := radius_small (n := n) 1 one_pos
  let k : ℝ := (n : ℝ) - 1 / 2
  let B := (5 / 2 : ℝ) ^ k * (8 * A ^ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hk : 0 ≤ k := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [k]
    linarith
  refine ⟨max (max m₁ m₂) m₃, B, hB, fun m hm s hs C hC H DH p hp => ?_⟩
  dsimp only
  let r := C.r m s p.2
  let z := C.z m s p.2
  let d := C.d p.1 p.2
  let Dr := ‖fderiv ℝ (energyRadialCutoff C m s) p‖
  let D2r := ‖fderiv ℝ (fderiv ℝ (energyRadialCutoff C m s)) p‖
  have hr : 0 < r := BG.Collar_r_pos C hs.1 p.2
  have hz : 0 < z := Real.rpow_pos_of_pos hr _
  have hy := interior_subset hp.1
  have hz₁ : z ≤ 1 := Real.rpow_le_one hr.le
    (hsmall m ((le_max_right _ _).trans hm) s hs C p.2 hy).le (by norm_num)
  have hne : p.1 ≠ p.2 := by
    intro he
    have hzero : C.ell m s p = 0 := by
      rw [Collar.ell, cdist, he, BG.cedist_self _ (CutReg.Y_sub_Ωc C hy)]
      simp
    linarith [hp.2.2.1]
  have hm' := (le_max_left (max m₁ m₂) m₃).trans hm
  obtain ⟨-, hj⟩ := hrad m ((le_max_left _ _).trans hm') s hs C hC p hp.1 hne hp.2.2.2
  have h₁ := hj 1 (by constructor <;> norm_num)
  have h₂ := hj 2 (by constructor <;> norm_num)
  by_cases hband : d / z ∈ Icc (1 : ℝ) 2
  · have hl : z ≤ d := by simpa using (le_div_iff₀ hz).1 hband.1
    have hu : d ≤ 2 * z := (div_le_iff₀ hz).1 hband.2
    have hf := (hp.2.2.2.trans ENNReal.ofReal_lt_top).ne
    have hpM : p ∈ C.midP m s := ⟨hy, (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hf).2
      (by change z / 2 < d; linarith),
      (ENNReal.lt_ofReal_iff_toReal_lt hf).2 (by change d < 3 * z; linarith)⟩
    have hpBand : p ∈ closedTransitionBand C m s := ⟨hy,
      (ENNReal.ofReal_le_iff_le_toReal hf).2 hl,
      (ENNReal.le_ofReal_iff_toReal_le hf (by positivity)).2 hu⟩
    rw [indicator_of_mem hpM, indicator_of_mem hpBand, ← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    have hweight : C.W₀ m s p ≤ (5 / 2 : ℝ) ^ k * (z / r) ^ k := by
      refine (hW m ((le_max_right _ _).trans hm') s hs C hC p hp).trans ?_
      calc
        _ ≤ (5 / 4 : ℝ) ^ k * ((2 * z) / r) ^ k :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg ENNReal.toReal_nonneg hr.le)
            ((div_le_div_iff_of_pos_right hr).2 hu) hk) (by positivity)
        _ = _ := by
          rw [show 2 * z / r = 2 * (z / r) by ring,
            Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hz.le hr.le),
            ← mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5 / 4) (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
    have hD : Dr ≤ A * z⁻¹ := by
      simpa only [Dr, norm_iteratedFDeriv_one, Int.natCast_one, zpow_neg_one] using h₁.1
    have hD2 : D2r ≤ A * z⁻¹ ^ 2 := by
      simpa only [D2r, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one,
        show (2 : ℤ) = (2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow] using h₂.1
    have hzinv : z⁻¹ ≤ z⁻¹ ^ 2 := by
      have h : 1 ≤ z⁻¹ := (one_le_inv₀ hz).2 hz₁
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (inv_nonneg.mpr hz.le)]
    have hpot : D2r + Dr ≤ 2 * A * z⁻¹ ^ 2 := by
      linarith [hD2, hD, mul_le_mul_of_nonneg_left hzinv hA]
    have hχ := (C.χ_range p.2).1
    have hnorm : radialCommMajorant C m s H DH p ≤
        C.χ p.2 * (A * z⁻¹ * ‖DH p‖ + 2 * A * z⁻¹ ^ 2 * ‖H p‖) := by
      dsimp only [radialCommMajorant]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hpot (norm_nonneg _))) hχ
    have hnon : 0 ≤ radialCommMajorant C m s H DH p := by dsimp [radialCommMajorant]; positivity
    have hsq := pow_le_pow_left₀ hnon hnorm 2
    have hsq' : (C.χ p.2 * (A * z⁻¹ * ‖DH p‖ + 2 * A * z⁻¹ ^ 2 * ‖H p‖)) ^ 2 ≤
        (8 * A ^ 2) * (C.χ p.2 ^ 2 * (z⁻¹ ^ 2 * ‖DH p‖ ^ 2 + z⁻¹ ^ 4 * ‖H p‖ ^ 2)) := by
      nlinarith only [sq_nonneg (C.χ p.2 * (A * z⁻¹ * ‖DH p‖ - 2 * A * z⁻¹ ^ 2 * ‖H p‖)),
        sq_nonneg (C.χ p.2 * A * z⁻¹ * ‖DH p‖)]
    exact (mul_le_mul hweight (hsq.trans hsq') (sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (div_nonneg hz.le hr.le) _)))
      |>.trans_eq (by dsimp [B, r, z]; ring)
  · have hD := h₁.2 hband
    have hD2 := h₂.2 hband
    have hDr : ‖fderiv ℝ (energyRadialCutoff C m s) p‖ = 0 := by
      have h := congrArg norm hD
      rw [norm_zero, norm_iteratedFDeriv_one] at h
      exact h
    have hD2r : ‖fderiv ℝ (fderiv ℝ (energyRadialCutoff C m s)) p‖ = 0 := by
      have h := congrArg norm hD2
      rw [norm_zero, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h
      exact h
    unfold radialCommMajorant
    dsimp only
    rw [hDr, hD2r]
    simp


/-- The common radial weight for the inner transition gradient and mass. -/
@[expose] noncomputable def transitionCommIntegral (C : Collar n) (m : ℕ) (s : ℝ)
    (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) : ℝ≥0∞ :=
  ∫⁻ p in C.midP m s, ENNReal.ofReal (C.χ p.2 ^ 2 *
    (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
    ((closedTransitionBand C m s).indicator (fun w => (C.z m s w.2)⁻¹ ^ 2 * ‖DH w‖ ^ 2) p +
      (C.z m s p.2)⁻¹ ^ 4 * ‖H p‖ ^ 2))

theorem radialComm_integral {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∃ B ≥ 0, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ (H : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ),
        (∫⁻ p in C.Ωs m s, ENNReal.ofReal (C.W₀ m s p * (radialCommMajorant C m s H DH p) ^ 2)) ≤
          ENNReal.ofReal B * transitionCommIntegral C m s H DH := by
  obtain ⟨m₁, B, hB, hrad⟩ := radialComm_pointwise hn K
  obtain ⟨m₂, hΩ⟩ := energy_domain_isOpen (n := n) K
  refine ⟨max m₁ m₂, B, hB, fun m hm s hs C hC H DH => ?_⟩
  let g := fun p : P n => ENNReal.ofReal (C.χ p.2 ^ 2 *
    (C.z m s p.2 / C.r m s p.2) ^ ((n : ℝ) - 1 / 2) *
    ((closedTransitionBand C m s).indicator (fun w => (C.z m s w.2)⁻¹ ^ 2 * ‖DH w‖ ^ 2) p +
      (C.z m s p.2)⁻¹ ^ 4 * ‖H p‖ ^ 2))
  refine (setLIntegral_mono' (hΩ m ((le_max_right _ _).trans hm) s hs C hC).measurableSet
    (hrad m ((le_max_left _ _).trans hm) s hs C hC H DH)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  change (∫⁻ p in C.Ωs m s, (C.midP m s).indicator g p) ≤ ∫⁻ p in C.midP m s, g p
  rw [lintegral_indicator (C.midP_measurableSet m s), Measure.restrict_restrict
    (C.midP_measurableSet m s)]
  exact lintegral_mono_set inter_subset_left

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.radialComm_pointwise
#print axioms LocalCalderon.Thm21.Geom.Trace.radialComm_integral
