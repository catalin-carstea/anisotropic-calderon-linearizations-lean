module
public import Proof.LocalCalderon.CollarF2WeakEnergyCaller
public import Proof.LocalCalderon.CollarF2RadialComm
import Proof.LocalCalderon.CollarF2Omega
import Proof.LocalCalderon.CollarF2CenterComm
import Proof.LocalCalderon.CollarF2CommMeas
import Proof.LocalCalderon.CollarF2SourceProduct
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CutRegRadius
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped Topology ContDiff
variable {n : ℕ}

/-- The product energy estimate and true weak factor equations leave only
the transition Caccioppoli estimate. All transition constants are uniform in
m, while the center preparation constant is allowed to depend on m. -/
theorem outer_energy_before_caccioppoli_ordered (hE : WeakProductEnergy n)
    (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc Cmb σ θ : ℝ) (hreg : Regime n σ θ) :
    ∃ m₀ : ℕ, ∃ D ≥ 0, ∀ m ≥ m₀, ∀ CF Cprep : ℝ, ∃ B ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → C.MetricBound Cmb m s →
      ∀ (L₁ L₂ : Op n), C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (CH : ℝ) (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (Adom : Set (E n)) (J a : E n → ℂ),
        MeasurableSet Adom → tsupport C.χ ⊆ Adom →
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        (∀ᵐ p ∂(volume.restrict (C.Ωs m s)),
          factorJet L₁ Prod.fst axisLeft H DH D2H p = 0 ∧
          factorJet L₂ Prod.snd axisRight H DH D2H p = F₀ p) →
        (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
          ENNReal.ofReal B * C.As2 m s θ Adom J a +
            ENNReal.ofReal D * transitionCommIntegral C m s H DH := by
  obtain ⟨m₁, B₁, hB₁, hcut⟩ := trace_le_cutoff_operator_energy hE hn K Kc Cmb
  obtain ⟨m₂, Bs, hBs, hsrc⟩ := weighted_cutoff_source_ordered hn K σ θ hreg
  obtain ⟨m₃, B₃, hB₃, hrad⟩ := radialComm_integral hn K
  obtain ⟨m₄, hcent⟩ := centerComm_preparation hn K
  obtain ⟨m₅, hmeas⟩ := energy_comm_aemeasurable (n := n) K
  obtain ⟨m₆, _, _, hζ⟩ := energyRadialCutoff_jets (n := n) K
  obtain ⟨m₇, hopen⟩ := energy_domain_isOpen (n := n) K
  let Bc := 6 * (2 * ((n : ℝ) ^ 2 * K 0) + (n : ℝ) * max 0 Kc) ^ 2
  let D := B₁ * Bc * B₃
  have hBc : 0 ≤ Bc := by dsimp [Bc]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max m₁ (max m₂ (max m₃ (max m₄ (max m₅ (max m₆ m₇))))), D, hD, fun m hm CF Cprep => ?_⟩
  have hm₂ := (le_max_right m₁ _).trans hm
  have hm₃ := (le_max_right m₂ _).trans hm₂
  have hm₄ := (le_max_right m₃ _).trans hm₃
  have hm₅ := (le_max_right m₄ _).trans hm₄
  have hm₆ := (le_max_right m₅ _).trans hm₅
  obtain ⟨B₄, hB₄, hprep⟩ := hcent m ((le_max_left _ _).trans hm₄)
  let B₂ := CF ^ 2 * Bs
  have hB₂ : 0 ≤ B₂ := by dsimp [B₂]; positivity
  let B := B₁ * (2 * B₂ + Bc * B₄ * max 0 Cprep)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, fun s hs C hC hmb L₁ L₂ hL₁ hL₂ CH H F₀ DH D2H Adom J a hAd hAdχ hT hPDE => ?_⟩
  obtain ⟨φ, hφ, hφeq, hTrace⟩ := hcut m ((le_max_left _ _).trans hm) s hs C hC hmb
    L₁ L₂ hL₁ hL₂ σ CF CH Cprep H F₀ DH D2H J a hT
  let U := C.Ωs m s
  let μ := volume.restrict U
  let S := C.As2 m s θ Adom J a
  let I := transitionCommIntegral C m s H DH
  let ζ := energyRadialCutoff C m s
  let fs := fun p : P n => ENNReal.ofReal (C.W₀ m s p *
    ‖(C.χ p.2 : ℂ) * (ζ p : ℂ) * F₀ p‖ ^ 2)
  let fr := fun p : P n => ENNReal.ofReal (C.W₀ m s p * (radialCommMajorant C m s H DH p) ^ 2)
  let fp := fun p : P n => ENNReal.ofReal (C.W₀ m s p * (centerCommMajorant C m s H DH p) ^ 2)
  have hfs : (∫⁻ p, fs p ∂μ) ≤ ENNReal.ofReal B₂ * S :=
    hsrc m ((le_max_left _ _).trans hm₂) CF s hs C hC CH Cprep L₁ L₂ H F₀ DH D2H Adom J a
      (fun p => (ζ p : ℂ)) hAd hAdχ
      (fun p => by
        have hz : ζ p ∈ Icc (0 : ℝ) 1 := energyCutoff_range (C.d p.1 p.2 / C.z m s p.2)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz.1]
        exact hz.2) hT
  have hfr : (∫⁻ p, fr p ∂μ) ≤ ENNReal.ofReal B₃ * I :=
    hrad m ((le_max_left _ _).trans hm₃) s hs C hC H DH
  have hfp : (∫⁻ p, fp p ∂μ) ≤ ENNReal.ofReal B₄ * ENNReal.ofReal Cprep :=
    hprep s hs C hC σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a hT
  obtain ⟨hfrm, hfpm⟩ := hmeas m ((le_max_left _ _).trans hm₅) s hs C hC σ CF CH Cprep
    L₁ L₂ H F₀ DH D2H J a hT
  have hUm := (hopen m ((le_max_right _ _).trans hm₆) s hs C hC).measurableSet
  let V := fun p => φ p • H p
  let DV := cutoffJetFirst φ H DH
  let D2V := cutoffJetSecond φ H DH D2H
  have hpoint : ∀ᵐ p ∂μ, ENNReal.ofReal (C.W₀ m s p *
      (‖factorJet L₁ Prod.fst axisLeft V DV D2V p‖ ^ 2 +
        ‖factorJet L₂ Prod.snd axisRight V DV D2V p‖ ^ 2)) ≤
      ENNReal.ofReal 2 * fs p + ENNReal.ofReal Bc * fr p + ENNReal.ofReal Bc * fp p := by
    filter_upwards [hPDE, ae_restrict_mem hUm] with p hpd hp
    have hy := interior_subset hp.1
    have hne : p.1 ≠ p.2 := by
      intro he
      have hzero : C.ell m s p = 0 := by
        rw [Collar.ell, cdist, he, BG.cedist_self _ (CutReg.Y_sub_Ωc C hy)]
        simp
      linarith [hp.2.2.1]
    have hζp := (hζ m ((le_max_left _ _).trans hm₆) s hs C hC p hp.1 hne hp.2.2.2).1
    have hsq := normalized_cutoff_factor_jets C m s hC Kc L₁ L₂ hL₁ hL₂ hφ H F₀ DH D2H p
      hp.2.1 (C.Y_sub_Ω hy) (hφeq p hp) hζp hpd.1 hpd.2
    have hw : 0 ≤ C.W₀ m s p := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have ht : 0 ≤ 2 * (C.W₀ m s p * ‖(C.χ p.2 : ℂ) * (ζ p : ℂ) * F₀ p‖ ^ 2) := by positivity
    have hr : 0 ≤ Bc * (C.W₀ m s p * (radialCommMajorant C m s H DH p) ^ 2) := by positivity
    have hx : 0 ≤ Bc * (C.W₀ m s p * (centerCommMajorant C m s H DH p) ^ 2) := by positivity
    dsimp only [fs, fr, fp]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_mul hBc,
      ← ENNReal.ofReal_mul hBc, ← ENNReal.ofReal_add ht hr,
      ← ENNReal.ofReal_add (add_nonneg ht hr) hx]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hsq hw).trans_eq
      (by dsimp [Bc, ζ]; ring))
  have hmass := (lintegral_mono_ae hpoint).trans_eq (show
      (∫⁻ p, (ENNReal.ofReal 2 * fs p + ENNReal.ofReal Bc * fr p + ENNReal.ofReal Bc * fp p) ∂μ) =
        ENNReal.ofReal 2 * (∫⁻ p, fs p ∂μ) + ENNReal.ofReal Bc * (∫⁻ p, fr p ∂μ) +
          ENNReal.ofReal Bc * (∫⁻ p, fp p ∂μ) from by
    have hmP : AEMeasurable (fun p => ENNReal.ofReal Bc * fp p) μ := aemeasurable_const.mul hfpm
    have hmR : AEMeasurable (fun p => ENNReal.ofReal Bc * fr p) μ := aemeasurable_const.mul hfrm
    rw [lintegral_add_right' _ hmP, lintegral_add_right' _ hmR,
      lintegral_const_mul' _ fs ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ fr ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ fp ENNReal.ofReal_ne_top])
  have constS : (1 : ℝ≥0∞) ≤ S := le_self_add
  have hcap : ENNReal.ofReal Cprep ≤ ENNReal.ofReal (max 0 Cprep) * S :=
    (ENNReal.ofReal_le_ofReal (le_max_right _ _)).trans
      (by simpa only [mul_one] using mul_le_mul_right constS (ENNReal.ofReal (max 0 Cprep)))
  refine hTrace.trans ((mul_le_mul_right (hmass.trans (add_le_add (add_le_add
    (mul_le_mul_right hfs _) (mul_le_mul_right hfr _))
      (mul_le_mul_right (hfp.trans (mul_le_mul_right hcap _)) _))) _).trans_eq ?_)
  dsimp [B, D]
  rw [ENNReal.ofReal_mul hB₁, ENNReal.ofReal_mul (mul_nonneg hB₁ hBc),
    ENNReal.ofReal_mul hB₁, ENNReal.ofReal_add (by positivity : 0 ≤ 2 * B₂)
      (by positivity : 0 ≤ Bc * B₄ * max 0 Cprep),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul (mul_nonneg hBc hB₄),
    ENNReal.ofReal_mul hBc]
  simp only [mul_add, add_mul]
  dsimp only [S, I]
  ac_rfl

theorem outer_energy_before_caccioppoli (hE : WeakProductEnergy n)
    (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc Cmb σ θ CF Cprep : ℝ) (hreg : Regime n σ θ) :
    ∃ m₀ : ℕ, ∃ D ≥ 0, ∀ m ≥ m₀, ∃ B ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → C.MetricBound Cmb m s →
      ∀ (L₁ L₂ : Op n), C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (CH : ℝ) (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (Adom : Set (E n)) (J a : E n → ℂ),
        MeasurableSet Adom → tsupport C.χ ⊆ Adom →
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        (∀ᵐ p ∂(volume.restrict (C.Ωs m s)),
          factorJet L₁ Prod.fst axisLeft H DH D2H p = 0 ∧
          factorJet L₂ Prod.snd axisRight H DH D2H p = F₀ p) →
        (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
          ENNReal.ofReal B * C.As2 m s θ Adom J a +
            ENNReal.ofReal D * transitionCommIntegral C m s H DH := by
  obtain ⟨m₀, D, hD, h⟩ := outer_energy_before_caccioppoli_ordered hE hn K Kc Cmb σ θ hreg
  exact ⟨m₀, D, hD, fun m hm => h m hm CF Cprep⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.outer_energy_before_caccioppoli
#print axioms LocalCalderon.Thm21.Geom.Trace.outer_energy_before_caccioppoli_ordered
