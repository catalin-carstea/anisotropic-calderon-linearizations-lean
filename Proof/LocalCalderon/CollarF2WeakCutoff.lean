module
public import Proof.LocalCalderon.CollarF2EnergySupport
public import Proof.LocalCalderon.CollarF2EnergyInput
public import Proof.LocalCalderon.ENodeE1Cut
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.CollarBG
import TauCeti.Analysis.Sobolev.Leibniz
import Mathlib.MeasureTheory.Function.Holder
import Mathlib
import Proof.LocalCalderon.ENodeE1Reg

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TopologicalSpace TauCeti LocalCalderon.Thm21
open scoped Topology ContDiff ENNReal

variable {n : ℕ}
set_option maxSynthPendingDepth 4

/-- The operator sending a kernel value to its first Leibniz correction. -/
@[expose] noncomputable def cutoffJetMap (φ : P n → ℝ) (p : P n) :
    ℂ →L[ℝ] P n →L[ℝ] ℂ :=
  StrongDual.smulRightL ℝ (P n) ℂ (fderiv ℝ φ p)

@[expose] noncomputable def cutoffJetFirst (φ : P n → ℝ) (H : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) (p : P n) : P n →L[ℝ] ℂ :=
  φ p • DH p + cutoffJetMap φ p (H p)

@[expose] noncomputable def cutoffJetSecond (φ : P n → ℝ) (H : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
    (p : P n) : P n →L[ℝ] P n →L[ℝ] ℂ :=
  (φ p • D2H p + (fderiv ℝ φ p).smulRight (DH p)) +
    ((cutoffJetMap φ p).comp (DH p) + (fderiv ℝ (cutoffJetMap φ) p).flip (H p))

private theorem cutoffJetMap_contDiff {φ : P n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (cutoffJetMap φ) :=
  (StrongDual.smulRightL ℝ (P n) ℂ).contDiff.comp (hφ.fderiv_right (m := ∞) (by simp))

/-- The cutoff value and its two product jets satisfy the two weak derivative
identities required by the product energy estimate. -/
theorem weak_cutoff_jets {O : Opens (P n)} {φ : P n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} {D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    (hH : HasWeakFDerivOn volume O H DH) (hDH : HasWeakFDerivOn volume O DH D2H) :
    HasWeakFDerivOn volume O (fun p => φ p • H p) (cutoffJetFirst φ H DH) ∧
      HasWeakFDerivOn volume O (cutoffJetFirst φ H DH) (cutoffJetSecond φ H DH D2H) := by
  exact ⟨hH.contDiff_smul hφ, (hDH.contDiff_smul hφ).add
    (hH.contDiffOn_clm_apply_of_ne_zero (cutoffJetMap_contDiff hφ).contDiffOn (by simp))⟩

private theorem continuous_memLp_top_on_compact {X F : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup F] [SecondCountableTopology F]
    {μ : Measure X} {Q : Set X} (hQ : IsCompact Q) (hQm : MeasurableSet Q)
    {f : X → F} (hf : Continuous f) : MemLp f ∞ (μ.restrict Q) := by
  obtain ⟨M, hM⟩ := hQ.bddAbove_image hf.norm.continuousOn
  exact memLp_top_of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem hQm).mono fun p hp => hM ⟨p, hp, rfl⟩)

private theorem cutoff_coefficient_memLp {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [SecondCountableTopology F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [SecondCountableTopology G] [SecondCountableTopology (F →L[ℝ] G)]
    {Q : Set (P n)} (hQ : IsCompact Q) {B : P n → F →L[ℝ] G} {u : P n → F}
    (hB : Continuous B) (hu : MemLp u 2 (volume.restrict Q)) :
    MemLp (fun p => B p (u p)) 2 (volume.restrict Q) :=
  (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).memLp_of_bilin 2
    (continuous_memLp_top_on_compact hQ hQ.measurableSet hB) hu

/-- The localized weak jets remain square integrable on the compact set used
in the energy estimate. -/
theorem weak_cutoff_memLp {Q : Set (P n)} (hQ : IsCompact Q)
    {φ : P n → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {H : P n → ℂ} {DH : P n → P n →L[ℝ] ℂ} {D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    (hH : MemLp H 2 (volume.restrict Q)) (hDH : MemLp DH 2 (volume.restrict Q))
    (hD2H : MemLp D2H 2 (volume.restrict Q)) :
    MemLp (fun p => φ p • H p) 2 (volume.restrict Q) ∧
      MemLp (cutoffJetFirst φ H DH) 2 (volume.restrict Q) ∧
      MemLp (cutoffJetSecond φ H DH D2H) 2 (volume.restrict Q) := by
  have hφb := continuous_memLp_top_on_compact (μ := volume) hQ hQ.measurableSet hφ.continuous
  have hB := cutoffJetMap_contDiff hφ
  refine ⟨hφb.smul hH, (hφb.smul hDH).add (cutoff_coefficient_memLp hQ hB.continuous hH), ?_⟩
  have hDφ : Continuous (fderiv ℝ φ) := (hφ.fderiv_right (m := ∞) (by simp)).continuous
  have hDmap : Continuous (fderiv ℝ (cutoffJetMap φ)) := (hB.fderiv_right (m := ∞) (by simp)).continuous
  have hsmul : MemLp (fun p => (fderiv ℝ φ p).smulRight (DH p)) 2 (volume.restrict Q) :=
    cutoff_coefficient_memLp hQ ((StrongDual.smulRightL ℝ (P n) (P n →L[ℝ] ℂ)).continuous.comp hDφ) hDH
  have hcomp : MemLp (fun p => (cutoffJetMap φ p).comp (DH p)) 2 (volume.restrict Q) := by
    exact cutoff_coefficient_memLp hQ ((ContinuousLinearMap.compL ℝ (P n) ℂ (P n →L[ℝ] ℂ)).continuous.comp hB.continuous) hDH
  have hflip : MemLp (fun p => (fderiv ℝ (cutoffJetMap φ) p).flip (H p)) 2 (volume.restrict Q) := by
    exact cutoff_coefficient_memLp hQ
      ((ContinuousLinearMap.flipₗᵢ ℝ (P n) ℂ (P n →L[ℝ] ℂ)).continuous.comp hDmap) hH
  exact ((hφb.smul hD2H).add hsmul).add (hcomp.add hflip)


/-- TraceHyp supplies the weak localization and compact square integrability
premises of the conditional product energy estimate, for the exact cutoff.
The cutoff value equals the center multiplier on the inner annulus. -/
theorem energy_cutoff_traceHyp {n : ℕ} (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ (σ CF CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
        (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
        (J a : E n → ℂ),
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        ∃ φ : P n → ℝ, ContDiff ℝ ∞ φ ∧
          (∀ p ∈ C.Ωs m s, φ =ᶠ[𝓝 p] energyMultiplier C m s) ∧
          (∀ p ∈ E12.e12Bd C m s, φ p • H p = (C.χ p.2 : ℂ) * H p) ∧
          ∃ (Q : Set (P n)) (O : Opens (P n)), IsCompact Q ∧
            Q ⊆ {p | p.2 ∈ interior C.Y ∧ C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2)} ∧
            Q ⊆ O ∧ C.Ωs m s ⊆ O ∧
            (∀ p ∈ C.Ωs m s, p ∉ Q → φ p • H p = 0) ∧
            MemLp (fun p => φ p • H p) 2 (volume.restrict Q) ∧
            MemLp (cutoffJetFirst φ H DH) 2 (volume.restrict Q) ∧
            MemLp (cutoffJetSecond φ H DH D2H) 2 (volume.restrict Q) ∧
            (∀ K ⊆ (O : Set (P n)), IsCompact K →
              MemLp (fun p => φ p • H p) 2 (volume.restrict K) ∧
              MemLp (cutoffJetFirst φ H DH) 2 (volume.restrict K) ∧
              MemLp (cutoffJetSecond φ H DH D2H) 2 (volume.restrict K)) ∧
            HasWeakFDerivOn volume O (fun p => φ p • H p) (cutoffJetFirst φ H DH) ∧
            HasWeakFDerivOn volume O (cutoffJetFirst φ H DH) (cutoffJetSecond φ H DH D2H) := by
  obtain ⟨m₁, hext⟩ := energy_multiplier_extend (n := n) K
  obtain ⟨m₂, hdom⟩ := cutoff_domains (n := n) K
  refine ⟨max m₁ m₂, fun m hm s hs C hC σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a hT => ?_⟩
  obtain ⟨O, hTO, hloc, hwH, hwDH⟩ := hT.1
  obtain ⟨Q, φ, hQc, hQT, hQd, hφ, -, -, hφ0, hφeq⟩ :=
    hext m ((le_max_left _ _).trans hm) s hs C hC O O.isOpen hTO
  have hd := hdom m ((le_max_right _ _).trans hm) s hs C hC
  have hQO := hQT.trans hTO
  obtain ⟨hH, hDH, hD2H⟩ := hloc Q hQO hQc
  obtain ⟨hV, hDV, hD2V⟩ := weak_cutoff_memLp hQc hφ hH hDH hD2H
  obtain ⟨hwV, hwDV⟩ := weak_cutoff_jets hφ hwH hwDH
  refine ⟨φ, hφ, hφeq, ?_, Q, O, hQc, hQd, hQO, hd.2.1.trans hTO,
    fun p hp hpQ => by rw [hφ0 p hp hpQ, zero_smul], hV, hDV, hD2V, ?_, hwV, hwDV⟩
  · intro p hp
    have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 p.2) _
    obtain ⟨hpΩ, hpz⟩ := hd.2.2 p hp
    have hratio : C.d p.1 p.2 / C.z m s p.2 ≤ 1 := (div_le_iff₀ hz).2 (by simpa using hpz)
    rw [(hφeq p hpΩ).eq_of_nhds, energyMultiplier, energyRadialCutoff, energyCutoff_one hratio, mul_one]
    exact Complex.real_smul
  · intro K hKO hK
    obtain ⟨hH, hDH, hD2H⟩ := hloc K hKO hK
    exact weak_cutoff_memLp hK hφ hH hDH hD2H

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.weak_cutoff_jets
#print axioms LocalCalderon.Thm21.Geom.Trace.weak_cutoff_memLp
#print axioms LocalCalderon.Thm21.Geom.Trace.energy_cutoff_traceHyp
