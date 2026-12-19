module
public import Proof.LocalCalderon.CollarF2NormComm
import Proof.LocalCalderon.CollarF2Omega
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.CollarD4Short
import Proof.LocalCalderon.CollarD4Scale
import Proof.LocalCalderon.CollarBridge2
import Proof.LocalCalderon.CutRegRadius
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped ContDiff Topology
variable {n : ℕ}

/-- The two exact commutator majorants are measurable for the restricted
energy measure, so they can be integrated separately from the source. -/
theorem energy_comm_aemeasurable (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      ∀ (σ CF CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
        (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J a : E n → ℂ),
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        AEMeasurable (fun p => ENNReal.ofReal (C.W₀ m s p *
          (radialCommMajorant C m s H DH p) ^ 2)) (volume.restrict (C.Ωs m s)) ∧
        AEMeasurable (fun p => ENNReal.ofReal (C.W₀ m s p *
          (centerCommMajorant C m s H DH p) ^ 2)) (volume.restrict (C.Ωs m s)) := by
  obtain ⟨ε, hε, _, hell⟩ := D4Local.ell_jets_local (n := n) K
  obtain ⟨m₁, hnear⟩ := D4Local.near_scaled_small (n := n) K ε hε
  obtain ⟨m₂, hΩ⟩ := energy_domain_isOpen (n := n) K
  obtain ⟨m₃, _, _, hrad⟩ := energyRadialCutoff_jets (n := n) K
  obtain ⟨m₄, hdom⟩ := cutoff_domains (n := n) K
  refine ⟨max (D4Local.m1 K) (max m₁ (max m₂ (max m₃ m₄))),
    fun m hm s hs C hC σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a hT => ?_⟩
  have hm' := (le_max_right (D4Local.m1 K) _).trans hm
  have hm'' := (le_max_right m₁ _).trans hm'
  have hm''' := (le_max_right m₂ _).trans hm''
  let U := C.Ωs m s
  let ζ := energyRadialCutoff C m s
  let μ := volume.restrict U
  have hU : IsOpen U := hΩ m ((le_max_left _ _).trans hm'') s hs C hC
  have hUT : U ⊆ C.Tube m s := (hdom m ((le_max_right _ _).trans hm''') s hs C hC).2.1
  have hne (p : P n) (hp : p ∈ U) : p.1 ≠ p.2 := by
    intro he
    have hzero : C.ell m s p = 0 := by
      rw [Collar.ell, cdist, he, BG.cedist_self _ (CutReg.Y_sub_Ωc C (interior_subset hp.1))]
      simp
    linarith [hp.2.2.1]
  have hℓ : ContDiffOn ℝ ∞ (C.ell m s) U := by
    intro p hp
    have hy := interior_subset hp.1
    have hz : 0 < C.z m s p.2 := Real.rpow_pos_of_pos (BG.Collar_r_pos C hs.1 p.2) _
    have hpN : p ∈ C.Near m s := ⟨hy, hne p hp, hp.2.2.2.le.trans
      (ENNReal.ofReal_le_ofReal (by linarith))⟩
    exact (hell C hC m ((le_max_left _ _).trans hm) s hs p.1 p.2 hy (hne p hp)
      (hnear m ((le_max_left _ _).trans hm') s hs C hC p hpN)).2.1.contDiffWithinAt
  have hζ : ContDiffOn ℝ ∞ ζ U := fun p hp =>
    (hrad m ((le_max_left _ _).trans hm''') s hs C hC p hp.1 (hne p hp) hp.2.2.2).1.contDiffWithinAt
  have hwc : ContinuousOn (C.W₀ m s) U :=
    hℓ.continuousOn.rpow_const (fun _ hp => Or.inl (ne_of_gt (zero_lt_one.trans hp.2.2.1)))
  have hW : AEMeasurable (C.W₀ m s) μ := hwc.aemeasurable hU.measurableSet
  have hc := (C.χ_smooth.continuous.comp continuous_snd).measurable.aemeasurable (μ := μ)
  have hc₁ := ((C.χ_smooth.continuous_iteratedFDeriv (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).norm.comp
    continuous_snd).measurable.aemeasurable (μ := μ)
  have hc₂ := ((C.χ_smooth.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).norm.comp
    continuous_snd).measurable.aemeasurable (μ := μ)
  have hζ₁ := hζ.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) hU (by simp)
  have hd := hζ₁.continuousOn.norm.aemeasurable (μ := volume) hU.measurableSet
  have he := (hζ₁.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) hU (by simp)).continuousOn.norm.aemeasurable
    (μ := volume) hU.measurableSet
  obtain ⟨O, hTO, -, hJ, hDJ⟩ := hT.1
  have hμ : μ ≤ volume.restrict O := Measure.restrict_mono (hUT.trans hTO) le_rfl
  have hH := (hJ.locallyIntegrableOn.aestronglyMeasurable.mono_ac hμ.absolutelyContinuous).norm.aemeasurable
  have hDH := (hDJ.locallyIntegrableOn.aestronglyMeasurable.mono_ac hμ.absolutelyContinuous).norm.aemeasurable
  exact ⟨(hW.mul ((hc.mul ((hd.mul hDH).add ((he.add hd).mul hH))).pow_const 2)).ennreal_ofReal,
    (hW.mul (((hc₁.mul hDH).add ((hc₂.add (hc₁.mul
      (aemeasurable_const.add (aemeasurable_const.mul hd)))).mul hH)).pow_const 2)).ennreal_ofReal⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.energy_comm_aemeasurable
