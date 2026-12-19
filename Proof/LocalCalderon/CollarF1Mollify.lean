module

public import Proof.LocalCalderon.CollarF2EnergyInput
import TauCeti.Analysis.Sobolev.Mollification.TestField
import Proof.LocalCalderon.ENodeE1Reg
import TauCeti.Analysis.Sobolev.Mollification.GraphNorm
import Mathlib

/-! Ambient H² approximation with a common compact support in the open
region on which the collar energy is tested. -/

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 MeasureTheory Set Filter TauCeti TopologicalSpace
open scoped Topology ENNReal ContDiff Convolution
variable {n : ℕ}
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 250000

theorem mollify_compact_H2 {O : Opens (P n)} {u : P n → ℂ}
    {Du : P n → P n →L[ℝ] ℂ} {D2u : P n → P n →L[ℝ] P n →L[ℝ] ℂ}
    (huc : HasCompactSupport u) (huO : tsupport u ⊆ O)
    (hu : MemLp u 2 volume) (hDu : MemLp Du 2 volume) (hD2u : MemLp D2u 2 volume)
    (hwu : HasWeakFDerivOn volume ⊤ u Du) (hwDu : HasWeakFDerivOn volume ⊤ Du D2u) :
    ∃ K : Set (P n), IsCompact K ∧ K ⊆ O ∧
      ∃ v : ℕ → P n → ℂ,
        (∀ j, ContDiff ℝ ∞ (v j) ∧ tsupport (v j) ⊆ K) ∧
        Tendsto (fun j => eLpNorm (v j - u) 2 volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fderiv ℝ (v j) - Du) 2 volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fderiv ℝ (fderiv ℝ (v j)) - D2u) 2 volume) atTop (𝓝 0) := by
  let hNeg : (volume : Measure (P n)).IsNegInvariant := by
    constructor
    change Measure.map (Prod.map Neg.neg Neg.neg)
      ((volume : Measure (E n)).prod volume) = (volume : Measure (E n)).prod volume
    rw [← Measure.map_prod_map volume volume measurable_neg measurable_neg, Measure.map_neg_eq_self]
  have h2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  let hFact : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨h2⟩
  obtain ⟨K, hK, -, hKO, -, ρ, φ, hρ, hv, hvS, -⟩ :=
    (hwu.mono (show O ≤ ⊤ from le_top)).exists_seq_testFunction_convolution_normed
      huc huO hu h2 (hDu.mono_measure Measure.restrict_le_self) h2
  let v : ℕ → P n → ℂ := fun j => φ j
  have hd₁ (j : ℕ) :
      fderiv ℝ (v j) = (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Du := by
    funext x
    change fderiv ℝ (φ j : P n → ℂ) x = _
    rw [hv j]
    exact hwu.fderiv_convolution_left (hu.locallyIntegrable h2) (hDu.locallyIntegrable h2)
      _ (ρ j).contDiff_normed (ρ j).hasCompactSupport_normed x
      (fun y _ => Opens.mem_top _)
  have hd₂ (j : ℕ) :
      fderiv ℝ (fderiv ℝ (v j)) = (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D2u := by
    funext x
    rw [hd₁ j]
    exact hwDu.fderiv_convolution_left (hDu.locallyIntegrable h2) (hD2u.locallyIntegrable h2)
      _ (ρ j).contDiff_normed (ρ j).hasCompactSupport_normed x
      (fun y _ => Opens.mem_top _)
  refine ⟨K, hK, hKO, v, fun j => ⟨(φ j).contDiff, hvS j⟩, ?_, ?_, ?_⟩
  · have hEq (j : ℕ) : v j = (ρ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u := hv j
    simp only [hEq]
    exact tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hρ hu
  · simp only [hd₁]
    exact tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hρ hDu
  · simp only [hd₂]
    exact tendsto_eLpNorm_normed_convolution_sub ENNReal.ofNat_ne_top hρ hD2u

end LocalCalderon.Thm21.Geom.Energy
