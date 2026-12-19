module
public import Proof.LocalCalderon.CollarF2WeakCutoff
import Proof.LocalCalderon.CollarF2TraceTransfer
import Proof.LocalCalderon.CollarD4Comp
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
open scoped Topology ContDiff

/-- Applying the conditional weak product estimate to the actual localized
kernel bounds the inner trace by the two cutoff operator jets. -/
theorem trace_le_cutoff_operator_energy {n : ℕ} (hEnergy : WeakProductEnergy n)
    (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc Cmb : ℝ) :
    ∃ m₀ : ℕ, ∃ B ≥ 0, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → C.MetricBound Cmb m s →
      ∀ (L₁ L₂ : Op n), C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (σ CF CH Cprep : ℝ) (H F₀ : P n → ℂ)
        (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
        (J a : E n → ℂ), C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        ∃ φ : P n → ℝ, ContDiff ℝ ∞ φ ∧
          (∀ p ∈ C.Ωs m s, φ =ᶠ[𝓝 p] energyMultiplier C m s) ∧
          let V := fun p => φ p • H p
          let DV := cutoffJetFirst φ H DH
          let D2V := cutoffJetSecond φ H DH D2H
          (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
            ENNReal.ofReal B * ∫⁻ p in C.Ωs m s, ENNReal.ofReal (C.W₀ m s p *
              (‖factorJet L₁ Prod.fst axisLeft V DV D2V p‖ ^ 2 +
                ‖factorJet L₂ Prod.snd axisRight V DV D2V p‖ ^ 2)) := by
  obtain ⟨B, m₁, hE⟩ := hEnergy hn K Kc Cmb
  obtain ⟨m₂, hloc⟩ := energy_cutoff_traceHyp (n := n) K
  obtain ⟨m₃, htransfer⟩ := trace_mass_le_productEnergy K hn
  let C₁ := 9 / D4Local.cβ
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; exact div_nonneg (by norm_num) D4Local.cβ_pos.le
  refine ⟨max (max m₁ m₂) m₃, C₁ * max 0 B, mul_nonneg hC₁ (le_max_left _ _),
    fun m hm s hs C hC hmb L₁ L₂ hL₁ hL₂ σ CF CH Cprep H F₀ DH D2H J a hT => ?_⟩
  have hm' := (le_max_left (max m₁ m₂) m₃).trans hm
  obtain ⟨φ, hφ, hφeq, hφinner, hcutoff⟩ :=
    hloc m ((le_max_right _ _).trans hm') s hs C hC σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a hT
  let V := fun p => φ p • H p
  let DV := cutoffJetFirst φ H DH
  let D2V := cutoffJetSecond φ H DH D2H
  have hH : ∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp H 2 (volume.restrict Q) := by
    obtain ⟨O, hTO, hlp, -, -⟩ := hT.1
    exact fun Q hQT hQ => (hlp Q (hQT.trans hTO) hQ).1
  have hMass := htransfer m ((le_max_right _ _).trans hm) s hs C hC V H DV hH hφinner
  have hEst := hE m ((le_max_left _ _).trans hm') s hs C hC hmb L₁ L₂ hL₁ hL₂ V DV D2V hcutoff
  refine ⟨φ, hφ, hφeq, hMass.trans ?_⟩
  rw [ENNReal.ofReal_mul hC₁, mul_assoc]
  exact mul_le_mul_right (hEst.trans (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)) _

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.trace_le_cutoff_operator_energy
