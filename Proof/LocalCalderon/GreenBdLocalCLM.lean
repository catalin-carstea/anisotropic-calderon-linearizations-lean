module

public import Proof.LocalCalderon.GreenBdGreenOperator
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set MeasureTheory TopologicalSpace Filter
open LocalCalderon.Thm21.GK0
open scoped ENNReal

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {G : P n → ℂ}

/-- Restrict the Green operator to a compact set and extend its input by zero.
The pointwise zero extension is used so the support condition of GreenKernel
is available even for arbitrary representatives of the Lp class. -/
theorem green_compact_clm (hG : GreenKernel L U G) {A : Set (E n)} (hA : IsCompact A)
    (hAU : A ⊆ U) :
    ∃ T : Lp ℂ 2 (volume.restrict A) →L[ℂ] Lp ℂ 2 (volume.restrict A),
      ∀ f, (T f : E n → ℂ) =ᵐ[volume.restrict A] kernelOp U G (A.indicator (f : E n → ℂ)) := by
  have hOp := green_solOp hG hA hAU
  obtain ⟨C, hC⟩ := hOp.bd A hAU hA
  let μ := (volume : Measure (E n)).restrict A
  let fext : Lp ℂ 2 μ → E n → ℂ := fun f => A.indicator (f : E n → ℂ)
  have hf f : AdmD A (fext f) := admD_indicator hA le_rfl (Lp.memLp f)
  have hm f : MemLp (kernelOp U G (fext f)) 2 μ := (hOp.sol _ (hf f)).1 A hAU hA
  let T₀ : Lp ℂ 2 μ → Lp ℂ 2 μ := fun f => (hm f).toLp _
  have hT f : (T₀ f : E n → ℂ) =ᵐ[μ] kernelOp U G (fext f) := (hm f).coeFn_toLp
  have hadd (f g : Lp ℂ 2 μ) (c : ℂ) : T₀ (f + c • g) = T₀ f + c • T₀ g := by
    have hinput : fext (f + c • g) =ᵐ[volume] fext f + c • fext g := by
      rw [← indicator_add_smul]
      apply indicator_ae_congr hA.isClosed.measurableSet
      filter_upwards [Lp.coeFn_add f (c • g), Lp.coeFn_smul c g] with y hy hy'
      simpa only [Pi.add_apply, Pi.smul_apply, hy'] using hy
    have hAdm : AdmD A (fext f + c • fext g) :=
      ⟨(hf f).1.add ((hf g).1.const_smul c), fun y hy => by
        simp only [Pi.add_apply, Pi.smul_apply, (hf f).2 y hy, (hf g).2 y hy, smul_zero, add_zero]⟩
    have hae := (hOp.congr _ _ (hf _) hAdm hinput).trans (hOp.lin _ _ (hf f) (hf g) c)
    apply Lp.ext
    filter_upwards [hT (f + c • g), ae_restrict_of_ae_restrict_of_subset hAU hae, hT f, hT g,
      Lp.coeFn_add (T₀ f) (c • T₀ g), Lp.coeFn_smul c (T₀ g)] with y h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, h₂, h₅, Pi.add_apply, Pi.add_apply, h₆, Pi.smul_apply, Pi.smul_apply, h₃, h₄]
  have hzero : T₀ 0 = 0 := by
    have h := hadd 0 0 1
    simpa only [one_smul, add_zero, zero_add, left_eq_add] using h
  let T₁ : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := T₀
      map_add' := fun f g => by simpa only [one_smul] using hadd f g 1
      map_smul' := fun c f => by simpa [hzero] using hadd 0 f c }
  have hb (f : Lp ℂ 2 μ) : ‖T₁ f‖ ≤ max C 0 * ‖f‖ := by
    have h := hC _ (hf f)
    have he : eLpNorm (fext f) 2 volume = eLpNorm f 2 μ :=
      eLpNorm_indicator_eq_eLpNorm_restrict hA.isClosed.measurableSet.nullMeasurableSet
    rw [he] at h
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top) h
    change ‖(hm f).toLp _‖ ≤ _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ← Lp.norm_def f] at hh
    simpa only [Lp.norm_toLp] using hh
  exact ⟨T₁.mkContinuous (max C 0) hb, hT⟩

end LocalCalderon.Thm21.GB
