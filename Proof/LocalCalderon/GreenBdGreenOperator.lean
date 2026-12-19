module

public import Proof.LocalCalderon.GreenB0Bound
import Proof.LocalCalderon.GreenB0
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set MeasureTheory TopologicalSpace Filter
open LocalCalderon.Thm21.GK0
open scoped ENNReal

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {G : P n → ℂ}

/-- Integrability of the rows applied to a fixed compactly supported datum. -/
theorem green_row_integrable_ae (hG : GreenKernel L U G) {A : Set (E n)}
    (hA : IsCompact A) (hAU : A ⊆ U) {f : E n → ℂ} (hf : AdmD A f) :
    ∀ᵐ x ∂volume.restrict (U : Set (E n)),
      Integrable (fun y => G (x, y) * f y) (volume.restrict U) := by
  apply ae_restrict_open_of_compact U.isOpen
  intro K hKU hK
  obtain ⟨C, hC⟩ := hG.bounded (A ∪ K) (union_subset hAU hKU) (hA.union hK)
  exact ae_restrict_of_ae_restrict_of_subset subset_union_right
    (hC f hf.1 (fun y hy => hf.2 y (fun hyA => hy (Or.inl hyA)))).1

/-- The integral operator of any Green kernel is a local solution operator. -/
theorem green_solOp (hG : GreenKernel L U G) {A : Set (E n)} (hA : IsCompact A)
    (hAU : A ⊆ U) : SolOp L U A (kernelOp U G) := by
  have hb : ∀ K ⊆ (U : Set (E n)), IsCompact K → ∃ C : ℝ, ∀ f, AdmD A f →
      eLpNorm (kernelOp U G f) 2 (volume.restrict K) ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
    intro K hKU hK
    obtain ⟨C, hC⟩ := hG.bounded (A ∪ K) (union_subset hAU hKU) (hA.union hK)
    refine ⟨C, fun f hf => ?_⟩
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono subset_union_right le_rfl)).trans
      (hC f hf.1 (fun y hy => hf.2 y (fun hyA => hy (Or.inl hyA)))).2
  refine ⟨?_, ?_, hb, ?_⟩
  · intro f₁ f₂ hf₁ hf₂ c
    filter_upwards [green_row_integrable_ae hG hA hAU hf₁,
      green_row_integrable_ae hG hA hAU hf₂] with x h₁ h₂
    have he : (fun y => G (x, y) * (f₁ + c • f₂) y) =
        fun y => G (x, y) * f₁ y + c * (G (x, y) * f₂ y) := by
      funext y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change (∫ y in U, G (x, y) * (f₁ + c • f₂) y) =
      (∫ y in U, G (x, y) * f₁ y) + c * (∫ y in U, G (x, y) * f₂ y)
    rw [he, integral_add h₁ (h₂.const_mul c), integral_const_mul]
  · intro f₁ f₂ _ _ he
    exact Eventually.of_forall fun x => integral_congr_ae
      ((ae_restrict_of_ae he).mono fun y hy => congrArg (G (x, y) * ·) hy)
  · intro f hf
    refine ⟨?_, ?_⟩
    · intro K hKU hK
      obtain ⟨C, hC⟩ := hb K hKU hK
      rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
      exact (hC f hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top)
    · obtain ⟨hfc, hfs⟩ := hasCompactSupport_of_admD hA hf.2
      exact hG.right_inv f hf.1 hfc (hfs.trans hAU)

/-- On a rectangle the block integral against any almost-everywhere equal kernel
agrees with the original operator on data supported in the second factor. -/
theorem kernelOp_ae_eq_block {G' : P n → ℂ} {A B : Set (E n)} (hAU : A ⊆ U)
    (hBU : B ⊆ U)
    (he : G' =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G)
    {f : E n → ℂ} (hf : ∀ y, y ∉ B → f y = 0) :
    (fun x => ∫ y in B, G' (x, y) * f y) =ᵐ[volume.restrict A] kernelOp U G f := by
  have hab := ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hAU hBU) he
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hab
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hab] with x hx
  calc
    (∫ y in B, G' (x, y) * f y) = ∫ y in B, G (x, y) * f y :=
      integral_congr_ae (hx.mono fun y hy => congrArg (· * f y) hy)
    _ = kernelOp U G f x := (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero U.isOpen.measurableSet
      hBU (fun y hy => by rw [hf y hy.2, mul_zero])).symm

end LocalCalderon.Thm21.GB
