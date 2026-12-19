module

public import Proof.LocalCalderon.GreenBdCutoff
public import Proof.LocalCalderon.GreenBdShell
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set
open LocalCalderon.Thm21.GK0
open scoped ENNReal

variable {n : ℕ}

/-- A fixed-ball localization of the inhomogeneous solution gives the sharp
block bound for the supplied kernel, including the homogeneous shell term. -/
theorem green_block_of_localized_solution (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G : P n → ℂ} (hG : GreenKernel L U G)
    {A K : Set (E n)} (hA : IsCompact A) (hAU : A ⊆ U)
    {V : Opens (E n)} (hV : V ≤ U) (hK : IsCompact K) (hKV : K ⊆ V)
    {D : ℝ} (hD : 0 ≤ D)
    (hloc : ∀ (x : E n), ∀ y ∈ K, ∀ r ∈ Ioc (0 : ℝ) 1, Metric.ball x r ⊆ K → Metric.ball y r ⊆ K →
      ∀ f : E n → ℂ, AdmD A f → (∀ z, z ∉ Metric.ball y r → f z = 0) →
      ∃ v e : E n → ℂ, ∃ dv : E n → E n →L[ℝ] ℂ, ∃ ddv : E n → E n →L[ℝ] E n →L[ℝ] ℂ,
        H2Loc U v dv ddv ∧ HasCompactSupport v ∧ tsupport v ⊆ U ∧
        AdmD A e ∧ (∀ z ∈ V, e z = 0) ∧ L.jet v dv ddv =ᵐ[volume.restrict (U : Set (E n))] f + e ∧
        lpNorm v 2 (volume.restrict (Metric.ball x r)) ≤ D * r ^ (2 * alpha n) * lpNorm f 2 volume ∧
        lpNorm e 2 volume ≤ D * r ^ alpha n * lpNorm f 2 volume) :
    ∃ C ≥ (0 : ℝ), ∀ (x : E n), ∀ y ∈ K, ∀ r ∈ Ioc (0 : ℝ) 1, Metric.ball x r ⊆ K → Metric.ball y r ⊆ K →
      ∀ f : E n → ℂ, AdmD A f → (∀ z, z ∉ Metric.ball y r → f z = 0) →
        lpNorm (kernelOp U G f) 2 (volume.restrict (Metric.ball x r)) ≤
          C * r ^ (2 * alpha n) * lpNorm f 2 volume := by
  obtain ⟨E₀, hE₀, hShell⟩ := green_shell_l2_on_ball hn hL hG hA hAU hV hK hKV
  refine ⟨D + E₀ * D, by positivity, ?_⟩
  intro x y hy r hr hB hBy f hf hfB
  obtain ⟨v, e, dv, ddv, hv, hvc, hvs, he, heV, heq, hvB, heB⟩ := hloc x y hy r hr hB hBy f hf hfB
  have hrep := ae_restrict_of_ae_restrict_of_subset (hB.trans (hKV.trans hV))
    (green_localization_identity hG hA hAU hv hvc hvs hf he heq)
  rw [lpNorm_congr_ae hrep]
  have hvm : MemLp v 2 (volume.restrict (Metric.ball x r)) :=
    (hv.1.1 K (hKV.trans hV) hK).mono_measure (Measure.restrict_mono hB le_rfl)
  have htri := lpNorm_sub_le hvm (by norm_num : (1 : ℝ≥0∞) ≤ 2) (g := kernelOp U G e)
  have hpow : r ^ ((n : ℝ) / 2) * r ^ alpha n ≤ r ^ (2 * alpha n) := by
    rw [← Real.rpow_add hr.1]
    apply Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold alpha
    split_ifs <;> linarith
  have hs := (hShell he heV hr.1 hB).trans
    (mul_le_mul_of_nonneg_left heB (mul_nonneg hE₀ (Real.rpow_nonneg hr.1.le _)))
  have hpow' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpow (show 0 ≤ lpNorm f 2 volume from lpNorm_nonneg))
    (mul_nonneg hE₀ hD)
  apply htri.trans
  refine (add_le_add hvB hs).trans ?_
  convert add_le_add_left hpow' (D * r ^ (2 * alpha n) * lpNorm f 2 volume) using 1 <;> ring

end LocalCalderon.Thm21.GB
