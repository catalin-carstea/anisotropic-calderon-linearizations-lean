module

public import Proof.LocalCalderon.GreenBdRealComponents
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace TauCeti
open LocalCalderon.Thm21.GK0
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem complex_norm_le_components (z : ℂ) : ‖z‖ ≤ ‖z.re‖ + ‖z.im‖ := by
  conv_lhs => rw [← Complex.re_add_im z]
  simpa [norm_mul] using norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)

private theorem grad_axis_le (s : ℂ →L[ℝ] ℝ) (D : E n →L[ℝ] ℂ) (i : Fin n) :
    ‖s (D (axis i))‖ ≤ ‖gradCLM s D‖ := by
  rw [← gradCLM_apply]
  simpa [axis, PiLp.norm_single] using norm_inner_le_norm (𝕜 := ℝ)
    (gradCLM s D) (axis i)

/-- Bounded lower-order coefficients control each real forcing term by the
sum of the real and imaginary Sobolev component norms. -/
theorem normalized_forcing_bound {L : Op n} {Ω : Opens (E n)} {μ : Measure (E n)}
    (hμ : μ ≤ volume.restrict (Ω : Set (E n))) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, MemLp (fun x => L.b x i) ⊤ μ) (hc : MemLp L.c ⊤ μ)
    (hbB : ∀ᵐ x ∂μ, ∀ i, ‖L.b x i‖ ≤ B) (hcB : ∀ᵐ x ∂μ, ‖L.c x‖ ≤ B)
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : HasWeakFDerivOn volume Ω u Du) (hDu : HasWeakFDerivOn volume Ω Du D2u)
    (wr wi : Wkp (volume : Measure (E n)) Ω p 2)
    (hr : (Wkp.value 2 wr : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun x => (u x).re)
    (hi : (Wkp.value 2 wi : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun x => (u x).im)
    (s : ℂ →L[ℝ] ℝ) (hs : ∀ z, ‖s z‖ ≤ ‖z‖) :
    let f := fun x => s (∑ i, L.b x i * Du x (axis i) + L.c x * u x)
    MemLp f p μ ∧ lpNorm f p μ ≤
      B * ((n : ℝ) * (lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wr)) p μ +
          lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wi)) p μ) +
        (lpNorm (Wkp.value 2 wr) p μ + lpNorm (Wkp.value 2 wi) p μ)) := by
  let gr := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wr)
  let gi := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 wi)
  let vr := Wkp.value 2 wr
  let vi := Wkp.value 2 wi
  have hgr := ae_mono hμ (wkp_derivs_of_value Complex.reCLM hu hDu wr hr).1
  have hgi := ae_mono hμ (wkp_derivs_of_value Complex.imCLM hu hDu wi hi).1
  have hgrM := (Lp.memLp gr).mono_measure hμ
  have hgiM := (Lp.memLp gi).mono_measure hμ
  have hvrM := (Lp.memLp vr).mono_measure hμ
  have hviM := (Lp.memLp vi).mono_measure hμ
  have huM : MemLp u p μ := memLp_of_re_im (hvrM.ae_eq (ae_mono hμ hr))
    (hviM.ae_eq (ae_mono hμ hi))
  have hDM (i : Fin n) : MemLp (fun x => Du x (axis i)) p μ := by
    apply memLp_of_re_im
    · refine (hgrM.inner_const (𝕜 := ℝ) (axis i)).ae_eq ?_
      filter_upwards [hgr] with x hx
      change ⟪gr x, axis i⟫_ℝ = (Du x (axis i)).re
      rw [hx, gradCLM_apply]; rfl
    · refine (hgiM.inner_const (𝕜 := ℝ) (axis i)).ae_eq ?_
      filter_upwards [hgi] with x hx
      change ⟪gi x, axis i⟫_ℝ = (Du x (axis i)).im
      rw [hx, gradCLM_apply]; rfl
  have hBM (i : Fin n) : MemLp (fun x => L.b x i * Du x (axis i)) p μ := by
    exact (hb i).mul (hDM i)
  have hCM : MemLp (fun x => L.c x * u x) p μ := hc.mul huM
  have hFM : MemLp (fun x => (∑ i, L.b x i * Du x (axis i)) + L.c x * u x) p μ := by
    refine ((memLp_finsetSum' Finset.univ fun i _ => hBM i).add hCM).ae_eq ?_
    exact .of_forall fun x => by simp only [Pi.add_apply, Finset.sum_apply]
  have hsM := hFM.continuousLinearMap_comp s
  refine ⟨hsM, ?_⟩
  let a := fun x => ‖gr x‖ + ‖gi x‖
  let b := fun x => ‖vr x‖ + ‖vi x‖
  have haM : MemLp a p μ := hgrM.norm.add hgiM.norm
  have hbM : MemLp b p μ := hvrM.norm.add hviM.norm
  have hdom : MemLp (fun x => (n : ℝ) * a x + b x) p μ := by
    exact (haM.const_mul (n : ℝ)).add hbM
  have hpt : ∀ᵐ x ∂μ, ‖s ((∑ i, L.b x i * Du x (axis i)) + L.c x * u x)‖ ≤
      B * ‖(n : ℝ) * a x + b x‖ := by
    filter_upwards [hgr, hgi, ae_mono hμ hr, ae_mono hμ hi, hbB, hcB] with x h₁ h₂ h₃ h₄ h₅ h₆
    have hv : ‖u x‖ ≤ b x := by
      unfold b
      rw [show vr x = (u x).re from h₃, show vi x = (u x).im from h₄]
      exact complex_norm_le_components _
    have hg (i : Fin n) : ‖Du x (axis i)‖ ≤ a x := by
      unfold a
      rw [show gr x = _ from h₁, show gi x = _ from h₂]
      exact (complex_norm_le_components _).trans
        (add_le_add (grad_axis_le Complex.reCLM _ _) (grad_axis_le Complex.imCLM _ _))
    have hsum : (∑ i, ‖L.b x i * Du x (axis i)‖) ≤ (n : ℝ) * (B * a x) := by
      calc
        _ ≤ ∑ _i : Fin n, B * a x := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (h₅ i) (hg i) (norm_nonneg _) hB
        _ = _ := by simp
    rw [Real.norm_of_nonneg (show 0 ≤ (n : ℝ) * a x + b x by unfold a b; positivity)]
    calc
      _ ≤ ‖(∑ i, L.b x i * Du x (axis i)) + L.c x * u x‖ := hs _
      _ ≤ (∑ i, ‖L.b x i * Du x (axis i)‖) + ‖L.c x * u x‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
      _ ≤ (n : ℝ) * (B * a x) + B * b x := add_le_add hsum (by
        rw [norm_mul]
        exact mul_le_mul h₆ hv (norm_nonneg _) hB)
      _ = _ := by ring
  have ha := lpNorm_add_le hgrM.norm (Fact.out : 1 ≤ p) (g := fun x => ‖gi x‖)
  have hb' := lpNorm_add_le hvrM.norm (Fact.out : 1 ≤ p) (g := fun x => ‖vi x‖)
  simp only [lpNorm_norm hgrM.aestronglyMeasurable, lpNorm_norm hgiM.aestronglyMeasurable] at ha
  simp only [lpNorm_norm hvrM.aestronglyMeasurable, lpNorm_norm hviM.aestronglyMeasurable] at hb'
  have hh := lpNorm_add_le (haM.const_mul (n : ℝ)) (Fact.out : 1 ≤ p) (g := b)
  have he : (fun x => (n : ℝ) * a x) = (n : ℝ) • a := rfl
  rw [he, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hh
  exact (lpNorm_le_mul_lpNorm_of_ae_le_mul hsM.aestronglyMeasurable hdom hpt).trans
    (mul_le_mul_of_nonneg_left (hh.trans
      (add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)) hb')) hB)

end LocalCalderon.Thm21.GB
