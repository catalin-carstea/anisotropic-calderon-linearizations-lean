module

public import Proof.LocalCalderon.Thm21CarlemanH2
public import Proof.LocalCalderon.CarlemanComplex
import Mathlib

/-! Complex-valued `H²` form of the Carleman estimate for the weight `e^{τψ}` with absorption of
lower-order terms.

Adapted from `Proof/LocalCalderon/CarlemanComplex.lean` (Leanflow-v2 paper
`anisotropic-calderon-linearizations`). -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace LocalCalderon.Carleman

variable {d : ℕ}

theorem tw_integrable_exp_sq {K : Set (E d)} (hK : IsCompact K) {ψ : E d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (τ : ℝ) {F : E d → ℝ} (hF : MemLp F 2 volume)
    (hFK : ∀ x, x ∉ K → F x = 0) :
    Integrable (fun x => Real.exp (2 * τ * ψ x) * F x ^ 2) := by
  have hEc : Continuous (fun x => Real.exp (τ * ψ x)) := by
    have := hψ.continuous; fun_prop
  have := (memLp_weight_mul hK hEc hF hFK).integrable_sq
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [show 2 * τ * ψ x = 2 * (τ * ψ x) by ring, exp_two_mul_mul_sq]

theorem tw_carleman_complex {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K₀ : Set (E d)} (hK₀ : IsCompact K₀) {δ : ℝ}
    (hδ : 0 < δ) (τ₀ C₀ : ℝ) (hC₀ : 0 < C₀)
    (hsm : ∀ τ ≥ τ₀, ∀ w : E d → ℝ, ContDiff ℝ ∞ w → tsupport w ⊆ cthickening δ K₀ →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * ψ x) * nsq (grad w x)) ≤
      C₀ * ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2) :
    ∀ τ ≥ max τ₀ 1, ∀ M : ℝ, 0 ≤ M → 4 * C₀ * M ≤ τ →
      ∀ (W : E d → ℂ) (H : Fin d → E d → ℂ) (G : Fin d → Fin d → E d → ℂ), H2DataC W H G →
      (∀ x, x ∉ K₀ → W x = 0 ∧ (∀ k, H k x = 0) ∧ ∀ i k, G i k x = 0) →
      ∀ Φ : E d → ℝ, MemLp Φ 2 volume → (∀ x, x ∉ K₀ → Φ x = 0) →
      (∀ᵐ x ∂volume, ‖PjetC a H G x‖ ^ 2 ≤ 2 * Φ x ^ 2 + 2 * M * (‖W x‖ ^ 2 + ∑ k, ‖H k x‖ ^ 2)) →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * ‖W x‖ ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * ψ x) * ∑ k, ‖H k x‖ ^ 2) ≤
      4 * C₀ * ∫ x, Real.exp (2 * τ * ψ x) * Φ x ^ 2 := by
  intro τ hτ M hM hCM W H G hd hs Φ hΦ hΦK hbd
  have hτ₀ : τ ≥ τ₀ := (le_max_left _ _).trans hτ
  have hτ1 : 1 ≤ τ := (le_max_right _ _).trans hτ
  set K := K₀ with hK
  have hKc : IsCompact K := hK₀
  have hsK : ∀ x, x ∉ K → W x = 0 ∧ (∀ k, H k x = 0) ∧ ∀ i k, G i k x = 0 := fun x hx =>
    hs x hx
  have h1 := tw_carleman_H2 ha hψ hK₀ hδ τ C₀ (hsm τ hτ₀) _ _ _ hd.re
    (fun x hx => ⟨by simp [(hs x hx).1], fun k => by simp [(hs x hx).2.1 k],
      fun i k => by simp [(hs x hx).2.2 i k]⟩)
  have h2 := tw_carleman_H2 ha hψ hK₀ hδ τ C₀ (hsm τ hτ₀) _ _ _ hd.im
    (fun x hx => ⟨by simp [(hs x hx).1], fun k => by simp [(hs x hx).2.1 k],
      fun i k => by simp [(hs x hx).2.2 i k]⟩)
  set ew : E d → ℝ := fun x => Real.exp (2 * τ * ψ x) with hew
  have hew0 : ∀ x, 0 ≤ ew x := fun x => (Real.exp_pos _).le
  have hewc : Continuous ew := by
    have : Continuous ψ := hψ.continuous
    simp only [hew]; fun_prop
  -- integrability of the real pieces
  have iW1 := tw_integrable_exp_sq hKc hψ τ hd.re.memLp_f (fun x hx => by simp [(hsK x hx).1])
  have iW2 := tw_integrable_exp_sq hKc hψ τ hd.im.memLp_f (fun x hx => by simp [(hsK x hx).1])
  have iH1 : ∀ k, Integrable (fun x => ew x * (H k x).re ^ 2) := fun k =>
    tw_integrable_exp_sq hKc hψ τ (hd.re.memLp_h k) (fun x hx => by simp [(hsK x hx).2.1 k])
  have iH2 : ∀ k, Integrable (fun x => ew x * (H k x).im ^ 2) := fun k =>
    tw_integrable_exp_sq hKc hψ τ (hd.im.memLp_h k) (fun x hx => by simp [(hsK x hx).2.1 k])
  have hPmem1 := memLp_Pjet hKc ha (fun k => hd.re.memLp_h k) (fun i k => hd.re.memLp_g i k)
    (fun k x hx => by simp [(hsK x hx).2.1 k]) (fun i k x hx => by simp [(hsK x hx).2.2 i k])
  have hPmem2 := memLp_Pjet hKc ha (fun k => hd.im.memLp_h k) (fun i k => hd.im.memLp_g i k)
    (fun k x hx => by simp [(hsK x hx).2.1 k]) (fun i k x hx => by simp [(hsK x hx).2.2 i k])
  have vP : ∀ x, x ∉ K → Pjet a (fun k x => (H k x).re) (fun i k x => (G i k x).re) x = 0 := by
    intro x hx; simp [Pjet, (hsK x hx).2.1, (hsK x hx).2.2]
  have vP' : ∀ x, x ∉ K → Pjet a (fun k x => (H k x).im) (fun i k x => (G i k x).im) x = 0 := by
    intro x hx; simp [Pjet, (hsK x hx).2.1, (hsK x hx).2.2]
  have iP1 := tw_integrable_exp_sq hKc hψ τ hPmem1 vP
  have iP2 := tw_integrable_exp_sq hKc hψ τ hPmem2 vP'
  -- complex integrals
  have iW : Integrable (fun x => ew x * ‖W x‖ ^ 2) := by
    have := iW1.add iW2
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, hew, normsq_eq]; ring
  have iHre : Integrable (fun x => ew x * ∑ k, (H k x).re ^ 2) := by
    have := integrable_finsetSum Finset.univ fun k _ => iH1 k
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_apply, Finset.mul_sum]
  have iHim : Integrable (fun x => ew x * ∑ k, (H k x).im ^ 2) := by
    have := integrable_finsetSum Finset.univ fun k _ => iH2 k
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Finset.sum_apply, Finset.mul_sum]
  have iHs : Integrable (fun x => ew x * ∑ k, ‖H k x‖ ^ 2) := by
    refine (iHre.add iHim).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, normsq_eq, ← mul_add, ← Finset.sum_add_distrib]
  have hPnorm : ∀ x, ew x * ‖PjetC a H G x‖ ^ 2 =
      ew x * Pjet a (fun k x => (H k x).re) (fun i k x => (G i k x).re) x ^ 2 +
      ew x * Pjet a (fun k x => (H k x).im) (fun i k x => (G i k x).im) x ^ 2 := by
    intro x; rw [normsq_eq, re_PjetC, im_PjetC]; ring
  have iP : Integrable (fun x => ew x * ‖PjetC a H G x‖ ^ 2) :=
    (iP1.add iP2).congr (Eventually.of_forall fun x => (hPnorm x).symm)
  have iΦ : Integrable (fun x => ew x * Φ x ^ 2) := tw_integrable_exp_sq hKc hψ τ hΦ hΦK
  -- the sum of the two real estimates
  have e1 : (∫ x, ew x * ‖W x‖ ^ 2) =
      (∫ x, ew x * (W x).re ^ 2) + ∫ x, ew x * (W x).im ^ 2 := by
    rw [← integral_add iW1 iW2]; congr 1; funext x; simp only [normsq_eq]; ring
  have e2 : (∫ x, ew x * ∑ k, ‖H k x‖ ^ 2) =
      (∫ x, ew x * ∑ k, (H k x).re ^ 2) + ∫ x, ew x * ∑ k, (H k x).im ^ 2 := by
    rw [← integral_add iHre iHim]; congr 1; funext x
    simp only [normsq_eq, Finset.sum_add_distrib, mul_add]
  have e3 : (∫ x, ew x * ‖PjetC a H G x‖ ^ 2) =
      (∫ x, ew x * Pjet a (fun k x => (H k x).re) (fun i k x => (G i k x).re) x ^ 2) +
      ∫ x, ew x * Pjet a (fun k x => (H k x).im) (fun i k x => (G i k x).im) x ^ 2 := by
    rw [← integral_add iP1 iP2]; congr 1; funext x; exact hPnorm x
  have hbase : τ ^ 3 * (∫ x, ew x * ‖W x‖ ^ 2) + τ * (∫ x, ew x * ∑ k, ‖H k x‖ ^ 2) ≤
      C₀ * ∫ x, ew x * ‖PjetC a H G x‖ ^ 2 := by
    rw [e1, e2, e3]
    have h1' : τ ^ 3 * (∫ x, ew x * (W x).re ^ 2) + τ * (∫ x, ew x * ∑ k, (H k x).re ^ 2) ≤
        C₀ * ∫ x, ew x * Pjet a (fun k x => (H k x).re) (fun i k x => (G i k x).re) x ^ 2 := h1
    have h2' : τ ^ 3 * (∫ x, ew x * (W x).im ^ 2) + τ * (∫ x, ew x * ∑ k, (H k x).im ^ 2) ≤
        C₀ * ∫ x, ew x * Pjet a (fun k x => (H k x).im) (fun i k x => (G i k x).im) x ^ 2 := h2
    linarith
  -- absorb the lower-order terms
  have hIW : 0 ≤ ∫ x, ew x * ‖W x‖ ^ 2 := integral_nonneg fun x => mul_nonneg (hew0 x) (sq_nonneg _)
  have hIH : 0 ≤ ∫ x, ew x * ∑ k, ‖H k x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg (hew0 x) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hpt : ∫ x, ew x * ‖PjetC a H G x‖ ^ 2 ≤ 2 * (∫ x, ew x * Φ x ^ 2) +
      2 * M * ((∫ x, ew x * ‖W x‖ ^ 2) + ∫ x, ew x * ∑ k, ‖H k x‖ ^ 2) := by
    have hs1 : Integrable (fun x => 2 * M * (ew x * ‖W x‖ ^ 2 + ew x * ∑ k, ‖H k x‖ ^ 2)) :=
      (iW.add iHs).const_mul (2 * M)
    have : ∫ x, ew x * ‖PjetC a H G x‖ ^ 2 ≤ ∫ x, (2 * (ew x * Φ x ^ 2) +
        2 * M * (ew x * ‖W x‖ ^ 2 + ew x * ∑ k, ‖H k x‖ ^ 2)) := by
      refine integral_mono_ae iP ((iΦ.const_mul 2).add hs1) ?_
      filter_upwards [hbd] with x hx
      have h5 := mul_le_mul_of_nonneg_left hx (hew0 x)
      nlinarith
    refine this.trans (le_of_eq ?_)
    rw [integral_add (iΦ.const_mul 2) hs1, integral_const_mul,
      integral_const_mul, integral_add iW iHs]
  have hτ3 : τ ≤ τ ^ 3 := by nlinarith [sq_nonneg τ]
  have hτIW : τ * (∫ x, ew x * ‖W x‖ ^ 2) ≤ τ ^ 3 * ∫ x, ew x * ‖W x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hτ3 hIW
  have hCM : 2 * C₀ * M ≤ τ / 2 := by linarith
  have habs : 2 * C₀ * M * ((∫ x, ew x * ‖W x‖ ^ 2) + ∫ x, ew x * ∑ k, ‖H k x‖ ^ 2) ≤
      (τ / 2) * ((∫ x, ew x * ‖W x‖ ^ 2) + ∫ x, ew x * ∑ k, ‖H k x‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hCM (add_nonneg hIW hIH)
  have := mul_le_mul_of_nonneg_left hpt hC₀.le
  nlinarith

end LocalCalderon.Carleman
