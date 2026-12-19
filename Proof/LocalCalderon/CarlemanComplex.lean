module

public import Proof.LocalCalderon.CarlemanMollify
import Mathlib

/-! Complex-valued form of the Carleman estimate for compactly supported `H²` functions and
absorption of lower-order terms. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- Coordinate data of a complex `H²(ℝᵈ)` function. -/
structure H2DataC (W : E d → ℂ) (H : Fin d → E d → ℂ) (G : Fin d → Fin d → E d → ℂ) : Prop where
  first : ∀ k, TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (E d)) W (H k) (axis k)
  second : ∀ i k, TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens (E d)) (H k)
    (G i k) (axis i)
  memLp_W : MemLp W 2 volume
  memLp_H : ∀ k, MemLp (H k) 2 volume
  memLp_G : ∀ i k, MemLp (G i k) 2 volume

/-- The operator `div(a ∇·)` applied to complex second-order coordinate data. -/
def PjetC (a : Fin d → Fin d → E d → ℝ) (H : Fin d → E d → ℂ) (G : Fin d → Fin d → E d → ℂ)
    (x : E d) : ℂ :=
  ∑ i, ∑ k, ((a i k x : ℝ) : ℂ) * G i k x + ∑ k, ((∑ i, pd i (a i k) x : ℝ) : ℂ) * H k x

theorem H2DataC.re {W : E d → ℂ} {H : Fin d → E d → ℂ} {G : Fin d → Fin d → E d → ℂ}
    (hd : H2DataC W H G) :
    H2Data (fun x => (W x).re) (fun k x => (H k x).re) (fun i k x => (G i k x).re) where
  first k := by simpa using (hd.first k).clm_comp Complex.reCLM
  second i k := by simpa using (hd.second i k).clm_comp Complex.reCLM
  memLp_f := hd.memLp_W.re
  memLp_h k := (hd.memLp_H k).re
  memLp_g i k := (hd.memLp_G i k).re

theorem H2DataC.im {W : E d → ℂ} {H : Fin d → E d → ℂ} {G : Fin d → Fin d → E d → ℂ}
    (hd : H2DataC W H G) :
    H2Data (fun x => (W x).im) (fun k x => (H k x).im) (fun i k x => (G i k x).im) where
  first k := by simpa using (hd.first k).clm_comp Complex.imCLM
  second i k := by simpa using (hd.second i k).clm_comp Complex.imCLM
  memLp_f := hd.memLp_W.im
  memLp_h k := (hd.memLp_H k).im
  memLp_g i k := (hd.memLp_G i k).im

theorem re_PjetC (a : Fin d → Fin d → E d → ℝ) (H : Fin d → E d → ℂ)
    (G : Fin d → Fin d → E d → ℂ) (x : E d) :
    (PjetC a H G x).re = Pjet a (fun k x => (H k x).re) (fun i k x => (G i k x).re) x := by
  simp [PjetC, Pjet, Complex.re_sum, Complex.add_re]

theorem im_PjetC (a : Fin d → Fin d → E d → ℝ) (H : Fin d → E d → ℂ)
    (G : Fin d → Fin d → E d → ℂ) (x : E d) :
    (PjetC a H G x).im = Pjet a (fun k x => (H k x).im) (fun i k x => (G i k x).im) x := by
  simp [PjetC, Pjet, Complex.im_sum, Complex.add_im]


theorem normsq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

theorem integrable_exp_sq {K : Set (E d)} (hK : IsCompact K) {ψ : E d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (lam τ : ℝ) {F : E d → ℝ} (hF : MemLp F 2 volume)
    (hFK : ∀ x, x ∉ K → F x = 0) :
    Integrable (fun x => Real.exp (2 * τ * phi ψ lam x) * F x ^ 2) := by
  have hφc : Continuous (phi ψ lam) := (contDiff_phi hψ lam).continuous
  have hEc : Continuous (fun x => Real.exp (τ * phi ψ lam x)) := by fun_prop
  have := (memLp_weight_mul hK hEc hF hFK).integrable_sq
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [show 2 * τ * phi ψ lam x = 2 * (τ * phi ψ lam x) by ring, exp_two_mul_mul_sq]

theorem memLp_Pjet {K : Set (E d)} (hK : IsCompact K) {a : Fin d → Fin d → E d → ℝ}
    (ha : ∀ i k, ContDiff ℝ ∞ (a i k)) {h : Fin d → E d → ℝ} {g : Fin d → Fin d → E d → ℝ}
    (hh : ∀ k, MemLp (h k) 2 volume) (hg : ∀ i k, MemLp (g i k) 2 volume)
    (hhK : ∀ k x, x ∉ K → h k x = 0) (hgK : ∀ i k x, x ∉ K → g i k x = 0) :
    MemLp (Pjet a h g) 2 volume := by
  have hβc : ∀ k, Continuous (fun x => ∑ i, pd i (a i k) x) := fun k => by
    have : ∀ i, ContDiff ℝ ∞ (pd i (a i k)) := fun i => contDiff_pd (ha i k)
    fun_prop
  have h1 : MemLp (fun x => ∑ i, ∑ k, a i k x * g i k x) 2 volume :=
    memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun k _ =>
      memLp_weight_mul hK (ha i k).continuous (hg i k) (hgK i k)
  have h2 : MemLp (fun x => ∑ k, (∑ i, pd i (a i k) x) * h k x) 2 volume :=
    memLp_finsetSum _ fun k _ => memLp_weight_mul hK (hβc k) (hh k) (hhK k)
  exact h1.add h2


/-- **Carleman estimate for compactly supported complex `H²` functions with absorbed lower-order
terms.** Almost everywhere `‖Pjet‖² ≤ 2Φ² + 2M(‖W‖² + ∑ ‖Hₖ‖²)`, where `Φ ∈ L²` is the forcing
term; the estimate then holds for `τ ≥ C M`. -/
theorem carleman_complex {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i)
    (hquad_pos : ∀ x (ξ : Fin d → ℝ), ξ ≠ 0 → 0 < quad a x ξ)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : E d) {r : ℝ}
    (hr : 0 < r) (hgrad : ∀ x ∈ closedBall c r, fderiv ℝ ψ x ≠ 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ τ₀ C : ℝ, 0 < C ∧ ∀ τ ≥ τ₀, ∀ M : ℝ, 0 ≤ M → C * M ≤ τ →
      ∀ (W : E d → ℂ) (H : Fin d → E d → ℂ) (G : Fin d → Fin d → E d → ℂ), H2DataC W H G →
      ∀ r₀, r₀ < r →
      (∀ x, x ∉ closedBall c r₀ → W x = 0 ∧ (∀ k, H k x = 0) ∧ ∀ i k, G i k x = 0) →
      ∀ Φ : E d → ℝ, MemLp Φ 2 volume → (∀ x, x ∉ closedBall c r → Φ x = 0) →
      (∀ᵐ x ∂volume, ‖PjetC a H G x‖ ^ 2 ≤ 2 * Φ x ^ 2 + 2 * M * (‖W x‖ ^ 2 + ∑ k, ‖H k x‖ ^ 2)) →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * phi ψ lam x) * ‖W x‖ ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * phi ψ lam x) * ∑ k, ‖H k x‖ ^ 2) ≤
      C * ∫ x, Real.exp (2 * τ * phi ψ lam x) * Φ x ^ 2 := by
  obtain ⟨lam, hlam, τ₀, C₀, hC₀, hmain⟩ := carleman_H2 ha hsymm hquad_pos hψ c hr hgrad
  refine ⟨lam, hlam, max τ₀ 1, 4 * C₀, by positivity, ?_⟩
  intro τ hτ M hM hCM W H G hd r₀ hr₀ hs Φ hΦ hΦK hbd
  have hτ₀ : τ ≥ τ₀ := (le_max_left _ _).trans hτ
  have hτ1 : 1 ≤ τ := (le_max_right _ _).trans hτ
  set K := closedBall c r with hK
  have hKc : IsCompact K := isCompact_closedBall c r
  have hsK : ∀ x, x ∉ K → W x = 0 ∧ (∀ k, H k x = 0) ∧ ∀ i k, G i k x = 0 := fun x hx =>
    hs x (fun hx' => hx (closedBall_subset_closedBall hr₀.le hx'))
  have h1 := hmain τ hτ₀ _ _ _ hd.re r₀ hr₀
    (fun x hx => ⟨by simp [(hs x hx).1], fun k => by simp [(hs x hx).2.1 k],
      fun i k => by simp [(hs x hx).2.2 i k]⟩)
  have h2 := hmain τ hτ₀ _ _ _ hd.im r₀ hr₀
    (fun x hx => ⟨by simp [(hs x hx).1], fun k => by simp [(hs x hx).2.1 k],
      fun i k => by simp [(hs x hx).2.2 i k]⟩)
  set ew : E d → ℝ := fun x => Real.exp (2 * τ * phi ψ lam x) with hew
  have hew0 : ∀ x, 0 ≤ ew x := fun x => (Real.exp_pos _).le
  have hewc : Continuous ew := by
    have : Continuous (phi ψ lam) := (contDiff_phi hψ lam).continuous
    simp only [hew]; fun_prop
  -- integrability of the real pieces
  have iW1 := integrable_exp_sq hKc hψ lam τ hd.re.memLp_f (fun x hx => by simp [(hsK x hx).1])
  have iW2 := integrable_exp_sq hKc hψ lam τ hd.im.memLp_f (fun x hx => by simp [(hsK x hx).1])
  have iH1 : ∀ k, Integrable (fun x => ew x * (H k x).re ^ 2) := fun k =>
    integrable_exp_sq hKc hψ lam τ (hd.re.memLp_h k) (fun x hx => by simp [(hsK x hx).2.1 k])
  have iH2 : ∀ k, Integrable (fun x => ew x * (H k x).im ^ 2) := fun k =>
    integrable_exp_sq hKc hψ lam τ (hd.im.memLp_h k) (fun x hx => by simp [(hsK x hx).2.1 k])
  have hPmem1 := memLp_Pjet hKc ha (fun k => hd.re.memLp_h k) (fun i k => hd.re.memLp_g i k)
    (fun k x hx => by simp [(hsK x hx).2.1 k]) (fun i k x hx => by simp [(hsK x hx).2.2 i k])
  have hPmem2 := memLp_Pjet hKc ha (fun k => hd.im.memLp_h k) (fun i k => hd.im.memLp_g i k)
    (fun k x hx => by simp [(hsK x hx).2.1 k]) (fun i k x hx => by simp [(hsK x hx).2.2 i k])
  have vP : ∀ x, x ∉ K → Pjet a (fun k x => (H k x).re) (fun i k x => (G i k x).re) x = 0 := by
    intro x hx; simp [Pjet, (hsK x hx).2.1, (hsK x hx).2.2]
  have vP' : ∀ x, x ∉ K → Pjet a (fun k x => (H k x).im) (fun i k x => (G i k x).im) x = 0 := by
    intro x hx; simp [Pjet, (hsK x hx).2.1, (hsK x hx).2.2]
  have iP1 := integrable_exp_sq hKc hψ lam τ hPmem1 vP
  have iP2 := integrable_exp_sq hKc hψ lam τ hPmem2 vP'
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
  have iΦ : Integrable (fun x => ew x * Φ x ^ 2) := integrable_exp_sq hKc hψ lam τ hΦ hΦK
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
