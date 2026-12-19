module

public import Proof.LocalCalderon.GreenBdSmoothUnitJet
public import Proof.LocalCalderon.GreenBdSmoothScale
public import Proof.LocalCalderon.GreenBdScale
public import Proof.LocalCalderon.GreenBdAffine
import Proof.LocalCalderon.GreenBdJetScale
import Proof.LocalCalderon.InteriorH2
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Metric Set TauCeti
open LocalCalderon.Thm21.GB.SM
open scoped ENNReal ContDiff Topology
open scoped Matrix.Norms.Elementwise

variable {n : ℕ}

/-- The rescaled estimate of the `k`-th derivative in physical coordinates. -/
theorem jet_of_unit_ball_estimate {f : E n → ℂ} {x : E n} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hx : x ∈ Ω) {r D : ℝ} (hr : 0 < r) (k : ℕ)
    (hunit : ‖iteratedFDeriv ℝ k (fun z => f (r • z + x)) 0‖ ≤
      D * Real.sqrt (∫ z in ball (0 : E n) 1, ‖f (r • z + x)‖ ^ 2)) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      D * r ^ (-(n : ℝ) / 2 - k) * Real.sqrt (∫ z in ball x r, ‖f z‖ ^ 2) := by
  let g : E n → ℂ := fun z => f (r • z + x)
  let Ω' : Set (E n) := (fun z => r • z + x) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (by fun_prop)
  have hg : ContDiffOn ℝ ∞ g Ω' :=
    hf.comp (affine_contDiff x r).contDiffOn (fun y hy => hy)
  have hfg : f = fun y => g (r⁻¹ • y + (-(r⁻¹ • x))) := by
    funext y
    simp only [g, smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    congr 1; abel
  have hpt : r⁻¹ • x + (-(r⁻¹ • x)) ∈ Ω' := by
    simp [Ω', hx]
  have h1 := norm_iteratedFDeriv_affine_le hΩ' hg r⁻¹ (-(r⁻¹ • x)) k (z := x) hpt
  rw [← hfg] at h1
  have h2 : r⁻¹ • x + (-(r⁻¹ • x)) = 0 := by simp
  rw [h2] at h1
  have habs : |r⁻¹| ^ k = r ^ (-(k : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr hr), Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
  rw [habs] at h1
  have hint : (∫ z in ball (0 : E n) 1, ‖f (r • z + x)‖ ^ 2) =
      (r ^ n)⁻¹ * ∫ z in ball x r, ‖f z‖ ^ 2 := by
    have := setIntegral_comp_affine_ball (fun z => ‖f z‖ ^ 2) x hr 1
    simpa only [mul_one, add_comm x] using this
  rw [hint, Real.sqrt_mul (inv_nonneg.mpr (pow_nonneg hr.le n))] at hunit
  have hpow : Real.sqrt ((r ^ n)⁻¹) = r ^ (-(n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le]
    congr 1
    ring
  rw [hpow] at hunit
  calc ‖iteratedFDeriv ℝ k f x‖ ≤ r ^ (-(k : ℝ)) * ‖iteratedFDeriv ℝ k g 0‖ := h1
    _ ≤ r ^ (-(k : ℝ)) * (D * (r ^ (-(n : ℝ) / 2) * Real.sqrt (∫ z in ball x r, ‖f z‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (by simpa [g, mul_assoc] using hunit) (by positivity)
    _ = D * r ^ (-(n : ℝ) / 2 - k) * Real.sqrt (∫ z in ball x r, ‖f z‖ ^ 2) := by
        rw [show -(n : ℝ) / 2 - k = -(n : ℝ) / 2 + -(k : ℝ) by ring, Real.rpow_add hr]
        ring

theorem good_affine {f : E n → ℂ} {Ω : Set (E n)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    {x : E n} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {K : ℝ} (hK : 0 ≤ K) {k : ℕ}
    (hball : ball x r ⊆ Ω) (hb : ∀ l ≤ k, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ l f y‖ ≤ K)
    (c : ℂ) (hc : ‖c‖ ≤ 1) :
    Good (ball (0 : E n) 1) k K (fun z => c * f (r • z + x)) := by
  have hmaps : ∀ z ∈ ball (0 : E n) 1, r • z + x ∈ ball x r := fun z hz => by
    rw [mem_ball_iff_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [mem_ball_zero_iff] at hz
    nlinarith
  have hcomp : ContDiffOn ℝ ∞ (fun z => f (r • z + x)) (ball (0 : E n) 1) :=
    hf.comp (affine_contDiff x r).contDiffOn (fun z hz => hball (hmaps z hz))
  refine ⟨contDiffOn_const.mul hcomp, fun l hl z hz => ?_⟩
  let L : ℂ →L[ℝ] ℂ := c • ContinuousLinearMap.id ℝ ℂ
  have hL : ‖L‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v => ?_).trans hc
    simp [L, norm_smul, mul_comm]
  have hfun : (fun z => c * f (r • z + x)) = L ∘ (fun z => f (r • z + x)) := by
    funext y; simp [L]
  have hat : ContDiffAt ℝ ∞ (fun z => f (r • z + x)) z :=
    hcomp.contDiffAt (isOpen_ball.mem_nhds hz)
  rw [hfun]
  refine (L.norm_iteratedFDeriv_comp_left hat (by exact_mod_cast le_top)).trans ?_
  have h1 := norm_iteratedFDeriv_affine_le hΩ
    hf r x l (z := z) (hball (hmaps z hz))
  have h2 := hb l hl _ (hmaps z hz)
  have hrl : |r| ^ l ≤ 1 := pow_le_one₀ (abs_nonneg r) (by rw [abs_of_pos hr]; exact hr1)
  calc ‖L‖ * ‖iteratedFDeriv ℝ l (fun z => f (r • z + x)) z‖
      ≤ 1 * (|r| ^ l * ‖iteratedFDeriv ℝ l f (r • z + x)‖) :=
        mul_le_mul hL h1 (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * K) := by
        gcongr
    _ = K := by ring

/-- The physical-ball estimate of the `k`-th derivative for a normalized smooth equation with
uniformly bounded coefficient derivatives. -/
theorem normalized_ball_jet (hn : 2 ≤ n) {lam K : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) (k : ℕ) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ ξ : E n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {x : E n} {r : ℝ}, 0 < r → r ≤ 1 →
      ∀ {Ω : Opens (E n)}, closedBall x r ⊆ Ω →
      ∀ {L : Op n} {m : E n → Matrix (Fin n) (Fin n) ℝ},
      L.Admissible Ω → SmoothElliptic Ω m → (∀ y ∈ Ω, L.a y = cplx (m y)) →
      ContDiffOn ℝ ∞ L.c Ω →
      (∀ i j, ∀ l ≤ k, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ l (fun z => (m z i j : ℂ)) y‖ ≤ K) →
      (∀ i, ∀ l ≤ k, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ l (fun z => L.b z i) y‖ ≤ K) →
      (∀ l ≤ k, ∀ y ∈ ball x r, ‖iteratedFDeriv ℝ l L.c y‖ ≤ K) →
      (∀ y ∈ ball x r, ∀ i j, |m y i j - A i j| ≤ δ) →
      ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ},
      H2Loc Ω u Du D2u →
      (∀ᵐ y ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u y = 0) →
      ContDiffOn ℝ ∞ u Ω →
      ‖iteratedFDeriv ℝ k u x‖ ≤
        C * r ^ (-(n : ℝ) / 2 - k) * Real.sqrt (∫ y in ball x r, ‖u y‖ ^ 2) := by
  obtain ⟨δ, hδ, C, hC, hunit⟩ := normalized_unit_jet hn hlam hK k
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro A hA x r hr hr1 Ω hΩ L m hL hm hprincipal hcΩ hmb hbb hcb hosc u Du D2u hu heq hreg
  let Φ := affine x r
  let V : Opens (E n) := ⟨Φ ⁻¹' (Ω : Set (E n)), Ω.isOpen.preimage (affine_contDiff x r).continuous⟩
  have hmaps : MapsTo Φ V Ω := fun _ hz => hz
  let N : Op n := ⟨L.a ∘ Φ, fun z i => (r : ℂ) * L.b (Φ z) i, fun z => (r : ℂ)^2 * L.c (Φ z)⟩
  have hm' : SmoothElliptic V (m ∘ Φ) :=
    ⟨fun i j => (hm.1 i j).comp (affine_contDiff x r).contDiffOn hmaps,
      fun z hz => hm.2 _ (hmaps hz)⟩
  have hp' : ∀ z ∈ V, N.a z = cplx ((m ∘ Φ) z) := fun z hz => hprincipal _ (hmaps hz)
  have hMem {K : Set (E n)} (hK : IsCompact K) (hKV : K ⊆ V) {f : E n → ℂ}
      (hf : MemLp f ⊤ (volume.restrict (Φ '' K))) :
      MemLp (f ∘ Φ) ⊤ (volume.restrict K) :=
    (affine_memLp_pullback (x := x) hr hf).mono_measure
      (Measure.restrict_mono (subset_preimage_image _ _) le_rfl)
  have hc' : LInfLoc V N.c := by
    intro K hKV hK
    exact (hMem hK hKV (hL.2.2.1 _ ((hmaps.mono_left hKV).image_subset)
      (hK.image (affine_contDiff x r).continuous))).const_mul _
  have hN : N.Admissible V :=
    ⟨fun i j => (hL.1 i j).comp (affine_contDiff x r).contDiffOn hmaps,
      fun i => contDiffOn_const.mul ((hL.2.1 i).comp (affine_contDiff x r).contDiffOn hmaps),
      hc', fun _ => 1, m ∘ Φ, contDiffOn_const, fun _ _ => one_ne_zero, hm',
      fun z hz => by rw [hp' z hz, one_smul]⟩
  have hball : Φ ⁻¹' ball x r = ball (0 : E n) 1 := by
    simpa only [mul_one] using affine_preimage_ball x hr 1
  have hclosed : Φ ⁻¹' closedBall x r = closedBall (0 : E n) 1 := by
    simpa only [mul_one] using affine_preimage_closedBall x hr 1
  have hcl : closedBall (0 : E n) 1 ⊆ V := fun z hz => hΩ (by rwa [← hclosed] at hz)
  have hbr : ball (0 : E n) 1 ⊆ V := ball_subset_closedBall.trans hcl
  have hballΩ : ball x r ⊆ (Ω : Set (E n)) := ball_subset_closedBall.trans hΩ
  have hrnorm : ‖(r : ℂ)‖ = r := by simp [Complex.norm_real, abs_of_pos hr]
  have hcV : ContDiffOn ℝ ∞ N.c V :=
    contDiffOn_const.mul (hcΩ.comp (affine_contDiff x r).contDiffOn hmaps)
  have hmG : ∀ i j, Good (ball (0 : E n) 1) k K (fun z => ((m ∘ Φ) z i j : ℂ)) := fun i j => by
    have := good_affine Ω.isOpen (Complex.ofRealCLM.contDiff.comp_contDiffOn (hm.1 i j)) hr hr1
      hK hballΩ (hmb i j) 1 (by simp)
    simpa [Φ, affine, Function.comp] using this
  have hbG : ∀ i, Good (ball (0 : E n) 1) k K (fun z => N.b z i) := fun i =>
    good_affine Ω.isOpen (hL.2.1 i) hr hr1 hK hballΩ (hbb i) (r : ℂ) (by rw [hrnorm]; exact hr1)
  have hcG : Good (ball (0 : E n) 1) k K N.c :=
    good_affine Ω.isOpen hcΩ hr hr1 hK hballΩ hcb ((r : ℂ) ^ 2) (by
      rw [norm_pow, hrnorm]; nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)])
  have hEq' : ∀ᵐ z ∂volume.restrict (V : Set (E n)),
      N.jet (u ∘ Φ) (fun z => r • Du (Φ z)) (fun z => r ^ 2 • D2u (Φ z)) z = 0 := by
    filter_upwards [affine_ae_pullback (x := x) hr heq] with z hz
    have hIdent : N.jet (u ∘ Φ) (fun z => r • Du (Φ z)) (fun z => r ^ 2 • D2u (Φ z)) z =
        (r : ℂ)^2 * L.jet u Du D2u (Φ z) := by
      have hd (i : Fin n) : (r • Du (Φ z)) (axis i) = r • Du (Φ z) (axis i) := rfl
      have hh (i j : Fin n) :
          (r ^ 2 • D2u (Φ z)) (axis i) (axis j) = r ^ 2 • D2u (Φ z) (axis i) (axis j) := rfl
      simp only [N, Op.jet, Function.comp_apply, hd, hh, Complex.real_smul,
        Complex.ofReal_pow, mul_add, mul_neg, Finset.mul_sum]
      congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          ring
      · ring
    rw [hIdent, hz, mul_zero]
  have hest := hunit hA hcl hN hm' hp' hcV hmG hbG hcG
    (fun y hy i j => hosc (Φ y) (by rwa [← hball] at hy) i j)
    (affine_h2 hr hmaps hu) hEq'
    (hreg.comp (affine_contDiff x r).contDiffOn hmaps)
  have hf : MemLp (u ∘ Φ) 2 (volume.restrict (ball (0 : E n) 1)) := by
    rw [← hball]
    exact affine_memLp_pullback (x := x) hr
      ((hu.1.1 _ hΩ (isCompact_closedBall x r)).mono_measure
        (Measure.restrict_mono ball_subset_closedBall le_rfl))
  have hnrm : lpNorm (u ∘ Φ) 2 (volume.restrict (ball (0 : E n) 1)) =
      Real.sqrt (∫ z in ball (0 : E n) 1, ‖u (Φ z)‖ ^ 2) := by
    change _ = Real.sqrt (∫ z, ‖(u ∘ Φ) z‖ ^ 2 ∂volume.restrict (ball (0 : E n) 1))
    rw [int_sq_eq_gen hf, Real.sqrt_sq (ENNReal.toReal_nonneg)]
    rfl
  change ‖iteratedFDeriv ℝ k (u ∘ Φ) 0‖ ≤ C * lpNorm (u ∘ Φ) 2 (volume.restrict (ball (0 : E n) 1))
    at hest
  rw [hnrm] at hest
  have hux : x ∈ (Ω : Set (E n)) := hΩ (mem_closedBall_self hr.le)
  exact jet_of_unit_ball_estimate Ω.isOpen hreg hux hr k hest

end LocalCalderon.Thm21.GB
