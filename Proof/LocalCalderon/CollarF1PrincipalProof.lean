module

public import Proof.LocalCalderon.CollarF1PrincipalReal
import Proof.LocalCalderon.CollarD4XTrace
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set Filter MeasureTheory
open scoped ContDiff Topology
variable {n : ℕ}

private theorem d1_map_linear (L : ℂ →L[ℝ] ℝ) {f : E n → ℂ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    d1 (L ∘ f) i x = L (d1 f i x) := by
  unfold d1
  rw [(L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]
  rfl

private theorem d2_map_linear (L : ℂ →L[ℝ] ℝ) {f : E n → ℂ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    d2 (L ∘ f) i j x = L (d2 f i j x) := by
  have h : (fun y => d1 (L ∘ f) j y) =ᶠ[𝓝 x] L ∘ d1 f j := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact d1_map_linear L (hy.differentiableAt (by norm_num)) j
  have hd : fderiv ℝ (d1 (L ∘ f) j) x = fderiv ℝ (L ∘ d1 f j) x := h.fderiv_eq
  calc
    d2 (L ∘ f) i j x = d1 (L ∘ d1 f j) i x := congrArg (fun A : E n →L[ℝ] ℝ => A (axis i)) hd
    _ = L (d2 f i j x) := d1_map_linear L
      ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        |>.differentiableAt one_ne_zero) i

private theorem lapComplex_map_linear (L : ℂ →L[ℝ] ℝ) (g : MetricField n)
    {f : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ 2 f x) :
    L (lapComplex g f x) = lap g (L ∘ f) x := by
  have hL (r : ℝ) (z : ℂ) : L ((r : ℂ) * z) = r * L z := by
    change L (r • z) = r * L z
    rw [map_smul]
    rfl
  rw [D4X.lap_eq]
  simp only [lapComplex, map_sub, map_sum, hL, ← d1_map_linear L (hf.differentiableAt (by norm_num)),
    ← d2_map_linear L hf, D4X.hessMat, mul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [christoffelTrace, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem lapComplex_norm_sq (g : MetricField n) {f : E n → ℂ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) :
    ‖lapComplex g f x‖ ^ 2 = (lap g (fun y => (f y).re) x) ^ 2 + (lap g (fun y => (f y).im) x) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change Complex.reCLM (lapComplex g f x) * Complex.reCLM (lapComplex g f x) +
    Complex.imCLM (lapComplex g f x) * Complex.imCLM (lapComplex g f x) = _
  rw [lapComplex_map_linear Complex.reCLM g hf, lapComplex_map_linear Complex.imCLM g hf]
  have hr : (Complex.reCLM : ℂ → ℝ) ∘ f = fun y => (f y).re := by funext y; rfl
  have hi : (Complex.imCLM : ℂ → ℝ) ∘ f = fun y => (f y).im := by funext y; rfl
  rw [hr, hi, pow_two, pow_two]

private theorem principalEnergyDensity_parts (C : Collar n) (m : ℕ) (s : ℝ)
    (u : P n → ℂ) (p : P n) :
    principalEnergyDensity C m s u p =
      (realPrincipalGradientDensity C m s (fun y => (u y).re) p +
        realPrincipalMassDensity C m s (fun y => (u y).re) p) +
      (realPrincipalGradientDensity C m s (fun y => (u y).im) p +
        realPrincipalMassDensity C m s (fun y => (u y).im) p) := by
  simp only [principalEnergyDensity, realPrincipalGradientDensity, realPrincipalMassDensity,
    radialEnergyWeight, Complex.sq_norm, Complex.normSq_apply, div_eq_mul_inv, inv_pow]
  ring

private theorem principalLaplaceDensity_parts (C : Collar n) (m : ℕ) (s : ℝ)
    {u : P n → ℂ} (hu : ContDiff ℝ 2 u) (p : P n) :
    principalLaplaceDensity C m s u p = realPrincipalLaplaceDensity C m s (fun y => (u y).re) p +
      realPrincipalLaplaceDensity C m s (fun y => (u y).im) p := by
  have hx : ContDiffAt ℝ 2 (fun x => u (x,p.2)) p.1 :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hy : ContDiffAt ℝ 2 (fun y => u (p.1,y)) p.2 :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  simp only [principalLaplaceDensity, realPrincipalLaplaceDensity]
  rw [lapComplex_norm_sq _ hx, lapComplex_norm_sq _ hy]
  ring

private theorem lintegral_ofReal_sum_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} (hi : Integrable g μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (he : ∀ᵐ x ∂μ, h x = f x + g x) :
    (∫⁻ x, ENNReal.ofReal (h x) ∂μ) =
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) + ∫⁻ x, ENNReal.ofReal (g x) ∂μ := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (f x) + ENNReal.ofReal (g x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hf, hg, he] with x hx hy hxy
      rw [hxy, ENNReal.ofReal_add hx hy]
    _ = _ := lintegral_add_right' _ hi.aemeasurable.ennreal_ofReal

/-- The conformal-metric product estimate from the three integrated currents. -/
theorem principal_product_energy : PrincipalProductEnergy n := by
  intro hn K C₀
  obtain ⟨D, _, m₀, hr⟩ := principal_real_energy K hn C₀
  refine ⟨D, m₀, fun m hm s hs C hC hMB u hu huc huS => ?_⟩
  let μ := volume.restrict (C.Ωs m s)
  let ur := fun y => (u y).re
  let ui := fun y => (u y).im
  let GR := fun p => realPrincipalGradientDensity C m s ur p + realPrincipalMassDensity C m s ur p
  let GI := fun p => realPrincipalGradientDensity C m s ui p + realPrincipalMassDensity C m s ui p
  let FR := realPrincipalLaplaceDensity C m s ur
  let FI := realPrincipalLaplaceDensity C m s ui
  have hur : ContDiff ℝ ∞ ur := Complex.reCLM.contDiff.comp hu
  have hui : ContDiff ℝ ∞ ui := Complex.imCLM.contDiff.comp hu
  have hsr : tsupport ur ⊆ tsupport u := tsupport_comp_subset Complex.zero_re u
  have hsi : tsupport ui ⊆ tsupport u := tsupport_comp_subset Complex.zero_im u
  obtain ⟨_, hFR, hGr, hFr, hR⟩ := hr m hm s hs C hC hMB ur hur
    (huc.of_isClosed_subset (isClosed_tsupport _) hsr) (hsr.trans huS)
  obtain ⟨hGI, hFI, hGi, hFi, hI⟩ := hr m hm s hs C hC hMB ui hui
    (huc.of_isClosed_subset (isClosed_tsupport _) hsi) (hsi.trans huS)
  have hG : (∫⁻ p, ENNReal.ofReal (principalEnergyDensity C m s u p) ∂μ) =
      (∫⁻ p, ENNReal.ofReal (GR p) ∂μ) + ∫⁻ p, ENNReal.ofReal (GI p) ∂μ :=
    lintegral_ofReal_sum_ae hGI hGr hGi (ae_of_all _ (principalEnergyDensity_parts C m s u))
  have hF : (∫⁻ p, ENNReal.ofReal (principalLaplaceDensity C m s u p) ∂μ) =
      (∫⁻ p, ENNReal.ofReal (FR p) ∂μ) + ∫⁻ p, ENNReal.ofReal (FI p) ∂μ :=
    lintegral_ofReal_sum_ae hFI hFr hFi
      (ae_of_all _ (principalLaplaceDensity_parts C m s (hu.of_le (by simp))))
  change (∫⁻ p, ENNReal.ofReal (principalEnergyDensity C m s u p) ∂μ) ≤
    ENNReal.ofReal D * ∫⁻ p, ENNReal.ofReal (principalLaplaceDensity C m s u p) ∂μ
  rw [hG, hF, mul_add]
  exact add_le_add hR hI

end LocalCalderon.Thm21.Geom.Energy
