module
public import Proof.LocalCalderon.CollarF2SourceMajorant
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.CollarF2Omega
import Proof.LocalCalderon.ENodeE5Meas
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set MeasureTheory ENNReal LocalCalderon.Thm21

/-- Integrating the source bound gives the manuscript's contribution to the
product energy estimate for both exponent regimes. -/
theorem weighted_source_product_ordered {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ)
    (σ θ : ℝ) (hreg : Regime n σ θ) :
    ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ CF : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ (S : Set (P n)) (Adom : Set (E n)) (F₀ : P n → ℂ) (J a : E n → ℂ),
          MeasurableSet S → MeasurableSet Adom →
          (∀ p ∈ S, p ∈ C.Ωs m s ∧ p.2 ∈ C.Y ∧ p.2 ∈ Adom ∧
            ENNReal.ofReal (2 * C.r m s p.2 / 3) < C.ed p.1 p.2) →
          (∀ᵐ p ∂(volume.restrict S), ‖F₀ p‖ ≤ CF * C.d p.1 p.2 ^ (-σ) * ‖J p.2‖) →
          (∫⁻ p in S, ENNReal.ofReal (C.W₀ m s p * ‖F₀ p‖ ^ 2)) ≤
            ENNReal.ofReal (CF ^ 2 * M) * C.As2 m s θ Adom J a := by
  have hslices : ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ y ∈ C.Y, ∀ T : Set (E n), MeasurableSet T →
          (∀ x ∈ T, (x, y) ∈ C.Ωs m s ∧
            ENNReal.ofReal (2 * C.r m s y / 3) < C.ed x y) →
          (∫⁻ x in T, ENNReal.ofReal (C.W₀ m s (x, y) * C.d x y ^ (-2 * σ))) ≤
            ENNReal.ofReal (M * C.r m s y ^ (θ - n)) := by
    rcases hreg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [zero_sub] using affine_weighted_source_section hn K
    · exact electric_weighted_source_section hn K
  obtain ⟨m₀, M, hM, hslices⟩ := hslices
  refine ⟨m₀, M, hM,
    fun m hm CF s hs C hC S Adom F₀ J a hSm hAm hS hF => ?_⟩
  let f (p : P n) := ENNReal.ofReal (C.W₀ m s p * C.d p.1 p.2 ^ (-2 * σ))
  let j (y : E n) := ENNReal.ofReal (CF ^ 2) * ‖J y‖ₑ ^ 2
  have hpoint : ∀ᵐ p ∂(volume.restrict S),
      ENNReal.ofReal (C.W₀ m s p * ‖F₀ p‖ ^ 2) ≤ j p.2 * f p := by
    filter_upwards [hF] with p hp
    have hd : 0 ≤ C.d p.1 p.2 := ENNReal.toReal_nonneg
    have hw : 0 ≤ C.W₀ m s p := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have he : (C.d p.1 p.2 ^ (-σ)) ^ (2 : ℕ) = C.d p.1 p.2 ^ (-2 * σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
      congr 1
      push_cast
      ring
    have hb : C.W₀ m s p * ‖F₀ p‖ ^ 2 ≤ CF ^ 2 * ‖J p.2‖ ^ 2 *
        (C.W₀ m s p * C.d p.1 p.2 ^ (-2 * σ)) := by
      refine (mul_le_mul_of_nonneg_left hsq hw).trans_eq ?_
      rw [mul_pow, mul_pow, he]
      ring
    calc
      _ ≤ ENNReal.ofReal (CF ^ 2 * ‖J p.2‖ ^ 2 *
          (C.W₀ m s p * C.d p.1 p.2 ^ (-2 * σ))) := ENNReal.ofReal_le_ofReal hb
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ CF ^ 2 * ‖J p.2‖ ^ 2),
          ENNReal.ofReal_mul (by positivity : 0 ≤ CF ^ 2), ENNReal.ofReal_pow (norm_nonneg _)]
        simp only [j, f, ← ofReal_norm]
  refine (lintegral_mono_ae hpoint).trans ?_
  rw [← lintegral_indicator hSm]
  refine (E5.lintegral_swap_le _).trans ?_
  have hscale (y : E n) : j y ≠ ∞ := by
    dsimp [j]
    finiteness
  have hy (y : E n) :
      (∫⁻ x, S.indicator (fun p => j p.2 * f p) (x, y)) ≤
        Adom.indicator (fun y => ENNReal.ofReal (CF ^ 2 * M) *
          (ENNReal.ofReal (C.r m s y ^ (θ - n)) * (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2))) y := by
    let T : Set (E n) := (fun x => (x, y)) ⁻¹' S
    have hTm : MeasurableSet T := (measurable_id.prodMk measurable_const) hSm
    have hrepr : (fun x => S.indicator (fun p => j p.2 * f p) (x, y)) =
        T.indicator (fun x => j y * f (x, y)) := by
      funext x
      by_cases hx : x ∈ T
      · have hxy : (x, y) ∈ S := hx
        simp only [indicator_of_mem hx, indicator_of_mem hxy]
      · have hxy : (x, y) ∉ S := hx
        simp only [indicator_of_notMem hx, indicator_of_notMem hxy]
    rw [hrepr, lintegral_indicator hTm, lintegral_const_mul' _ _ (hscale y)]
    by_cases he : ∃ x ∈ T, True
    · obtain ⟨x, hx, -⟩ := he
      have hxy := hS (x, y) hx
      rw [indicator_of_mem hxy.2.2.1]
      have hb := hslices m hm s hs C hC y hxy.2.1 T hTm
        (fun x hx => ⟨(hS (x, y) hx).1, (hS (x, y) hx).2.2.2⟩)
      refine (mul_le_mul_right hb (j y)).trans ?_
      dsimp [j]
      rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (sq_nonneg CF)]
      calc
        _ = (ENNReal.ofReal (CF ^ 2) * ENNReal.ofReal M) *
            (ENNReal.ofReal (C.r m s y ^ (θ - n)) * ‖J y‖ₑ ^ 2) := by ac_rfl
        _ ≤ _ := by gcongr; exact le_self_add
    · have ht : T = ∅ := eq_empty_iff_forall_notMem.2 (fun x hx => he ⟨x, hx, trivial⟩)
      simp [ht]
  refine (lintegral_mono hy).trans ?_
  rw [lintegral_indicator hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right le_add_self _


theorem weighted_source_product {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ)
    (σ θ CF : ℝ) (hreg : Regime n σ θ) :
    ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ (S : Set (P n)) (Adom : Set (E n)) (F₀ : P n → ℂ) (J a : E n → ℂ),
          MeasurableSet S → MeasurableSet Adom →
          (∀ p ∈ S, p ∈ C.Ωs m s ∧ p.2 ∈ C.Y ∧ p.2 ∈ Adom ∧
            ENNReal.ofReal (2 * C.r m s p.2 / 3) < C.ed p.1 p.2) →
          (∀ᵐ p ∂(volume.restrict S), ‖F₀ p‖ ≤ CF * C.d p.1 p.2 ^ (-σ) * ‖J p.2‖) →
          (∫⁻ p in S, ENNReal.ofReal (C.W₀ m s p * ‖F₀ p‖ ^ 2)) ≤
            ENNReal.ofReal M * C.As2 m s θ Adom J a := by
  obtain ⟨m₀, M, hM, h⟩ := weighted_source_product_ordered hn K σ θ hreg
  exact ⟨m₀, CF ^ 2 * M, by positivity, fun m hm => h m hm CF⟩

/-- The source term of the cutoff kernel is charged to the actual TraceHyp
and As2 inputs. The scalar distance cutoff may be any multiplier of norm at
most one. -/
theorem weighted_cutoff_source_ordered {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ)
    (σ θ : ℝ) (hreg : Regime n σ θ) :
    ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ CF : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ (CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
          (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
          (Adom : Set (E n)) (J a : E n → ℂ) (ζ : P n → ℂ),
          MeasurableSet Adom → tsupport C.χ ⊆ Adom →
          (∀ p, ‖ζ p‖ ≤ 1) → C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
          (∫⁻ p in C.Ωs m s, ENNReal.ofReal
             (C.W₀ m s p * ‖(C.χ p.2 : ℂ) * ζ p * F₀ p‖ ^ 2)) ≤
            ENNReal.ofReal (CF ^ 2 * M) * C.As2 m s θ Adom J a := by
  obtain ⟨m₁, M, hM, hsrc⟩ := weighted_source_product_ordered hn K σ θ hreg
  obtain ⟨m₂, hdom⟩ := cutoff_domains (n := n) K
  obtain ⟨m₃, hopen⟩ := energy_domain_isOpen (n := n) K
  refine ⟨max (max m₁ m₂) m₃, M, hM, fun m hm CF s hs C hC CH Cprep L₁ L₂ H F₀ DH D2H
    Adom J a ζ hAd hχ hζ hTrace => ?_⟩
  have hΩ := (hopen m ((le_max_right _ _).trans hm) s hs C hC).measurableSet
  have hm' := (le_max_left (max m₁ m₂) m₃).trans hm
  let S := C.Ωs m s ∩ Prod.snd ⁻¹' tsupport C.χ
  have hSm : MeasurableSet S := hΩ.inter ((isClosed_tsupport _).measurableSet.preimage measurable_snd)
  have hd := hdom m ((le_max_right _ _).trans hm') s hs C hC
  have hS : S ⊆ C.Tube m s := fun _ hp => hd.2.1 hp.1
  have hF := (ae_mono (Measure.restrict_mono hS le_rfl)) hTrace.2.2.1
  let f (p : P n) := ENNReal.ofReal (C.W₀ m s p * ‖F₀ p‖ ^ 2)
  let g (p : P n) := ENNReal.ofReal (C.W₀ m s p * ‖(C.χ p.2 : ℂ) * ζ p * F₀ p‖ ^ 2)
  have hbound : ∀ p ∈ C.Ωs m s, g p ≤ S.indicator f p := by
    intro p hp
    by_cases hχp : p.2 ∈ tsupport C.χ
    · have hsp : p ∈ S := ⟨hp, hχp⟩
      rw [indicator_of_mem hsp]
      have hnorm : ‖(C.χ p.2 : ℂ) * ζ p * F₀ p‖ ≤ ‖F₀ p‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (C.χ_range _).1]
        calc
          _ ≤ (1 * 1 : ℝ) * ‖F₀ p‖ := by
            gcongr
            exact (C.χ_range _).2
            exact hζ p
          _ = _ := by ring
      have hw : 0 ≤ C.W₀ m s p := Real.rpow_nonneg ENNReal.toReal_nonneg _
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hw)
    · have hpS : p ∉ S := fun h => hχp h.2
      have hzero : C.χ p.2 = 0 := image_eq_zero_of_notMem_tsupport hχp
      simp [g, hzero, hpS]
  calc
    (∫⁻ p in C.Ωs m s, g p) ≤ ∫⁻ p in C.Ωs m s, S.indicator f p :=
      setLIntegral_mono' hΩ hbound
    _ ≤ ∫⁻ p, S.indicator f p := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ := volume) (f := S.indicator f) (subset_univ (C.Ωs m s)))
    _ = ∫⁻ p in S, f p := lintegral_indicator hSm f
    _ ≤ _ := hsrc m ((le_max_left _ _).trans hm') CF s hs C hC S Adom F₀ J a hSm hAd
      (fun _ hp => ⟨hp.1, interior_subset hp.1.1, hχ hp.2, hd.1 _ hp.1⟩) hF

theorem weighted_cutoff_source {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ)
    (σ θ CF : ℝ) (hreg : Regime n σ θ) :
    ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ (CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
          (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
          (Adom : Set (E n)) (J a : E n → ℂ) (ζ : P n → ℂ),
          MeasurableSet Adom → tsupport C.χ ⊆ Adom →
          (∀ p, ‖ζ p‖ ≤ 1) → C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
          (∫⁻ p in C.Ωs m s, ENNReal.ofReal
             (C.W₀ m s p * ‖(C.χ p.2 : ℂ) * ζ p * F₀ p‖ ^ 2)) ≤
            ENNReal.ofReal M * C.As2 m s θ Adom J a := by
  obtain ⟨m₀, M, hM, h⟩ := weighted_cutoff_source_ordered hn K σ θ hreg
  exact ⟨m₀, CF ^ 2 * M, by positivity, fun m hm => h m hm CF⟩

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.weighted_source_product
#print axioms LocalCalderon.Thm21.Geom.Trace.weighted_cutoff_source
#print axioms LocalCalderon.Thm21.Geom.Trace.weighted_cutoff_source_ordered
