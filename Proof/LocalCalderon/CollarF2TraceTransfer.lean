module

public import Proof.LocalCalderon.CollarF2TraceMass
public import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.ENodeE1Cut
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CollarD4Jets
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set MeasureTheory ENNReal LocalCalderon.Thm21
open scoped Topology
variable {n : ℕ}

/-- The inner slice trace written as a product integral. -/
theorem trace_mass_eq_product (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {H : P n → ℂ}
    (hH : ∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp H 2 (volume.restrict Q)) :
    let D := {p : P n | p.2 ∈ tsupport C.χ ∧
      ENNReal.ofReal (2 * C.r m s p.2) < C.ed p.1 p.2 ∧
      C.ed p.1 p.2 < ENNReal.ofReal (3 * C.r m s p.2)}
    (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) =
      ∫⁻ p in D, ENNReal.ofReal (C.χ p.2 ^ 2) *
        ENNReal.ofReal ((C.r m s p.2 ^ 2)⁻¹) * ‖H p‖ₑ ^ 2 := by
  let Yχ := tsupport C.χ
  have hYχ : Yχ ⊆ C.Y := C.χ_supp.trans interior_subset
  have hYχc : IsCompact Yχ := C.Y_compact.of_isClosed_subset (isClosed_tsupport _) hYχ
  let Q : Set (P n) := {p | p.2 ∈ Yχ ∧
    ENNReal.ofReal (2 * C.r m s p.2) ≤ C.ed p.1 p.2 ∧
    C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2)}
  let D : Set (P n) := {p | p.2 ∈ Yχ ∧
    ENNReal.ofReal (2 * C.r m s p.2) < C.ed p.1 p.2 ∧
    C.ed p.1 p.2 < ENNReal.ofReal (3 * C.r m s p.2)}
  have hQc : IsCompact Q := E12.e12_band_compact C hsmall hYχc hYχ
  have hQT : Q ⊆ C.Tube m s := by
    rintro p ⟨hy, hlo, hhi⟩
    have hr := BG.Collar_r_pos C (m := m) hs p.2
    have hR := hsmall p.2 (hYχ hy)
    have hltR := hhi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff C.R_pos).2 hR)
    refine ⟨C.χ_supp hy, E12.e12_mem_Ω_of_ed_lt C (hltR.trans ENNReal.ofReal_lt_top), ?_, ?_⟩
    · exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
        ((min_le_right _ _).trans_lt (by linarith))).trans_le hlo
    · exact hltR.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2
        (by linarith [C.R_pos]))
  have hDQ : D ⊆ Q := fun p hp => ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
  have hrQ : ContinuousOn (fun p : P n => C.r m s p.2) Q :=
    (C.enode_r_continuousOn m s).comp continuousOn_snd fun p hp => hYχ hp.1
  have hD : MeasurableSet D := by
    have h₁ : Measurable (fun p : Q => ENNReal.ofReal (2 * C.r m s p.1.2)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hrQ)).domRestrict.measurable
    have h₂ : Measurable (fun p : Q => ENNReal.ofReal (3 * C.r m s p.1.2)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hrQ)).domRestrict.measurable
    have he : Measurable (fun p : Q => C.ed p.1.1 p.1.2) :=
      C.enode_ed_measurable.comp measurable_subtypeVal
    have him := (MeasurableEmbedding.subtypeVal hQc.measurableSet).measurableSet_image.mpr
      ((measurableSet_lt h₁ he).inter (measurableSet_lt he h₂))
    convert him using 1
    ext p
    exact ⟨fun hp => ⟨⟨p, hDQ hp⟩, hp.2, rfl⟩,
      fun ⟨q, hq, heq⟩ => heq ▸ ⟨q.property.1, hq.1, hq.2⟩⟩
  let F (p : P n) := ENNReal.ofReal (C.χ p.2 ^ 2) *
    ENNReal.ofReal ((C.r m s p.2 ^ 2)⁻¹) * ‖H p‖ₑ ^ 2
  let G := D.indicator F
  have hAQ : AEMeasurable F (volume.restrict Q) := by
    have hχ : Measurable (fun p : P n => ENNReal.ofReal (C.χ p.2 ^ 2)) := (ENNReal.continuous_ofReal.comp
      ((C.χ_smooth.continuous.comp continuous_snd).pow 2)).measurable
    have hr := hrQ.aemeasurable (μ := volume) hQc.measurableSet
    exact (hχ.aemeasurable.mul ((hr.pow_const 2).inv.ennreal_ofReal)).mul
      ((hH Q hQT hQc).aestronglyMeasurable.aemeasurable.eNorm.pow_const 2)
  have hG : AEMeasurable G (volume : Measure (P n)) :=
    (aemeasurable_indicator_iff hD).2 (hAQ.mono_measure (Measure.restrict_mono hDQ le_rfl))
  have hSwap := hG.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hfub : (∫⁻ p, G p) = ∫⁻ y, ∫⁻ x, G (x,y) := by
    calc
      _ = ∫⁻ p, (G ∘ Prod.swap) p := (lintegral_prod_swap G).symm
      _ = _ := lintegral_prod _ hSwap
  let B (y : E n) := {x | ENNReal.ofReal (2 * C.r m s y) < C.ed x y ∧
      C.ed x y < ENNReal.ofReal (3 * C.r m s y)}
  have hB (y : E n) : MeasurableSet (B y) := by
    have h := C.enode_ed_measurable.comp (measurable_id.prodMk (measurable_const (a := y)))
    exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)
  change (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) = ∫⁻ p in D, F p
  rw [← lintegral_indicator hD]
  change _ = ∫⁻ p, G p
  rw [hfub, ← lintegral_indicator C.Y_compact.measurableSet]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ Yχ
  · rw [indicator_of_mem (hYχ hy)]
    change ENNReal.ofReal (C.χ y ^ 2) *
      (ENNReal.ofReal ((C.r m s y ^ 2)⁻¹) * ∫⁻ x in B y, ‖H (x,y)‖ₑ ^ 2) = _
    rw [← mul_assoc, ← lintegral_const_mul' _ _ (mul_ne_top ofReal_ne_top ofReal_ne_top),
      ← lintegral_indicator (hB y)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ B y
    · have hp : (x,y) ∈ D := ⟨hy, hx.1, hx.2⟩
      simp [G, F, hp, hx]
    · have hp : (x,y) ∉ D := fun h => hx h.2
      simp [G, F, hp, hx]
  · have hz : C.χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hp (x : E n) : (x,y) ∉ D := fun h => hy h.1
    by_cases hyY : y ∈ C.Y <;> simp [hyY, hz, G, hp]


/-- The product-energy estimate controls the actual trace mass as soon as the
cutoff equals one on the inner annulus. -/
theorem trace_mass_le_productEnergy {n : ℕ} (K : ℕ → ℝ) (hn : 2 ≤ n) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ (V H : P n → ℂ) (DV : P n → P n →L[ℝ] ℂ),
        (∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp H 2 (volume.restrict Q)) →
        (∀ p ∈ E12.e12Bd C m s, V p = (C.χ p.2 : ℂ) * H p) →
        (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
          ENNReal.ofReal (9 / D4Local.cβ) * ∫⁻ p in C.Ωs m s,
            ENNReal.ofReal (C.W₀ m s p * C.β m s p.2 *
              (‖DV p‖ ^ 2 + (C.d p.1 p.2)⁻¹ ^ 2 * ‖V p‖ ^ 2)) := by
  obtain ⟨md, hmd⟩ := cutoff_domains (n := n) K
  obtain ⟨ms, hms⟩ := inner_radius_small (n := n) K
  refine ⟨max 1 (max md ms), fun m hm s hs C hC V H DV hH hV => ?_⟩
  have hm₁ := (le_max_left 1 (max md ms)).trans hm
  have hm' := (le_max_right 1 (max md ms)).trans hm
  have hd := (hmd m ((le_max_left md ms).trans hm') s hs C hC).2.2
  have hsmall := hms m ((le_max_right md ms).trans hm') s hs C hC
  rw [trace_mass_eq_product C hs.1 hsmall hH]
  let D := {p : P n | p.2 ∈ tsupport C.χ ∧
    ENNReal.ofReal (2 * C.r m s p.2) < C.ed p.1 p.2 ∧
    C.ed p.1 p.2 < ENNReal.ofReal (3 * C.r m s p.2)}
  have hdb : D ⊆ E12.e12Bd C m s := fun p hp => ⟨C.χ_supp hp.1, hp.2.1.le, hp.2.2.le⟩
  let G := fun p : P n => ENNReal.ofReal (C.W₀ m s p * C.β m s p.2 *
    (‖DV p‖ ^ 2 + (C.d p.1 p.2)⁻¹ ^ 2 * ‖V p‖ ^ 2))
  let c := ENNReal.ofReal (9 / D4Local.cβ)
  change (∫⁻ p in D, ENNReal.ofReal (C.χ p.2 ^ 2) *
    ENNReal.ofReal ((C.r m s p.2 ^ 2)⁻¹) * ‖H p‖ₑ ^ 2) ≤ c * ∫⁻ p in C.Ωs m s, G p
  have hDmeas : MeasurableSet D := by
    let Yχ := {p : P n | p.2 ∈ tsupport C.χ}
    have hYχ : MeasurableSet Yχ := (isClosed_tsupport C.χ).measurableSet.preimage measurable_snd
    have hr : ContinuousOn (fun p : P n => C.r m s p.2) Yχ :=
      (C.enode_r_continuousOn m s).comp continuousOn_snd (fun _ hp => C.χ_supp.trans interior_subset hp)
    have h₁ : Measurable (fun p : Yχ => ENNReal.ofReal (2 * C.r m s p.1.2)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hr)).domRestrict.measurable
    have h₂ : Measurable (fun p : Yχ => ENNReal.ofReal (3 * C.r m s p.1.2)) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hr)).domRestrict.measurable
    have he : Measurable (fun p : Yχ => C.ed p.1.1 p.1.2) :=
      C.enode_ed_measurable.comp measurable_subtypeVal
    have him := (MeasurableEmbedding.subtypeVal hYχ).measurableSet_image.2
      ((measurableSet_lt h₁ he).inter (measurableSet_lt he h₂))
    convert him using 1
    ext p
    exact ⟨fun hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩, fun ⟨q, h, he⟩ => he ▸ ⟨q.property, h.1, h.2⟩⟩
  calc
    _ ≤ ∫⁻ p in D, c * G p := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hDmeas] with p hp
      have hpΩ := (hd p (hdb hp)).1
      refine (annulus_pointwise_control hm₁ hs hn (hdb hp) hpΩ (hV p (hdb hp))).trans ?_
      apply mul_le_mul le_rfl _ bot_le bot_le
      apply ENNReal.ofReal_le_ofReal
      have hβ : 0 ≤ C.β m s p.2 := (D4Local.beta_pos_Y C hm₁ hs (interior_subset hpΩ.1)).le
      have hW : 0 ≤ C.W₀ m s p := Real.rpow_nonneg (by linarith [hpΩ.2.2.1]) _
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (mul_nonneg hW hβ)
    _ ≤ ∫⁻ p in C.Ωs m s, c * G p := lintegral_mono_set fun p hp => (hd p (hdb hp)).1
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.trace_mass_eq_product

#print axioms LocalCalderon.Thm21.Geom.Trace.trace_mass_le_productEnergy
