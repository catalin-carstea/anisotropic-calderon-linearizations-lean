module

public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.ENodeE1Cut
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set MeasureTheory ENNReal
open LocalCalderon.Thm21
open scoped Topology

variable {n : ℕ}

private theorem lintegral_enorm_sq_lt_top {H : P n → ℂ} {μ : Measure (P n)}
    (hH : MemLp H 2 μ) : (∫⁻ p, ‖H p‖ₑ ^ 2 ∂μ) < ∞ := by
  have heq : (∫⁻ p, ‖H p‖ₑ ^ 2 ∂μ) = eLpNorm H 2 μ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hH.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [heq]
  exact lt_top_iff_ne_top.2 (ENNReal.pow_ne_top hH.eLpNorm_ne_top)

/-- The integral of kernel squares over measurable sections of one compact comparison
region is bounded by the kernel square integral on that region. -/
theorem section_mass_le {H : P n → ℂ} {Q : Set (P n)} (hQ : MeasurableSet Q)
    (hH : MemLp H 2 (volume.restrict Q)) (B : E n → Set (E n))
    (w : E n → ℝ≥0∞) {A : ℝ≥0∞} (hA : A ≠ ∞)
    (hB : ∀ y, MeasurableSet (B y)) (hw : ∀ y, w y ≤ A) (hcover : ∀ y, w y ≠ 0 → ∀ x ∈ B y, (x,y) ∈ Q) :
    (∫⁻ y, w y * ∫⁻ x in B y, ‖H (x,y)‖ₑ ^ 2) ≤
      A * ∫⁻ p in Q, ‖H p‖ₑ ^ 2 := by
  let G : P n → ℝ≥0∞ := Q.indicator (fun p => ‖H p‖ₑ ^ 2)
  have hG : AEMeasurable G (volume : Measure (P n)) :=
    (aemeasurable_indicator_iff hQ).2 (hH.aestronglyMeasurable.aemeasurable.eNorm.pow_const 2)
  have hSwap : AEMeasurable (G ∘ Prod.swap) (volume : Measure (P n)) :=
    hG.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  have hfub : (∫⁻ y, ∫⁻ x, G (x,y)) = ∫⁻ p, G p := by
    change (∫⁻ y, ∫⁻ x, (G ∘ Prod.swap) (y,x)) = _
    rw [← lintegral_prod (G ∘ Prod.swap) hSwap]
    exact lintegral_prod_swap G
  rw [← lintegral_indicator hQ, ← show (∫⁻ p, G p) = _ from rfl, ← hfub, ← lintegral_const_mul' _ _ hA]
  apply lintegral_mono
  intro y
  by_cases hz : w y = 0
  · simp [hz]
  refine mul_le_mul (hw y) ?_ bot_le bot_le
  calc
    _ = ∫⁻ x in B y, G (x,y) := by
      refine setLIntegral_congr_fun (hB y) fun x hx => ?_
      exact (indicator_of_mem (hcover y hz x hx) (fun p => ‖H p‖ₑ ^ 2)).symm
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl


/-- With the inner annulus inside the normal radius, local square integrability in the
tube makes the weighted trace finite at each positive parameter. -/
theorem trace_mass_lt_top (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {H : P n → ℂ}
    (hH : ∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp H 2 (volume.restrict Q)) :
    (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) < ∞ := by
  let Yχ := tsupport C.χ
  have hYχ : Yχ ⊆ C.Y := C.χ_supp.trans interior_subset
  have hYχc : IsCompact Yχ := C.Y_compact.of_isClosed_subset (isClosed_tsupport _) hYχ
  let Q : Set (P n) := {p | p.2 ∈ Yχ ∧ ENNReal.ofReal (2 * C.r m s p.2) ≤ C.ed p.1 p.2 ∧
      C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2)}
  have hQc : IsCompact Q := E12.e12_band_compact C hsmall hYχc hYχ
  have hQT : Q ⊆ C.Tube m s := by
    rintro p ⟨hy, hlo, hhi⟩
    have hr := CutReg.r_pos' C (m := m) hs p.2
    have hR := hsmall p.2 (hYχ hy)
    have hltR := hhi.trans_lt ((ENNReal.ofReal_lt_ofReal_iff C.R_pos).2 hR)
    refine ⟨C.χ_supp hy, E12.e12_mem_Ω_of_ed_lt C (hltR.trans ENNReal.ofReal_lt_top), ?_, ?_⟩
    · exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
        ((min_le_right _ _).trans_lt (by linarith))).trans_le hlo
    · exact hltR.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2
        (by linarith [C.R_pos]))
  let B (y : E n) := {x | ENNReal.ofReal (2 * C.r m s y) < C.ed x y ∧
      C.ed x y < ENNReal.ofReal (3 * C.r m s y)}
  let w (y : E n) : ℝ≥0∞ :=
    C.Y.indicator (fun y => ENNReal.ofReal (C.χ y ^ 2) *
      ENNReal.ofReal ((C.r m s y ^ 2)⁻¹)) y
  have hB (y : E n) : MeasurableSet (B y) := by
    have hd := C.enode_ed_measurable.comp
      (measurable_id.prodMk (measurable_const (a := y)))
    exact (measurableSet_lt measurable_const hd).inter (measurableSet_lt hd measurable_const)
  have hcover (y : E n) (hw : w y ≠ 0) (x : E n) (hx : x ∈ B y) : (x,y) ∈ Q := by
    have hy : y ∈ Yχ := by
      by_contra h
      have hc : C.χ y = 0 := image_eq_zero_of_notMem_tsupport h
      exact hw (by simp [w, hc])
    exact ⟨hy, hx.1.le, hx.2.le⟩
  have hrewrite : (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) =
      (∫⁻ y, w y * ∫⁻ x in B y, ‖H (x,y)‖ₑ ^ 2) := by
    rw [← lintegral_indicator C.Y_compact.measurableSet]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ C.Y <;> simp [hy, w, B, Collar.M2, mul_assoc]
  rw [hrewrite]
  by_cases hne : Yχ.Nonempty
  · obtain ⟨y₀, hy₀, hymin⟩ := hYχc.exists_isMinOn hne
      ((C.enode_r_continuousOn m s).mono hYχ)
    have hp0 := CutReg.r_pos' C (m := m) hs y₀
    let A := ENNReal.ofReal ((C.r m s y₀ ^ 2)⁻¹)
    have hA : A ≠ ∞ := ENNReal.ofReal_ne_top
    have hw (y : E n) : w y ≤ A := by
      by_cases hyχ : y ∈ Yχ
      · have hymin' : C.r m s y₀ ≤ C.r m s y := hymin hyχ
        have hr := CutReg.r_pos' C (m := m) hs y
        have hc := C.χ_range y
        rw [show w y = ENNReal.ofReal (C.χ y ^ 2) *
          ENNReal.ofReal ((C.r m s y ^ 2)⁻¹) by simp [w, hYχ hyχ]]
        have hb1 : ENNReal.ofReal (C.χ y ^ 2) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [hc.1, hc.2])
        have hb2 : ENNReal.ofReal ((C.r m s y ^ 2)⁻¹) ≤ A :=
          ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (by gcongr))
        simpa using mul_le_mul hb1 hb2 bot_le bot_le
      · by_cases hy : y ∈ C.Y <;> simp [w, hy, image_eq_zero_of_notMem_tsupport hyχ]
    have hH' := hH Q hQT hQc
    exact (section_mass_le hQc.measurableSet hH' B w hA hB hw hcover).trans_lt
      (ENNReal.mul_lt_top hA.lt_top (lintegral_enorm_sq_lt_top hH'))
  · have hw (y : E n) : w y = 0 := by
      have hh : y ∉ Yχ := fun hy => hne ⟨y, hy⟩
      simp [w, image_eq_zero_of_notMem_tsupport hh]
    simp [hw]


/-- A common compact region for the large-radius inner annuli. It lies in a
single positive-parameter tube. -/
theorem large_radius_compact (C : Collar n) (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsmall : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y, 3 * C.r m s y < C.R) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ Q : Set (P n), IsCompact Q ∧ Q ⊆ C.Tube m u ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ p : P n, p.2 ∈ tsupport C.χ → ρ ≤ C.r m s p.2 →
        ENNReal.ofReal (2 * C.r m s p.2) < C.ed p.1 p.2 →
        C.ed p.1 p.2 < ENNReal.ofReal (3 * C.r m s p.2) → p ∈ Q := by
  obtain ⟨u, hu, hgap⟩ := exists_radius_near_limit C m hρ
  obtain ⟨Kc, hKc, hKΩ, hfar⟩ := E12.e12_far C
  let Yχ := tsupport C.χ
  have hYχ : Yχ ⊆ C.Y := C.χ_supp.trans interior_subset
  have hYχc : IsCompact Yχ := C.Y_compact.of_isClosed_subset (isClosed_tsupport _) hYχ
  let Q : Set (P n) := {p | p.2 ∈ Yχ ∧
    ENNReal.ofReal (2 * max ρ (C.r m 0 p.2)) ≤ C.ed p.1 p.2 ∧
    C.ed p.1 p.2 ≤ ENNReal.ofReal C.R}
  let S : Set (P n) := Kc ×ˢ Yχ
  have hR : ENNReal.ofReal C.R < ENNReal.ofReal (2 * C.R) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2 (by linarith [C.R_pos])
  have hsub : Q ⊆ S := by
    rintro p ⟨hy, -, hhi⟩
    exact ⟨hfar p.2 (hYχ hy) p.1 (hhi.trans_lt hR), hy⟩
  have hd : ContinuousOn (fun p : P n => C.ed p.1 p.2) S := fun p hp =>
    (C.enode_ed_continuousAt (hKΩ hp.1) (C.Y_sub_Ω (hYχ hp.2))).continuousWithinAt
  have hl : ContinuousOn (fun p : P n => ENNReal.ofReal (2 * max ρ (C.r m 0 p.2))) S := by
    have hr : ContinuousOn (fun p : P n => C.r m 0 p.2) S :=
      (C.enode_r_continuousOn m 0).comp continuousOn_snd (fun p hp => hYχ hp.2)
    exact ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ((continuousOn_const : ContinuousOn (fun _ : P n => ρ) S).sup hr))
  have hSc : IsCompact S := hKc.prod hYχc
  have hQc : IsCompact Q := by
    apply hSc.of_isClosed_subset _ hsub
    let T : Set (ℝ≥0∞ × ℝ≥0∞) := {p | p.1 ≤ p.2 ∧ p.2 ≤ ENNReal.ofReal C.R}
    have hT : IsClosed T :=
      (isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const)
    have hcl := (hl.prodMk hd).preimage_isClosed_of_isClosed hSc.isClosed hT
    convert hcl using 1
    ext p
    exact ⟨fun hp => ⟨hsub hp, hp.2.1, hp.2.2⟩,
      fun hp => ⟨hp.1.2, hp.2.1, hp.2.2⟩⟩
  refine ⟨u, hu, Q, hQc, ?_, ?_⟩
  · rintro p ⟨hy, hlo, hhi⟩
    have hqp : p ∈ Q := ⟨hy, hlo, hhi⟩
    refine ⟨C.χ_supp hy, hKΩ (hsub hqp).1, ?_, hhi.trans_lt hR⟩
    have hp : 0 < max ρ (C.r m 0 p.2) := hρ.trans_le (le_max_left _ _)
    have hru := hgap p.2 (hYχ hy)
    have h1 := le_max_left ρ (C.r m 0 p.2)
    have h2 := le_max_right ρ (C.r m 0 p.2)
    apply lt_of_lt_of_le _ hlo
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
    have hm := min_le_right (C.dstar m) (2 * C.r m u p.2 / 3)
    linarith only [hp, hru, h1, h2, hm]
  · intro s hs p hy hρr hlo hhi
    refine ⟨hy, ?_, hhi.le.trans (ENNReal.ofReal_le_ofReal (hsmall s hs p.2 (hYχ hy)).le)⟩
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (max_le hρr (limiting_radius_le C m hs.1 p.2)) (by norm_num))).trans hlo.le


/-- Uniform (L^2) trace bound on the large-radius centers, for one fixed kernel. -/
theorem large_radius_trace_bound (C : Collar n) (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsmall : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {H : P n → ℂ}
    (hH : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ⊆ C.Tube m s,
      IsCompact Q → MemLp H 2 (volume.restrict Q)) :
    ∃ T : ℝ≥0∞, T ≠ ∞ ∧ ∀ s ∈ Ioc (0 : ℝ) 1,
      (∫⁻ y in {y ∈ C.Y | ρ ≤ C.r m s y}, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤ T := by
  obtain ⟨u, hu, Q, hQc, hQT, hcover⟩ := large_radius_compact C m hρ hsmall
  have hHQ := hH u hu Q hQT hQc
  let A := ENNReal.ofReal ((ρ ^ 2)⁻¹)
  have hA : A ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨A * ∫⁻ p in Q, ‖H p‖ₑ ^ 2,
    (ENNReal.mul_lt_top hA.lt_top (lintegral_enorm_sq_lt_top hHQ)).ne, fun s hs => ?_⟩
  let D := {y ∈ C.Y | ρ ≤ C.r m s y}
  have hD : MeasurableSet D :=
    ((C.enode_r_continuousOn m s).preimage_isClosed_of_isClosed C.Y_compact.isClosed
      isClosed_Ici).measurableSet
  let B (y : E n) := {x | ENNReal.ofReal (2 * C.r m s y) < C.ed x y ∧
      C.ed x y < ENNReal.ofReal (3 * C.r m s y)}
  let w (y : E n) : ℝ≥0∞ := D.indicator (fun y => ENNReal.ofReal (C.χ y ^ 2) *
      ENNReal.ofReal ((C.r m s y ^ 2)⁻¹)) y
  have hB (y : E n) : MeasurableSet (B y) := by
    have h := C.enode_ed_measurable.comp (measurable_id.prodMk (measurable_const (a := y)))
    exact (measurableSet_lt measurable_const h).inter (measurableSet_lt h measurable_const)
  have hw (y : E n) : w y ≤ A := by
    by_cases hy : y ∈ D
    · have hχ := C.χ_range y
      have hb1 : ENNReal.ofReal (C.χ y ^ 2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hχ.1, hχ.2])
      have hrr : ρ ≤ C.r m s y := hy.2
      have hb2 : ENNReal.ofReal ((C.r m s y ^ 2)⁻¹) ≤ A :=
        ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) (by gcongr))
      simpa [w, hy] using mul_le_mul hb1 hb2 bot_le bot_le
    · simp [w, hy]
  have hcover' (y : E n) (hy : w y ≠ 0) (x : E n) (hx : x ∈ B y) : (x,y) ∈ Q := by
    have hyD : y ∈ D := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    have hyχ : y ∈ tsupport C.χ := by
      by_contra h
      exact hy (by simp [w, hyD, image_eq_zero_of_notMem_tsupport h])
    exact hcover s hs (x,y) hyχ hyD.2 hx.1 hx.2
  change (∫⁻ y in D, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤ _
  rw [← lintegral_indicator hD]
  have hrw (y : E n) : D.indicator (fun y => ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) y =
      w y * ∫⁻ x in B y, ‖H (x,y)‖ₑ ^ 2 := by
    by_cases hy : y ∈ D <;> simp [hy, w, B, Collar.M2, mul_assoc]
  simp_rw [hrw]
  exact section_mass_le hQc.measurableSet hHQ B w hA hB hw hcover'

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.section_mass_le
#print axioms LocalCalderon.Thm21.Geom.Trace.trace_mass_lt_top

#print axioms LocalCalderon.Thm21.Geom.Trace.large_radius_compact

#print axioms LocalCalderon.Thm21.Geom.Trace.large_radius_trace_bound
