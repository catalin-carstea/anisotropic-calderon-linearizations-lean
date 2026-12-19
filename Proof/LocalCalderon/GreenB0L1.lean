module

public import Proof.LocalCalderon.GreenB0Trans
import Mathlib

/-! B0, step 5: the `L¹(K)` bound for `R` on data supported near `K`, by duality with the
pointwise bound for the transpose. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {R : (E n → ℂ) → E n → ℂ} {A : Set (E n)}

/-- The conjugate sign of a complex number. -/
def csgn (z : ℂ) : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)

theorem measurable_csgn : Measurable csgn := by
  unfold csgn; fun_prop

theorem norm_csgn_le (z : ℂ) : ‖csgn z‖ ≤ 1 := by
  unfold csgn
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hz)]

theorem csgn_mul_self (z : ℂ) : csgn z * z = (‖z‖ : ℂ) := by
  unfold csgn
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff h0]
    push_cast; ring

/-- **`L¹` bound** for `R` on data supported in `closure V₂`, measured on `K ⊆ A`. -/
theorem B0Hyp.l1_bound (hn : 2 ≤ n) (H : B0Hyp L U R) (hA : IsCompact A) (hAU : A ⊆ U)
    {Ω₂ V₂ : Opens (E n)} (hΩA : (Ω₂ : Set (E n)) ⊆ A)
    (hV₂c : IsCompact (closure (V₂ : Set (E n)))) (hV₂ : closure (V₂ : Set (E n)) ⊆ Ω₂)
    {K : Set (E n)} (hK : IsCompact K) (hKA : K ⊆ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h : E n → ℂ, MemLp h 2 volume →
      (∀ y, y ∉ closure (V₂ : Set (E n)) → h y = 0) →
      ∫ x in K, ‖R h x‖ ≤ B * ∫ y, ‖h y‖ := by
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have := isFiniteMeasure_restrict_compact hA
  have : Fact (1 ≤ (n : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ n)⟩
  have : Fact (1 ≤ ((n : ℝ≥0) : ℝ≥0∞)) :=
    ⟨by rw [ENNReal.coe_natCast]; exact_mod_cast (by omega : 1 ≤ n)⟩
  have hq2 : (2 : ℝ≥0∞) ≤ n := by exact_mod_cast hn
  have hr : (2 : ℝ≥0) ≤ n := by exact_mod_cast hn
  have hnr : (n : ℝ≥0∞) < 2 * ((n : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_natCast]; exact_mod_cast (show n < 2 * n by omega)
  have hΩU : (Ω₂ : Set (E n)) ⊆ U := hΩA.trans hAU
  have hM : (PU.Lt L).Admissible Ω₂ := admissible_mono (PU.Lt_admissible U.isOpen H.adm) hΩU
  have hS := H.solOp_RT hA hAU hΩA
  have hWr : ∀ f : E n → ℂ, MemLp f (n : ℝ≥0∞) (volume.restrict A) →
      ∀ K' ⊆ (Ω₂ : Set (E n)), IsCompact K' →
        MemLp (A.indicator f) ((n : ℝ≥0) : ℝ≥0∞) (volume.restrict K') := fun f hf K' _ _ => by
    rw [ENNReal.coe_natCast]
    exact ((memLp_indicator_iff_restrict hAm.nullMeasurableSet).2 hf).restrict K'
  obtain ⟨B, hP⟩ := ptBd_of_solOp hn hM hA hS hq2 subset_rfl hr hnr hWr V₂ hV₂c hV₂
  set cA := (eLpNorm (fun _ : E n => (1 : ℂ)) (n : ℝ≥0∞) (volume.restrict A)).toReal with hcA
  refine ⟨B * cA, mul_nonneg hP.B_nonneg ENNReal.toReal_nonneg, fun h hh hh0 => ?_⟩
  have hhA : MemLp h 2 (volume.restrict A) := hh.restrict A
  have hh0A : ∀ y, y ∉ A → h y = 0 := fun y hy => hh0 y (fun h' => hy (hΩA (hV₂ h')))
  have hindh : A.indicator h = h := by
    funext y
    by_cases hy : y ∈ A
    · simp [hy]
    · simp [hy, hh0A y hy]
  have hR := H.memLp_R_ind hA hAU hhA
  rw [hindh] at hR
  set g : E n → ℂ := K.indicator (fun x => csgn (R h x)) with hg
  have hgm : AEStronglyMeasurable g (volume.restrict A) :=
    ((measurable_csgn.comp_aemeasurable hR.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      ).indicator hKm
  have hgb : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ K
    · simp only [hg, indicator_of_mem hx]; exact norm_csgn_le _
    · simp [hg, hx]
  have hg2 : MemLp g 2 (volume.restrict A) :=
    MemLp.of_le (memLp_const (1 : ℂ)) hgm (Eventually.of_forall fun x => by simpa using hgb x)
  have hgn : MemLp g (n : ℝ≥0∞) (volume.restrict A) :=
    MemLp.of_le (memLp_const (1 : ℂ)) hgm (Eventually.of_forall fun x => by simpa using hgb x)
  have hgA : A.indicator g = g := by
    funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · have : x ∉ K := fun h' => hx (hKA h')
      simp [hx, hg, this]
  have e2 : ∫ x in A, g x * R h x = ∫ x in K, (‖R h x‖ : ℂ) := by
    have : (fun x => g x * R h x) = K.indicator (fun x => (‖R h x‖ : ℂ)) := by
      funext x
      by_cases hx : x ∈ K
      · simp only [hg, indicator_of_mem hx]; exact csgn_mul_self _
      · simp [hg, hx]
    rw [this, setIntegral_indicator hKm, inter_eq_right.mpr hKA]
  have e1 : ((∫ x in K, ‖R h x‖ : ℝ) : ℂ) = ∫ x in A, RT H hA hAU (A.indicator g) x * h x := by
    rw [hgA, RT_pair H hA hAU hg2 hhA, hindh, e2, integral_complex_ofReal]
  have hreg := (reg_ind hn hM hA hS hq2 subset_rfl hr hnr hWr hgn).2
  have hbd : ∀ x ∈ closure (V₂ : Set (E n)), ‖prep (RT H hA hAU (A.indicator g)) x‖ ≤ B * cA :=
    fun x hx => by
      have := hP.bd g hgn x hx
      refine this.trans (mul_le_mul_of_nonneg_left ?_ hP.B_nonneg)
      exact ENNReal.toReal_mono (memLp_const (1 : ℂ)).eLpNorm_ne_top
        (eLpNorm_mono hgm fun x => by simpa using hgb x)
  have hpt : ∀ᵐ x ∂(volume.restrict A),
      ‖RT H hA hAU (A.indicator g) x * h x‖ ≤ B * cA * ‖h x‖ := by
    have h1 := (ae_restrict_iff' Ω₂.isOpen.measurableSet).1 hreg
    filter_upwards [ae_restrict_of_ae h1] with x hx
    by_cases hxV : x ∈ closure (V₂ : Set (E n))
    · rw [norm_mul, hx (hV₂ hxV)]
      exact mul_le_mul_of_nonneg_right (hbd x hxV) (norm_nonneg _)
    · simp [hh0 x hxV]
  have hhint : Integrable h (volume.restrict A) := hhA.integrable one_le_two
  calc ∫ x in K, ‖R h x‖ = ‖((∫ x in K, ‖R h x‖ : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    _ = ‖∫ x in A, RT H hA hAU (A.indicator g) x * h x‖ := by rw [e1]
    _ ≤ ∫ x in A, B * cA * ‖h x‖ := norm_integral_le_of_norm_le (hhint.norm.const_mul _) hpt
    _ = B * cA * ∫ x in A, ‖h x‖ := integral_const_mul _ _
    _ = B * cA * ∫ y, ‖h y‖ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hh0A y hy])]

end LocalCalderon.Thm21.GK0
