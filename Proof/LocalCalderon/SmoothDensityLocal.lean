module

public import Proof.LocalCalderon.H10Density
public import Proof.LocalCalderon.SmoothDensityChart
public import Proof.LocalCalderon.SmoothDensityApprox
import Mathlib

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.SmoothDens
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)

/-- The chart pullback of a function on the model space, extended by zero. -/
def pull (p : M) (φ : E (m + 1) → ℂ) : M → ℂ :=
  (extChartAt J p).source.indicator fun x => φ (extChartAt J p x)

theorem pull_apply_of_mem (p : M) (φ : E (m + 1) → ℂ) {x : M} (hx : x ∈ (extChartAt J p).source) :
    pull p φ x = φ (extChartAt J p x) := Set.indicator_of_mem hx _

theorem pull_eq_zero (p : M) {φ : E (m + 1) → ℂ}
    {x : M} (hx : x ∉ (extChartAt J p).symm '' tsupport φ) : pull p φ x = 0 := by
  by_cases hxs : x ∈ (extChartAt J p).source
  · rw [pull_apply_of_mem p φ hxs]
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx ⟨_, h, (extChartAt J p).left_inv hxs⟩
  · exact Set.indicator_of_notMem hxs _

variable [T2Space M]

theorem isCompact_symm_image (p : M) {φ : E (m + 1) → ℂ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (extChartAt J p).target) :
    IsCompact ((extChartAt J p).symm '' tsupport φ) :=
  hc.isCompact.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hs)

theorem contMDiff_pull (p : M) {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (extChartAt J p).target) : ContMDiff J 𝓘(ℝ, ℂ) ∞ (pull p φ) := by
  intro x
  by_cases hx : x ∈ (extChartAt J p).source
  · have hev : pull p φ =ᶠ[𝓝 x] fun y => φ (extChartAt J p y) :=
      Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source (I := J) p).mem_nhds hx)
        fun y hy => pull_apply_of_mem p φ hy
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContMDiffAt J 𝓘(ℝ, E (m + 1)) ∞ (extChartAt J p) x :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := J)])
    exact (hφ.contMDiff.contMDiffAt).comp x h1
  · have hC := (isCompact_symm_image p hc hs).isClosed
    have hxC : x ∉ (extChartAt J p).symm '' tsupport φ := fun h => by
      obtain ⟨y, hy, rfl⟩ := h
      exact hx ((extChartAt J p).map_target (hs hy))
    have hev : pull p φ =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_of_mem (hC.isOpen_compl.mem_nhds hxC) fun y hy => pull_eq_zero p hy
    exact contMDiffAt_const.congr_of_eventuallyEq hev

theorem pull_eq_zero_boundary (p : M) {φ : E (m + 1) → ℂ}
    (hpos : ∀ y ∈ tsupport φ, 0 < y 0) {x : M} (hx : x ∈ (J).boundary M) : pull p φ x = 0 := by
  by_cases hxs : x ∈ (extChartAt J p).source
  · rw [pull_apply_of_mem p φ hxs]
    by_contra hne
    have hpos' : 0 < (extChartAt J p x) 0 := hpos _ (subset_tsupport _ hne)
    rw [← ModelWithCorners.compl_interior] at hx
    apply hx
    have hxs' : x ∈ (chartAt (EuclideanHalfSpace (m + 1)) p).source := by
      rw [← extChartAt_source (I := J)]; exact hxs
    refine (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := J) (n := ∞) (by simp)
      (chart_mem_atlas _ p) hxs').2 ?_
    show extChartAt J p x ∈ interior (extChartAt J p).target
    obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
    have hz := (extChartAt J p).map_source hxs
    rw [hOT] at hz ⊢
    rw [interior_inter_range hO]
    exact ⟨hz.1, hpos'⟩
  · exact Set.indicator_of_notMem hxs _

theorem dform_pull_fr (p : M) {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {x : M} (hx : x ∈ (extChartAt J p).source) (j : Fin (m + 1)) :
    dform (n := m + 1) (pull p φ) x (fr p x j) = fderiv ℝ φ (extChartAt J p x) (axis j) := by
  have hz := (extChartAt J p).map_source hx
  rw [dform_fr_eq_dhk _ p hx, dhk_eq_fderivWithin _ p hz]
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have hev : (pull p φ ∘ (extChartAt J p).symm) =ᶠ[𝓝[range J] (extChartAt J p x)] φ := by
    have hzO : extChartAt J p x ∈ O := by rw [hOT] at hz; exact hz.1
    filter_upwards [inter_range_mem_nhdsWithin hO hzO] with y hy
    have hyT : y ∈ (extChartAt J p).target := by rw [hOT]; exact hy
    simp only [Function.comp_apply]
    rw [pull_apply_of_mem p φ ((extChartAt J p).map_target hyT), (extChartAt J p).right_inv hyT]
  have hzR : extChartAt J p x ∈ range J := extChartAt_target_subset_range p hz
  rw [hev.fderivWithin_eq (by
    simp only [Function.comp_apply]
    rw [pull_apply_of_mem p φ ((extChartAt J p).map_target hz), (extChartAt J p).right_inv hz])]
  rw [((hφ.differentiable (by simp)) _).fderivWithin ((𝓡∂ (m + 1)).uniqueDiffOn _ hzR)]

theorem dform_pull_eq_zero (p : M) {φ : E (m + 1) → ℂ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (extChartAt J p).target) {x : M}
    (hx : x ∉ (extChartAt J p).symm '' tsupport φ) : dform (n := m + 1) (pull p φ) x = 0 := by
  have hC := (isCompact_symm_image p hc hs).isClosed
  have hev : pull p φ =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
    Filter.eventuallyEq_of_mem (hC.isOpen_compl.mem_nhds hx) fun y hy => pull_eq_zero p hy
  show mfderiv J 𝓘(ℝ, ℂ) (pull p φ) x = 0
  rw [Filter.EventuallyEq.mfderiv_eq (I := J) (I' := 𝓘(ℝ, ℂ)) (M := M) (M' := ℂ) hev]
  have h0 : mfderiv J 𝓘(ℝ, ℂ) (fun _ : M => (0 : ℂ)) x = 0 := mfderiv_const
  rw [h0]
  simp

section Measure

variable [MeasurableSpace M] [BorelSpace M]

theorem lintegral_chart_upper {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (p : M) {K : Set (E (m + 1))} (hK : IsCompact K) (hKT : K ⊆ (extChartAt J p).target) {Λ : ℝ}
    (hΛ : ∀ y ∈ K, Real.sqrt (coeff g p y).det ≤ Λ) {H : E (m + 1) → ℝ≥0∞}
    (hH : AEMeasurable H volume) :
    AEMeasurable (((extChartAt J p).symm '' K).indicator
      (fun x => H (extChartAt J p x))) μ ∧
    ∫⁻ x, ((extChartAt J p).symm '' K).indicator (fun x => H (extChartAt J p x)) x ∂μ ≤
      ENNReal.ofReal Λ * ∫⁻ y in K, H y := by
  set e := extChartAt J p with he
  have hKm : MeasurableSet K := hK.measurableSet
  have hSeq : e.symm '' K = e.source ∩ e ⁻¹' K := e.symm_image_eq_source_inter_preimage hKT
  have hS : MeasurableSet (e.symm '' K) :=
    (hK.image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hKT)).isClosed.measurableSet
  have hSrc : MeasurableSet e.source := measurableSet_extChartAt_source p
  have hmap : (μ.restrict (e.symm '' K)).map e =
      (volume.restrict K).withDensity (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det)) := by
    rw [hSeq]
    have h1 := hμ p
    have h2 : ((μ.restrict e.source).map e).restrict K =
        (μ.restrict (e ⁻¹' K ∩ e.source)).map e := by
      rw [Measure.restrict_map_of_aemeasurable
        ((continuousOn_extChartAt (I := J) p).aemeasurable hSrc) hKm,
        Measure.restrict_restrict' hSrc]
    have h1' : (μ.restrict e.source).map e =
        (volume.restrict e.target).withDensity
          (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det)) := h1
    rw [h1', restrict_withDensity hKm, Measure.restrict_restrict hKm,
      inter_eq_left.mpr hKT] at h2
    rw [inter_comm]; exact h2.symm
  have hae : AEMeasurable e (μ.restrict (e.symm '' K)) := by
    rw [hSeq]
    exact ((continuousOn_extChartAt (I := J) p).aemeasurable hSrc).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  have hd : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det))
      (volume.restrict K) :=
    (chartMeasure_aemeasurable g p).mono_measure (Measure.restrict_mono hKT le_rfl)
  have hac : (volume.restrict K).withDensity
      (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det)) ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hHmap : AEMeasurable H ((μ.restrict (e.symm '' K)).map e) := by
    rw [hmap]; exact hH.mono_ac hac
  refine ⟨?_, ?_⟩
  · rw [aemeasurable_indicator_iff hS]
    exact hHmap.comp_aemeasurable hae
  · rw [lintegral_indicator hS]
    calc ∫⁻ x in e.symm '' K, H (e x) ∂μ
        = ∫⁻ y, H y ∂((μ.restrict (e.symm '' K)).map e) :=
          (lintegral_map' hHmap hae).symm
      _ = ∫⁻ y, H y ∂((volume.restrict K).withDensity
            (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det))) := by rw [hmap]
      _ = ∫⁻ y in K, ENNReal.ofReal (Real.sqrt (coeff g p y).det) * H y :=
          lintegral_withDensity_eq_lintegral_mul₀ hd hH.restrict
      _ ≤ ∫⁻ y in K, ENNReal.ofReal Λ * H y :=
          setLIntegral_mono' hKm fun y hy =>
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (hΛ y hy)) _
      _ = ENNReal.ofReal Λ * ∫⁻ y in K, H y :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Measure

theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem lintegral_energy_chart {k : ℕ} {C : ℝ} (hC : 0 ≤ C) {a : E k → ℂ} {b : Fin k → E k → ℂ}
    (ha : AEStronglyMeasurable a volume) (hb : ∀ i, AEStronglyMeasurable (b i) volume) :
    ∫⁻ y, ENNReal.ofReal (C * (‖a y‖ ^ 2 + ∑ i, ‖b i y‖ ^ 2)) ≤
      ENNReal.ofReal C * (eLpNorm a 2 volume ^ 2 + ∑ i, eLpNorm (b i) 2 volume ^ 2) := by
  have pt : ∀ y, ENNReal.ofReal (C * (‖a y‖ ^ 2 + ∑ i, ‖b i y‖ ^ 2)) =
      ENNReal.ofReal C * (‖a y‖ₑ ^ 2 + ∑ i, ‖b i y‖ₑ ^ 2) := fun y => by
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => sq_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [pt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul' le_rfl ?_
  rw [lintegral_add_left' (ha.eNorm.pow_const 2), lintegral_finsetSum' _
    fun i _ => (hb i).eNorm.pow_const 2, eLpNorm_two_sq ha]
  simp_rw [eLpNorm_two_sq (hb _)]
  exact le_rfl

/-- Pointwise comparison of the manifold energy density of `pull φ - χ u` with the chart
quantities, at a point of the chart target. -/
theorem energy_pt_in (g : Metric (m + 1) M) (p : M) {χ : M → ℝ}
    (u : M → ℂ) (Du : Form (m + 1) M) {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {y : E (m + 1)} (hy : y ∈ (extChartAt J p).target) {Λ : ℝ}
    (hΛ : ∀ i j, |(coeff g p y)⁻¹ i j| ≤ Λ) :
    ‖pull p φ ((extChartAt J p).symm y) - (χ ((extChartAt J p).symm y) : ℂ) *
        u ((extChartAt J p).symm y)‖ ^ 2 +
      formNormSq g (fun x => dform (n := m + 1) (pull p φ) x -
        ((χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x))
        ((extChartAt J p).symm y) ≤
    (1 + ((m + 1 : ℕ) : ℝ) * Λ) *
      (‖φ y - (χ ((extChartAt J p).symm y) : ℂ) * u ((extChartAt J p).symm y)‖ ^ 2 +
        ∑ j : Fin (m + 1), ‖fderiv ℝ φ y (axis j) -
          ((χ ((extChartAt J p).symm y) : ℂ) * Du ((extChartAt J p).symm y) (frame p y j) +
            dpart j (fun z => (χ ((extChartAt J p).symm z) : ℂ)) y *
              u ((extChartAt J p).symm y))‖ ^ 2) := by
  set e := extChartAt J p with he
  set x := e.symm y with hxdef
  have hx : x ∈ e.source := e.map_target hy
  have hex : e x = y := e.right_inv hy
  have hΛ' : ∀ i j, |(coeff g p (e x))⁻¹ i j| ≤ Λ := by rw [hex]; exact hΛ
  set α : TangentSpace J x →L[ℝ] ℂ := dform (n := m + 1) (pull p φ) x -
    ((χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x) with hα
  have hfns := fns_le g p hx hΛ' α
  have hαj : ∀ j, α (fr p x j) = fderiv ℝ φ y (axis j) -
      ((χ x : ℂ) * Du x (frame p y j) + dpart j (fun z => (χ (e.symm z) : ℂ)) y * u x) := by
    intro j
    have h1 : fr p x j = frame p y j := by
      show frame p (e x) j = frame p y j
      rw [hex]
    have h2 := dform_pull_fr p hφ hx j
    have h3 := dform_fr_eq_dhk (fun x => (χ x : ℂ)) p hx j
    have h4 := dhk_eq_fderivWithin (fun x => (χ x : ℂ)) p hy j
    rw [hex] at h2 h3
    have e1 : ∀ (A B : TangentSpace J x →L[ℝ] ℂ) (w : TangentSpace J x), (A - B) w = A w - B w :=
      fun _ _ _ => rfl
    have e2 : ∀ (A B : TangentSpace J x →L[ℝ] ℂ) (w : TangentSpace J x), (A + B) w = A w + B w :=
      fun _ _ _ => rfl
    have e3 : ∀ (c : ℂ) (A : TangentSpace J x →L[ℝ] ℂ) (w : TangentSpace J x), (c • A) w = c * A w :=
      fun _ _ _ => rfl
    rw [h1] at h2 h3
    rw [hα, e1, e2, e3, e3, h1, h2, h3, h4]
    unfold dpart
    simp only [Function.comp_def]
    ring
  have hα0 : ‖pull p φ x - (χ x : ℂ) * u x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (pull p φ) x -
        ((χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x)) x =
      ‖pull p φ x - (χ x : ℂ) * u x‖ ^ 2 + fns g x α := rfl
  rw [hα0]
  have hpull : pull p φ x = φ y := by rw [pull_apply_of_mem p φ hx, hex]
  rw [hpull]
  have hsum : ∑ j : Fin (m + 1), ‖α (fr p x j)‖ ^ 2 = ∑ j : Fin (m + 1), ‖fderiv ℝ φ y (axis j) -
      ((χ x : ℂ) * Du x (frame p y j) + dpart j (fun z => (χ (e.symm z) : ℂ)) y * u x)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hαj j]
  rw [hsum] at hfns
  have h0 : 0 ≤ ‖φ y - (χ x : ℂ) * u x‖ ^ 2 := sq_nonneg _
  have hS : 0 ≤ ∑ j : Fin (m + 1), ‖fderiv ℝ φ y (axis j) -
      ((χ x : ℂ) * Du x (frame p y j) + dpart j (fun z => (χ (e.symm z) : ℂ)) y * u x)‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛ 0 0)
  nlinarith [hfns, mul_nonneg (mul_nonneg (Nat.cast_nonneg (m + 1)) hΛ0) h0, hS]

theorem dform_eq_zero_of_notMem_tsupport {χ : M → ℝ} {x : M} (hx : x ∉ tsupport χ) :
    dform (n := m + 1) (fun x => (χ x : ℂ)) x = 0 := by
  have hev : (fun x => (χ x : ℂ)) =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
    Filter.eventuallyEq_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hx) fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]
  show mfderiv J 𝓘(ℝ, ℂ) (fun x => (χ x : ℂ)) x = 0
  rw [Filter.EventuallyEq.mfderiv_eq (I := J) (I' := 𝓘(ℝ, ℂ)) (M := M) (M' := ℂ) hev]
  have h0 : mfderiv J 𝓘(ℝ, ℂ) (fun _ : M => (0 : ℂ)) x = 0 := mfderiv_const
  rw [h0]
  simp

/-- Away from the supports, the energy density of `pull φ - χ u` vanishes. -/
theorem energy_pt_out (g : Metric (m + 1) M) (p : M) {χ : M → ℝ}
    (u : M → ℂ) (Du : Form (m + 1) M) {φ : E (m + 1) → ℂ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (extChartAt J p).target) {x : M}
    (hxφ : x ∉ (extChartAt J p).symm '' tsupport φ) (hxχ : x ∉ tsupport χ) :
    ‖pull p φ x - (χ x : ℂ) * u x‖ ^ 2 +
      formNormSq g (fun x => dform (n := m + 1) (pull p φ) x -
        ((χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x)) x = 0 := by
  have h1 := pull_eq_zero p hxφ
  have h2 := dform_pull_eq_zero (m := m) p hc hs hxφ
  have h3 := dform_eq_zero_of_notMem_tsupport (m := m) (χ := χ) hxχ
  have h4 : χ x = 0 := image_eq_zero_of_notMem_tsupport hxχ
  have h5 : dform (n := m + 1) (pull p φ) x -
        ((χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x) = 0 := by
    ext w
    simp [h2, h3, h4]
  rw [formNormSq_eq_fns]
  rw [h5, h1, h4]
  have e : ∀ k : Fin (m + 1), (0 : TangentSpace J x →L[ℝ] ℂ) (axis k) = 0 := fun k => rfl
  have hsum : fns g x (0 : TangentSpace J x →L[ℝ] ℂ) = 0 := by
    unfold fns
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [e i, e j]
    simp
  rw [hsum]
  simp

section Local

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- A datum `(P, DP)` is approximable by smooth functions vanishing on the boundary, with a
measurable majorant of the energy density whose integrals tend to zero. -/
def Approx (g : Metric (m + 1) M) (μ : Measure M) (P : M → ℂ) (DP : Form (m + 1) M) : Prop :=
  ∃ v : ℕ → M → ℂ, (∀ k, ContMDiff J 𝓘(ℝ, ℂ) ∞ (v k) ∧ EqOn (v k) 0 ((J).boundary M)) ∧
    ∃ H : ℕ → M → ℝ≥0∞, (∀ k, AEMeasurable (H k) μ) ∧
      (∀ k x, ENNReal.ofReal (‖v k x - P x‖ ^ 2 +
        formNormSq g (fun x => dform (n := m + 1) (v k) x - DP x) x) ≤ H k x) ∧
      Tendsto (fun k => ∫⁻ x, H k x ∂μ) atTop (𝓝 0)

theorem approx_piece {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (hu : H1Zero u Du) (p : M)
    {χ : M → ℝ} (hχ : ContMDiff J 𝓘(ℝ, ℝ) ∞ χ) (hχs : tsupport χ ⊆ (extChartAt J p).source) :
    Approx g μ (fun x => (χ x : ℂ) * u x)
      (fun x => (χ x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (χ x : ℂ)) x) := by
  set e := extChartAt J p with he
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  obtain ⟨hwL, hd, hz⟩ := hu p
  set w : E (m + 1) → ℂ := fun y => u (e.symm y) with hw
  set d : Fin (m + 1) → E (m + 1) → ℂ := fun i y => Du (e.symm y) (frame p y i) with hdd
  have hwL' : LocalL2 (O ∩ range J) w := by rw [← hOT]; exact hwL
  have hdL : ∀ i, LocalL2 (O ∩ range J) (d i) := fun i => by rw [← hOT]; exact (hd i).1
  have hby : ∀ i, ByParts (O ∩ range J) i w (d i) := by
    intro i
    rw [← hOT]
    by_cases hi : i = 0
    · subst hi; exact hz
    · exact byParts_tangential ⟨O, hO, hOT⟩ hi hwL ((hd i).1) (hd i).2
  have hχC : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun x => (χ x : ℂ)) :=
    (Complex.ofRealCLM.contDiff.contMDiff).comp hχ
  set ρ : E (m + 1) → ℂ := fun y => ((χ (e.symm y) : ℝ) : ℂ) with hρdef
  have hρ : ContDiffOn ℝ ∞ ρ (O ∩ range J) := by
    rw [← hOT]; exact contDiffOn_comp_symm hχC p
  have hKc : IsCompact (tsupport χ) := (isClosed_tsupport χ).isCompact
  set K : Set (E (m + 1)) := e '' tsupport χ with hKdef
  have hKcomp : IsCompact K := hKc.image_of_continuousOn ((continuousOn_extChartAt p).mono hχs)
  have hKT : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hχs hx)
  have hKT' : K ⊆ O ∩ range J := by rw [← hOT]; exact hKT
  have hρK : ∀ y ∈ O ∩ range J, y ∉ K → ρ y = 0 := by
    intro y hy hyK
    have hyT : y ∈ e.target := by rw [hOT]; exact hy
    have hxt : e.symm y ∉ tsupport χ := fun h => hyK ⟨_, h, e.right_inv hyT⟩
    simp [hρdef, image_eq_zero_of_notMem_tsupport hxt]
  obtain ⟨hfL, hgL, hfK, hgK, hweak⟩ := chart_localize hO hwL' hdL hby hρ hKcomp hKT' hρK
  set f : E (m + 1) → ℂ := (O ∩ range J).indicator (fun y => ρ y * w y) with hfdef
  set gg : Fin (m + 1) → E (m + 1) → ℂ := fun i =>
    (O ∩ range J).indicator (fun y => ρ y * d i y + dpart i ρ y * w y) with hggdef
  obtain ⟨δ, hδ, hcth⟩ := hKcomp.exists_cthickening_subset_open hO (fun y hy => (hKT' hy).1)
  set Kt : Set (E (m + 1)) := Metric.cthickening δ K ∩ range J with hKtdef
  have hKtc : IsCompact Kt := hKcomp.cthickening.inter_right (𝓡∂ (m + 1)).isClosed_range
  have hKtT : Kt ⊆ e.target := by
    intro y hy; rw [hOT]; exact ⟨hcth hy.1, hy.2⟩
  have hK0 : ∀ y ∈ K, 0 ≤ y 0 := fun y hy => mem_range_iff.1 (hKT' hy).2
  have hex : ∀ k : ℕ, ∃ φ : E (m + 1) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Metric.thickening δ K ∩ {y | 0 < y 0} ∧
      eLpNorm (φ - f) 2 volume < ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      ∀ i, eLpNorm (fun y => fderiv ℝ φ y (axis i) - gg i y) 2 volume <
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k =>
    approx_whole hKcomp hK0 Metric.isOpen_thickening (Metric.self_subset_thickening hδ K)
      hfL hgL hfK hgK hweak (by positivity)
  choose φ hφ hφc hφs hφ0 hφ1 using hex
  have hφpos : ∀ k, ∀ y ∈ tsupport (φ k), 0 < y 0 := fun k y hy => (hφs k hy).2
  have hφKt : ∀ k, tsupport (φ k) ⊆ Kt := fun k y hy =>
    ⟨Metric.thickening_subset_cthickening _ _ (hφs k hy).1, mem_range_iff.2 (hφpos k y hy).le⟩
  have hφT : ∀ k, tsupport (φ k) ⊆ e.target := fun k => (hφKt k).trans hKtT
  obtain ⟨Λ, hΛ1, m₀, hm₀, hb⟩ := exists_chart_bounds g p hKtc hKtT
  have hΛ0 : 0 ≤ Λ := by linarith
  set C₁ : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * Λ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hKKt : K ⊆ Kt := fun y hy => ⟨Metric.self_subset_cthickening _ hy, (hKT' hy).2⟩
  set Hch : ℕ → E (m + 1) → ℝ≥0∞ := fun k y => ENNReal.ofReal (C₁ * (‖φ k y - f y‖ ^ 2 +
    ∑ i, ‖fderiv ℝ (φ k) y (axis i) - gg i y‖ ^ 2)) with hHch
  have hfm : AEStronglyMeasurable f volume := hfL.aestronglyMeasurable
  have hgm : ∀ i, AEStronglyMeasurable (gg i) volume := fun i => (hgL i).aestronglyMeasurable
  have hHm : ∀ k, AEMeasurable (Hch k) volume := by
    intro k
    have h1 : AEMeasurable (fun y => ‖φ k y - f y‖) volume :=
      (((hφ k).continuous.aestronglyMeasurable.sub hfm).norm).aemeasurable
    have h2 : ∀ i, AEMeasurable (fun y => ‖fderiv ℝ (φ k) y (axis i) - gg i y‖) volume := fun i =>
      ((((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable.sub
        (hgm i)).norm.aemeasurable
    have h3 : AEMeasurable (fun y => C₁ * (‖φ k y - f y‖ ^ 2 +
        ∑ i, ‖fderiv ℝ (φ k) y (axis i) - gg i y‖ ^ 2)) volume :=
      ((h1.pow_const 2).add (Finset.aemeasurable_fun_sum _ fun i _ => (h2 i).pow_const 2)).const_mul _
    exact ENNReal.measurable_ofReal.comp_aemeasurable h3
  refine ⟨fun k => pull p (φ k), fun k => ⟨contMDiff_pull p (hφ k) (hφc k) (hφT k),
    fun x hx => pull_eq_zero_boundary p (hφpos k) hx⟩,
    fun k => ((e.symm '' Kt).indicator fun x => Hch k (e x)),
    fun k => (lintegral_chart_upper hμ p hKtc hKtT (fun y hy => (hb y hy).2.2) (hHm k)).1,
    ?_, ?_⟩
  · intro k x
    dsimp only
    by_cases hx : x ∈ e.symm '' Kt
    · rw [Set.indicator_of_mem hx]
      obtain ⟨y, hy, rfl⟩ := hx
      have hyT : y ∈ e.target := hKtT hy
      have hyO : y ∈ O ∩ range J := by rw [← hOT]; exact hyT
      have := energy_pt_in g p u Du (hφ k) hyT (fun i j => ((hb y hy).1 i j).2) (χ := χ)
      have hfy : f y = ρ y * w y := by simp [hfdef, Set.indicator_of_mem hyO]
      have hgy : ∀ i, gg i y = ρ y * d i y + dpart i ρ y * w y := fun i => by
        simp [hggdef, Set.indicator_of_mem hyO]
      have hr : e (e.symm y) = y := e.right_inv hyT
      simp only [hHch, hr, hfy, hgy]
      refine ENNReal.ofReal_le_ofReal ?_
      exact this
    · rw [Set.indicator_of_notMem hx]
      have hxφ : x ∉ e.symm '' tsupport (φ k) := fun h => hx (Set.image_mono (hφKt k) h)
      have hxχ : x ∉ tsupport χ := fun h => hx ⟨e x, hKKt ⟨x, h, rfl⟩, e.left_inv (hχs h)⟩
      rw [energy_pt_out g p u Du (hφc k) (hφT k) hxφ hxχ]
      simp
  · have hε : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal Λ * (ENNReal.ofReal C₁ *
        ((1 + ((m + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2))) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
        have h := ((ENNReal.continuous_pow 2).tendsto 0).comp hε
        simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
        exact h
      have h3 := ENNReal.Tendsto.const_mul h2 (a := (1 + ((m + 1 : ℕ) : ℝ≥0∞)))
        (Or.inr (by simp))
      have h4 := ENNReal.Tendsto.const_mul h3 (a := ENNReal.ofReal C₁) (Or.inr (by simp))
      have h5 := ENNReal.Tendsto.const_mul h4 (a := ENNReal.ofReal Λ) (Or.inr (by simp))
      simpa using h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
    intro k
    have hup := (lintegral_chart_upper hμ p hKtc hKtT (fun y hy => (hb y hy).2.2) (hHm k)).2
    refine hup.trans ?_
    refine mul_le_mul' le_rfl ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    refine (lintegral_energy_chart hC₁0 (a := fun y => φ k y - f y)
      (b := fun i y => fderiv ℝ (φ k) y (axis i) - gg i y)
      (((hφ k).continuous.aestronglyMeasurable.sub hfm))
      (fun i => (((hφ k).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable.sub (hgm i))).trans ?_
    refine mul_le_mul' le_rfl ?_
    have hA : eLpNorm (fun y => φ k y - f y) 2 volume ^ 2 ≤
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 := pow_le_pow_left (hφ0 k).le 2
    have hB : ∑ i, eLpNorm (fun y => fderiv ℝ (φ k) y (axis i) - gg i y) 2 volume ^ 2 ≤
        ∑ _i : Fin (m + 1), ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left (hφ1 k i).le 2
    calc _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 +
          ∑ _i : Fin (m + 1), ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 := add_le_add hA hB
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, one_mul]

end Local

end LocalCalderon.SmoothDens
