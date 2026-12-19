module

public import Proof.LocalCalderon.GlobalT1DivTools
public import Proof.LocalCalderon.Volume
import Mathlib

/-! # T1, piece B5: `∫ div(ΦX) = 0` for an `H¹` tangent field `X` with zero normal trace

Over abstract chart data. `X` is any section; in each preferred chart `p` its components
`V = components X p` are `L²_loc` with weak derivatives `D a a` (`WeakPartial`), and `V 0` has zero
trace (`ByParts`). `F` is any function whose chart expression satisfies
`√g F = ∑_a ∂_a(√g Φ) V^a + √g Φ D a a` a.e. (the weak chart divergence of `ΦX`).
Then `∫ F dμ = 0` (partition of unity argument; no `C¹` hypothesis on `X`). -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.T1Div
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section Main

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)

/-- The chart density `√det g` times a function, read in chart `p`. -/
def cfun (g : Metric (m + 1) M) (Φ : M → ℝ) (p : M) (y : E (m + 1)) : ℝ :=
  Real.sqrt (coeff g p y).det * Φ ((extChartAt J p).symm y)

theorem contDiffOn_sqrtDet (g : Metric (m + 1) M) (p : M) :
    ContDiffOn ℝ ∞ (fun y => Real.sqrt (coeff g p y).det) (extChartAt J p).target := by
  have h : ContDiffOn ℝ ∞ (fun y => (coeff g p y).det) (extChartAt J p).target := by
    simp_rw [Matrix.det_apply']
    refine ContDiffOn.sum fun σ _ => ?_
    refine contDiffOn_const.mul ?_
    exact contDiffOn_prod fun i _ => coeff_contDiffOn g p _ _
  exact h.sqrt fun y hy => (coeff_det_pos g p hy).ne'

theorem contDiffOn_cfun (g : Metric (m + 1) M) {Φ : M → ℝ} (hΦ : ContMDiff J 𝓘(ℝ, ℝ) ∞ Φ)
    (p : M) : ContDiffOn ℝ ∞ (cfun g Φ p) (extChartAt J p).target :=
  (contDiffOn_sqrtDet g p).mul (contDiffOn_real_comp_symm hΦ p)

variable [MeasurableSpace M] [BorelSpace M]

/-- Integrability transfers from a chart. -/
theorem integrable_of_chart {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (p : M) {f : M → ℝ} (hf : ∀ x, x ∉ (extChartAt J p).source → f x = 0)
    (h : IntegrableOn (fun y => Real.sqrt (coeff g p y).det * f ((extChartAt J p).symm y))
      (extChartAt J p).target) : Integrable f μ := by
  set e := extChartAt J p with he
  have hS : MeasurableSet e.source := measurableSet_extChartAt_source p
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := e.source) ?_ hf
  have hae : AEMeasurable e (μ.restrict e.source) :=
    (continuousOn_extChartAt (I := J) p).aemeasurable hS
  have h1 : Integrable (fun y => f (e.symm y)) ((μ.restrict e.source).map e) := by
    rw [hμ p]
    rw [integrable_withDensity_iff_integrable_smul₀' (chartMeasure_aemeasurable g p)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine h.congr (Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have h2 := (integrable_map_measure h1.aestronglyMeasurable hae).1 h1
  exact h2.congr (ae_restrict_of_forall_mem hS fun x hx => by simp [Function.comp, e.left_inv hx])

theorem dr_eq_zero_of_notMem {ρ : M → ℝ} {x : M} (hx : x ∉ tsupport ρ) : dr m ρ x = 0 := by
  have h : ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    have : (tsupport ρ)ᶜ ∈ 𝓝 x := (isClosed_tsupport ρ).isOpen_compl.mem_nhds hx
    filter_upwards [this] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  unfold dr
  rw [h.mfderiv_eq]
  exact mfderiv_const (I := J) (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ)) (x := x)

variable [T2Space M] [CompactSpace M]

/-- The chart piece of B5. -/
theorem chart_piece {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Φ : M → ℝ} (hΦ : ContMDiff J 𝓘(ℝ, ℝ) ∞ Φ) (p : M) {ρ : M → ℝ}
    (hρ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ρ) (hs : tsupport ρ ⊆ (extChartAt J p).source)
    {X : ∀ x : M, TangentSpace J x} {F : M → ℝ} {Dd : Fin (m + 1) → E (m + 1) → ℝ}
    (hV : ∀ a, LocalL2 (extChartAt J p).target (components X p a))
    (hW : ∀ a, WeakPartial (extChartAt J p).target a (components X p a) (Dd a))
    (hB : ByParts (extChartAt J p).target 0 (components X p 0) (Dd 0))
    (hF : ∀ᵐ y ∂volume.restrict (interior (extChartAt J p).target),
      Real.sqrt (coeff g p y).det * F ((extChartAt J p).symm y) =
        ∑ a, (partialD a (cfun g Φ p) y * components X p a y + cfun g Φ p y * Dd a y)) :
    Integrable (fun x => Φ x * dr m ρ x (X x)) μ ∧
      ∫ x, ρ x * F x ∂μ = -∫ x, Φ x * dr m ρ x (X x) ∂μ := by
  set e := extChartAt J p with he
  have hT : RelOpen e.target := extChartAt_target_eq_inter (m := m) (M := M) p
  have hTm : MeasurableSet e.target := measurableSet_extChartAt_target p
  have hc := contDiffOn_cfun g hΦ p
  obtain ⟨Ψ, hΨ, hΨc, hΨs, hΨe, hΨd⟩ := exists_chart_test p hρ hs
  have hD : ∀ a, LocalL2 e.target (Dd a) := fun a => (hW a).1
  -- integrability of the two kinds of terms
  have iA : ∀ a, IntegrableOn (fun y => Ψ y * wcomp (cfun g Φ p) (components X p a) (Dd a) a y)
      e.target := fun a => by
    simpa only [smul_eq_mul] using integrableOn_smul_of_localL2 hT hΨ.continuous hΨc hΨs
      (localL2_wcomp hT hc a (hV a) (hD a))
  have hcV : ∀ a, LocalL2 e.target (fun y => cfun g Φ p y * components X p a y) := fun a => by
    simpa only [smul_eq_mul] using
      LocalL2.smul_continuousOn (c := cfun g Φ p) hc.continuousOn (hV a)
  have iB : ∀ a, IntegrableOn (fun y => partialD a Ψ y * (cfun g Φ p y * components X p a y))
      e.target := fun a => by
    have hdc : Continuous (fun y => partialD a Ψ y) :=
      (hΨ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdsupp : tsupport (fun y => partialD a Ψ y) ⊆ tsupport Ψ :=
      tsupport_fderiv_apply_subset ℝ (axis a)
    simpa only [smul_eq_mul] using integrableOn_smul_of_localL2 hT hdc (hΨc.fderiv_apply ℝ (axis a))
      ((inter_subset_inter_left _ hdsupp).trans hΨs) (hcV a)
  have hzero := (chart_div_zero hT hc hV hD hW hB hΨ hΨc hΨs).2
  have hsplit : ∫ y in e.target, ∑ a, (Ψ y * wcomp (cfun g Φ p) (components X p a) (Dd a) a y +
        partialD a Ψ y * (cfun g Φ p y * components X p a y)) =
      (∫ y in e.target, ∑ a, Ψ y * wcomp (cfun g Φ p) (components X p a) (Dd a) a y) +
      ∫ y in e.target, ∑ a, partialD a Ψ y * (cfun g Φ p y * components X p a y) := by
    simp_rw [Finset.sum_add_distrib]
    exact integral_add (integrable_finsetSum _ fun a _ => iA a)
      (integrable_finsetSum _ fun a _ => iB a)
  -- pointwise identity for the X-side
  have hpt : ∀ y ∈ e.target, ∑ a, partialD a Ψ y * (cfun g Φ p y * components X p a y) =
      Real.sqrt (coeff g p y).det * (Φ (e.symm y) * dr m ρ (e.symm y) (X (e.symm y))) := by
    intro y hy
    rw [← sum_partial_mul_comp p hy ρ X, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hΨd y hy a, cfun]
    ring
  have hvan : ∀ x, x ∉ e.source → Φ x * dr m ρ x (X x) = 0 := by
    intro x hx
    rw [dr_eq_zero_of_notMem (fun h => hx (hs h))]
    simp
  have hint : Integrable (fun x => Φ x * dr m ρ x (X x)) μ := by
    refine integrable_of_chart hμ p hvan ?_
    have : IntegrableOn (fun y => ∑ a, partialD a Ψ y * (cfun g Φ p y * components X p a y))
        e.target := integrable_finsetSum _ fun a _ => iB a
    exact this.congr_fun (fun y hy => hpt y hy) hTm
  refine ⟨hint, ?_⟩
  -- the F-side
  have hFv : ∀ x, x ∉ e.source → ρ x * F x = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_mul]
  have hae := ae_pos_of_subset_range hTm (extChartAt_target_subset_range p)
  have hF' : ∀ᵐ y ∂volume.restrict e.target,
      Real.sqrt (coeff g p y).det * F (e.symm y) =
        ∑ a, wcomp (cfun g Φ p) (components X p a) (Dd a) a y := by
    have h1 := (ae_restrict_iff' isOpen_interior.measurableSet).1 hF
    have h2 := ae_restrict_of_ae (μ := volume) (s := e.target) h1
    filter_upwards [h2, hae, ae_restrict_mem hTm] with y hy hy0 hyT
    obtain ⟨O, hO, hOT⟩ := id hT
    have hyi : y ∈ interior e.target := by
      rw [hOT, interior_inter_range hO]
      rw [hOT] at hyT
      exact ⟨hyT.1, hy0⟩
    rw [hy hyi]
    have hnhds : range J ∈ 𝓝 y :=
      mem_interior_iff_mem_nhds.mp (interior_mono hT.subset_range hyi)
    refine Finset.sum_congr rfl fun a _ => ?_
    have : partialD a (cfun g Φ p) y = fderivWithin ℝ (cfun g Φ p) (range J) y (axis a) := by
      rw [fderivWithin_of_mem_nhds hnhds]; rfl
    rw [this]
    simp only [wcomp]
    ring
  rw [hμ.integral_chart p hFv, hμ.integral_chart p hvan]
  have e1 : ∫ y in e.target, Real.sqrt (coeff g p y).det • (ρ (e.symm y) * F (e.symm y)) =
      ∫ y in e.target, ∑ a, Ψ y * wcomp (cfun g Φ p) (components X p a) (Dd a) a y := by
    have : ∫ y in e.target, Real.sqrt (coeff g p y).det • (ρ (e.symm y) * F (e.symm y)) =
        ∫ y in e.target, Ψ y * (Real.sqrt (coeff g p y).det * F (e.symm y)) :=
      setIntegral_congr_fun hTm fun y hy => by
        rw [hΨe y hy, smul_eq_mul]; ring
    rw [this]
    refine integral_congr_ae ?_
    filter_upwards [hF'] with y hy
    rw [hy, Finset.mul_sum]
  have e2 : ∫ y in e.target, Real.sqrt (coeff g p y).det •
      (Φ (e.symm y) * dr m ρ (e.symm y) (X (e.symm y))) =
      ∫ y in e.target, ∑ a, partialD a Ψ y * (cfun g Φ p y * components X p a y) :=
    setIntegral_congr_fun hTm fun y hy => by rw [smul_eq_mul, hpt y hy]
  rw [e1, e2]
  linarith

/-- **B5.** The weak divergence of `Φ X` integrates to zero. `hdata p` packages, in the preferred
chart at `p`, the data of `WeakGaugeBy` for `X` (components `L²_loc`, weak derivatives `D a a`,
zero normal trace of `V 0`) and the a.e. chart formula for `F`. -/
theorem integral_div_eq_zero {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Φ : M → ℝ} (hΦ : ContMDiff J 𝓘(ℝ, ℝ) ∞ Φ) {X : ∀ x : M, TangentSpace J x} {F : M → ℝ}
    (hdata : ∀ p : M, ∃ D : Fin (m + 1) → Fin (m + 1) → E (m + 1) → ℝ,
      (∀ a, LocalL2 (extChartAt J p).target (components X p a)) ∧
      (∀ a, WeakPartial (extChartAt J p).target a (components X p a) (D a a)) ∧
      ByParts (extChartAt J p).target 0 (components X p 0) (D 0 0) ∧
      ∀ᵐ y ∂volume.restrict (interior (extChartAt J p).target),
        Real.sqrt (coeff g p y).det * F ((extChartAt J p).symm y) =
          ∑ a, (partialD a (cfun g Φ p) y * components X p a y + cfun g Φ p y * D a a y)) :
    ∫ x, F x ∂μ = 0 := by
  classical
  by_cases hFi : Integrable F μ
  swap
  · exact integral_undef hFi
  obtain ⟨s, ρ, hρ, hsupp, hsum⟩ := exists_finite_pou (m := m) (M := M)
  have piece : ∀ i, Integrable (fun x => Φ x * dr m (ρ i) x (X x)) μ ∧
      ∫ x, ρ i x * F x ∂μ = -∫ x, Φ x * dr m (ρ i) x (X x) ∂μ := fun i => by
    obtain ⟨D, h1, h2, h3, h4⟩ := hdata i
    exact chart_piece hμ hΦ i (hρ i) (hsupp i) (Dd := fun a => D a a) h1 h2 h3 h4
  have hFρ : ∀ i, Integrable (fun x => ρ i x * F x) μ := fun i => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (f := ρ i) (hρ i).continuous.continuousOn
    exact hFi.bdd_mul (c := C) (hρ i).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => hC x (mem_univ x))
  have h1 : (fun x => F x) = fun x => ∑ i ∈ s, ρ i x * F x := by
    funext x; rw [← Finset.sum_mul, hsum x, one_mul]
  have h2 : (fun x => ∑ i ∈ s, Φ x * dr m (ρ i) x (X x)) = fun _ => (0 : ℝ) := by
    funext x
    rw [← Finset.mul_sum, sum_dr_eq_zero s ρ hρ hsum x (X x), mul_zero]
  calc ∫ x, F x ∂μ = ∫ x, ∑ i ∈ s, ρ i x * F x ∂μ := by rw [← h1]
    _ = ∑ i ∈ s, ∫ x, ρ i x * F x ∂μ := integral_finsetSum _ fun i _ => hFρ i
    _ = ∑ i ∈ s, -∫ x, Φ x * dr m (ρ i) x (X x) ∂μ := Finset.sum_congr rfl fun i _ => (piece i).2
    _ = -∫ x, ∑ i ∈ s, Φ x * dr m (ρ i) x (X x) ∂μ := by
        rw [integral_finsetSum _ fun i _ => (piece i).1, Finset.sum_neg_distrib]
    _ = 0 := by rw [h2]; simp

end Main

end LocalCalderon.T1Div
