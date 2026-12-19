module
public import Mathlib
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts

/-! # E1 support: weak derivatives of almost every slice

`e12_slice_weak`: if `u` has weak derivative `u'` in the direction `(v, 0)` on an open set
`O ⊆ E × D` (tested against product test functions only), then for almost every `y` the slice
`u(·, y)` has weak derivative `u'(·, y)` in the direction `v` on the slice `O_y`.
`e12_slice_weak_snd` is the version for the second variable.  The proof uses countably many boxes
inside `O`, a countable family of tests that is dense in `C¹` on each box, Fubini and the
fundamental lemma of the calculus of variations in `y`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ContDiff

namespace LocalCalderon.Thm21.E12
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Smooth compactly supported tests with support in `U`. -/
def e12T (U : Set E) : Set (E → ℝ) :=
  {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U}

theorem e12_dense_tests (U : Set E) (hU : IsCompact (closure U)) :
    ∃ s : Set (E → ℝ), s ⊆ e12T U ∧ s.Countable ∧ ∀ φ ∈ e12T U, ∀ ε > 0, ∃ ψ ∈ s,
      ∀ x ∈ closure U, ‖φ x - ψ x‖ ≤ ε ∧ ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε := by
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.1 hU
  let jet : e12T U → C(closure U, ℝ × (E →L[ℝ] ℝ)) := fun φ =>
    ⟨fun x => (φ.1 x, fderiv ℝ φ.1 x), by
      have h1 : Continuous φ.1 := φ.2.1.continuous
      have h2 : Continuous (fderiv ℝ φ.1) := φ.2.1.continuous_fderiv (by simp)
      exact (h1.comp continuous_subtypeVal).prodMk (h2.comp continuous_subtypeVal)⟩
  have hsep : IsSeparable (range jet) := (isSeparable_univ_iff.2 inferInstance).mono (subset_univ _)
  obtain ⟨t, hts, htc, hdense⟩ := hsep.exists_countable_dense_subset
  have hpick : ∀ f : t, ∃ φ : e12T U, jet φ = f := fun f => hts f.2
  choose pick hpick using hpick
  have : Countable t := htc.to_subtype
  refine ⟨range fun f => (pick f).1, ?_, countable_range _, ?_⟩
  · rintro _ ⟨f, rfl⟩; exact (pick f).2
  · intro φ hφ ε hε
    have hmem : jet ⟨φ, hφ⟩ ∈ closure t := hdense ⟨⟨φ, hφ⟩, rfl⟩
    have htop : (ContinuousMap.compactOpen : TopologicalSpace C(closure U, ℝ × (E →L[ℝ] ℝ))) =
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace := (TopologicalSpace.ext rfl).symm
    obtain ⟨f, hft, hd⟩ := Metric.mem_closure_iff.1 (htop ▸ hmem) ε hε
    refine ⟨(pick ⟨f, hft⟩).1, ⟨⟨f, hft⟩, rfl⟩, fun x hx => ?_⟩
    have := ContinuousMap.dist_apply_le_dist (f := jet ⟨φ, hφ⟩) (g := f) ⟨x, hx⟩
    have hpf := hpick ⟨f, hft⟩
    simp only at hpf
    rw [← hpf] at this hd
    have hle : dist (jet ⟨φ, hφ⟩ ⟨x, hx⟩) (jet (pick ⟨f, hft⟩) ⟨x, hx⟩) ≤ ε := this.trans hd.le
    simp only [jet, ContinuousMap.coe_mk, Prod.dist_eq] at hle
    exact ⟨by rw [← dist_eq_norm]; exact (le_max_left _ _).trans hle,
      by rw [← dist_eq_norm]; exact (le_max_right _ _).trans hle⟩


/-- Countably many boxes `U × V` with compact closures inside `O`. -/
def e12Boxes (O : Set (E × D)) : Set (Set E × Set D) :=
  {j | ∃ s : Set (Set E), s.Finite ∧ s ⊆ countableBasis E ∧ j.1 = ⋃₀ s ∧ j.2 ∈ countableBasis D ∧
     IsCompact (closure j.1) ∧ IsCompact (closure j.2) ∧ closure j.1 ×ˢ closure j.2 ⊆ O}

theorem e12_boxes_countable (O : Set (E × D)) : (e12Boxes O).Countable := by
  have h : ((fun q : Set (Set E) × Set D => (⋃₀ q.1, q.2)) ''
      ({s | s.Finite ∧ s ⊆ countableBasis E} ×ˢ countableBasis D)).Countable :=
    ((countable_ofPred_finite_subset (countable_countableBasis E)).prod
      (countable_countableBasis D)).image _
  refine h.mono ?_
  rintro ⟨U, V⟩ ⟨s, hs, hsb, rfl, hV, -⟩
  exact ⟨(s, V), ⟨⟨hs, hsb⟩, hV⟩, rfl⟩

theorem e12_boxes_open {O : Set (E × D)} {j : Set E × Set D} (hj : j ∈ e12Boxes O) :
    IsOpen j.1 ∧ IsOpen j.2 := by
  obtain ⟨s, -, hsb, h1, h2, -⟩ := hj
  exact ⟨h1 ▸ isOpen_sUnion fun t ht => isOpen_of_mem_countableBasis (hsb ht),
    isOpen_of_mem_countableBasis h2⟩

theorem e12_exists_basis_sub {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ∈ countableBasis X, x ∈ B ∧ closure B ⊆ Metric.closedBall x ε := by
  obtain ⟨B, hB, hxB, hBs⟩ := (isBasis_countableBasis X).mem_nhds_iff.1 (Metric.ball_mem_nhds x hε)
  exact ⟨B, hB, hxB, (closure_mono hBs).trans Metric.closure_ball_subset_closedBall⟩

theorem e12_exists_box {O : Set (E × D)} (hO : IsOpen O) (y : D) {K : Set E} (hK : IsCompact K)
    (hKO : ∀ x ∈ K, (x, y) ∈ O) : ∃ j ∈ e12Boxes O, K ⊆ j.1 ∧ y ∈ j.2 := by
  have hpt : ∀ x : K, ∃ δ > (0 : ℝ), Metric.ball (x : E) (2 * δ) ×ˢ Metric.ball y (2 * δ) ⊆ O := by
    intro x
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO _ (hKO x x.2)
    refine ⟨ε / 2, by positivity, ?_⟩
    rw [ball_prod_same]; convert hεO using 2; ring
  choose δ hδ hδO using hpt
  have hB : ∀ x : K, ∃ B ∈ countableBasis E, (x : E) ∈ B ∧ closure B ⊆ Metric.closedBall (x : E) (δ x) :=
    fun x => e12_exists_basis_sub (x : E) (hδ x)
  choose B hBb hxB hBc using hB
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover B (fun x => isOpen_of_mem_countableBasis (hBb x))
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxB _⟩)
  have hnhds : (⋂ x ∈ t, Metric.ball y (δ x)) ∩ Metric.ball y 1 ∈ 𝓝 y :=
    inter_mem ((t.iInter_mem_sets).2 fun x _ => Metric.ball_mem_nhds y (hδ x))
      (Metric.ball_mem_nhds y one_pos)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 hnhds
  obtain ⟨V, hVb, hyV, hVc⟩ := e12_exists_basis_sub y (half_pos hρ)
  have hVρ : closure V ⊆ Metric.ball y ρ :=
    hVc.trans (Metric.closedBall_subset_ball (half_lt_self hρ))
  refine ⟨(⋃₀ (B '' (t : Set K)), V), ⟨B '' (t : Set K), t.finite_toSet.image _,
    by rintro _ ⟨x, -, rfl⟩; exact hBb x, rfl, hVb, ?_, ?_, ?_⟩, ?_, hyV⟩
  · rw [(t.finite_toSet.image B).closure_sUnion]
    refine (t.finite_toSet.image B).isCompact_biUnion fun b hb => ?_
    obtain ⟨x, -, rfl⟩ := hb
    exact (isCompact_closedBall (x : E) (δ x)).of_isClosed_subset isClosed_closure (hBc x)
  · exact (isCompact_closedBall y (ρ / 2)).of_isClosed_subset isClosed_closure hVc
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only at ha hb
    rw [(t.finite_toSet.image B).closure_sUnion] at ha
    simp only [mem_iUnion, mem_image, exists_prop] at ha
    obtain ⟨_, ⟨x, hxt, rfl⟩, hax⟩ := ha
    apply hδO x
    refine ⟨?_, ?_⟩
    · exact Metric.closedBall_subset_ball (by linarith [hδ x]) (hBc x hax)
    · have := (hρs (hVρ hb)).1
      simp only [mem_iInter] at this
      exact Metric.ball_subset_ball (by linarith [hδ x]) (this x hxt)
  · intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (ht hx)
    exact ⟨B k, ⟨k, hk, rfl⟩, hxk⟩


def e12ProdId (μ : Measure E) (ν : Measure D) (O : Set (E × D)) (u u' : E × D → F) (v : E) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ g : D → ℝ, ContDiff ℝ ∞ g →
    HasCompactSupport g → tsupport φ ×ˢ tsupport g ⊆ O →
    ∫ p, (g p.2 * fderiv ℝ φ p.1 v) • u p ∂(μ.prod ν) = -∫ p, (φ p.1 * g p.2) • u' p ∂(μ.prod ν)

theorem e12_integrable_slice_smul (μ : Measure E) [SFinite μ] (ν : Measure D) [SFinite ν]
    {w : E × D → F} (hw : Integrable w (μ.prod ν)) {a : E → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) :
    Integrable (fun p : E × D => a p.1 • w p) (μ.prod ν) ∧
    Integrable (fun y => ∫ x, a x • w (x, y) ∂μ) ν := by
  obtain ⟨C, hC⟩ := ha.bounded_above_of_compact_support hac
  have h1 : Integrable (fun p : E × D => a p.1 • w p) (μ.prod ν) :=
    hw.bdd_smul C (ha.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p => hC p.1)
  exact ⟨h1, h1.integral_prod_right⟩

theorem e12_prod_rewrite (μ : Measure E) [SFinite μ] (ν : Measure D) [SFinite ν]
    {w0 w : E × D → F} (hw : Integrable w (μ.prod ν)) {K : Set (E × D)}
    (hwK : ∀ p ∈ K, w p = w0 p) {a : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a)
    {g : D → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hsupp : ∀ p : E × D, g p.2 * a p.1 ≠ 0 → p ∈ K) :
    ∫ p, (g p.2 * a p.1) • w0 p ∂(μ.prod ν) = ∫ y, g y • ∫ x, a x • w (x, y) ∂μ ∂ν := by
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support hac
  obtain ⟨Cg, hCg⟩ := hg.bounded_above_of_compact_support hgc
  simp_rw [← integral_smul, smul_smul]
  rw [← integral_prod_symm (fun p : E × D => (g p.2 * a p.1) • w p)]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only
    rcases eq_or_ne (g p.2 * a p.1) 0 with h0 | h0
    · simp [h0]
    · rw [hwK p (hsupp p h0)]
  · refine hw.bdd_smul (Cg * Ca) ((hg.comp continuous_snd).mul (ha.comp continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (hCg _) (hCa _) (norm_nonneg _) ((norm_nonneg _).trans (hCg p.2))

theorem e12_box_ae (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure]
    {O : Set (E × D)} {u u' : E × D → F} {v : E}
    (hu : LocallyIntegrableOn u O (μ.prod ν)) (hu' : LocallyIntegrableOn u' O (μ.prod ν))
    (h : e12ProdId μ ν O u u' v) {U : Set E} {V : Set D} (hV : IsOpen V)
    (hUc : IsCompact (closure U)) (hVc : IsCompact (closure V))
    (hUV : closure U ×ˢ closure V ⊆ O) {φ : E → ℝ} (hφ : φ ∈ e12T U) :
    ∀ᵐ y ∂ν, y ∈ V →
      (∫ x, fderiv ℝ φ x v • u (x, y) ∂μ) + ∫ x, φ x • u' (x, y) ∂μ = 0 := by
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  set K := closure U ×ˢ closure V with hKdef
  have hK : IsCompact K := hUc.prod hVc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  set w := K.indicator u
  set w' := K.indicator u'
  have hw : Integrable w (μ.prod ν) := (integrable_indicator_iff hKm).2 (hu.integrableOn_compact_subset hUV hK)
  have hw' : Integrable w' (μ.prod ν) :=
    (integrable_indicator_iff hKm).2 (hu'.integrableOn_compact_subset hUV hK)
  have hdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc : HasCompactSupport fun x => fderiv ℝ φ x v := hφc.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨hA1, hA2⟩ := e12_integrable_slice_smul μ ν hw hdφ hdφc
  obtain ⟨hB1, hB2⟩ := e12_integrable_slice_smul μ ν hw' hφs.continuous hφc
  -- outside `closure U` the test and its derivative vanish
  have hout : ∀ x, x ∉ closure U → φ x = 0 ∧ fderiv ℝ φ x v = 0 := fun x hx => by
    have : x ∉ tsupport φ := fun h' => hx (subset_closure (hφU h'))
    exact ⟨image_eq_zero_of_notMem_tsupport this, by simp [fderiv_of_notMem_tsupport ℝ this]⟩
  have hslice : ∀ y ∈ closure V,
      ((∫ x, fderiv ℝ φ x v • u (x, y) ∂μ) + ∫ x, φ x • u' (x, y) ∂μ) =
      (∫ x, fderiv ℝ φ x v • w (x, y) ∂μ) + ∫ x, φ x • w' (x, y) ∂μ := by
    intro y hy
    congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x => ?_) <;>
      by_cases hx : x ∈ closure U
    · simp [w, indicator_of_mem (show (x, y) ∈ K from ⟨hx, hy⟩)]
    · simp [(hout x hx).2]
    · simp [w', indicator_of_mem (show (x, y) ∈ K from ⟨hx, hy⟩)]
    · simp [(hout x hx).1]
  set I : D → F := fun y => (∫ x, fderiv ℝ φ x v • w (x, y) ∂μ) + ∫ x, φ x • w' (x, y) ∂μ
  have hI : Integrable I ν := hA2.add hB2
  have hzero : ∀ᵐ y ∂ν, y ∈ V → I y = 0 := by
    refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hI.locallyIntegrable.locallyIntegrableOn V) ?_
    intro g hg hgc hgV
    have hsupp : tsupport φ ×ˢ tsupport g ⊆ O := fun p hp =>
      hUV ⟨subset_closure (hφU hp.1), subset_closure (hgV hp.2)⟩
    have hgb := hg.continuous.bounded_above_of_compact_support hgc
    obtain ⟨Cg, hCg⟩ := hgb
    have key := h φ hφs hφc g hg hgc hsupp
    have hsK : ∀ (a : E → ℝ), (∀ x, a x ≠ 0 → x ∈ closure U) →
        ∀ p : E × D, g p.2 * a p.1 ≠ 0 → p ∈ K := fun a ha p hp =>
      ⟨ha _ (mul_ne_zero_iff.1 hp).2, subset_closure (hgV (subset_tsupport _ (mul_ne_zero_iff.1 hp).1))⟩
    have hwK : ∀ p ∈ K, w p = u p := fun p hp => indicator_of_mem hp _
    have hwK' : ∀ p ∈ K, w' p = u' p := fun p hp => indicator_of_mem hp _
    have e1 := e12_prod_rewrite μ ν hw hwK hdφ hdφc hg.continuous hgc
      (hsK _ fun x hx => by_contra fun h' => hx (hout x h').2)
    have e2 := e12_prod_rewrite μ ν hw' hwK' hφs.continuous hφc hg.continuous hgc
      (hsK _ fun x hx => by_contra fun h' => hx (hout x h').1)
    simp_rw [mul_comm (φ _) (g _)] at key
    rw [e1, e2] at key
    have hgA : Integrable (fun y => g y • ∫ x, fderiv ℝ φ x v • w (x, y) ∂μ) ν :=
      hA2.bdd_smul Cg hg.continuous.aestronglyMeasurable (Eventually.of_forall hCg)
    have hgB : Integrable (fun y => g y • ∫ x, φ x • w' (x, y) ∂μ) ν :=
      hB2.bdd_smul Cg hg.continuous.aestronglyMeasurable (Eventually.of_forall hCg)
    simp only [I, smul_add]
    rw [integral_add hgA hgB, key, neg_add_cancel]
  filter_upwards [hzero] with y hy hyV
  rw [hslice y (subset_closure hyV)]
  exact hy hyV


theorem e12_diff_bound (μ : Measure E) {f : E → F} (hf : Integrable f μ)
    {a b : E → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (hb : Continuous b)
    (hbc : HasCompactSupport b) {ε : ℝ} (hab : ∀ x, ‖a x - b x‖ ≤ ε) :
    ‖(∫ x, a x • f x ∂μ) - ∫ x, b x • f x ∂μ‖ ≤ ε * ∫ x, ‖f x‖ ∂μ := by
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support hac
  obtain ⟨Cb, hCb⟩ := hb.bounded_above_of_compact_support hbc
  have h1 : Integrable (fun x => a x • f x) μ :=
    hf.bdd_smul Ca ha.aestronglyMeasurable (Eventually.of_forall hCa)
  have h2 : Integrable (fun x => b x • f x) μ :=
    hf.bdd_smul Cb hb.aestronglyMeasurable (Eventually.of_forall hCb)
  rw [← integral_sub h1 h2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul ε) (Eventually.of_forall fun x => ?_)
  rw [← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (hab x) (norm_nonneg _)


/-- **Slice lemma.** If `u` has weak derivative `u'` in the direction `(v, 0)` against product
tests on an open `O ⊆ E × D`, then for almost every `y` the slice `u(·, y)` has weak derivative
`u'(·, y)` in the direction `v` on the slice `O_y`. -/
theorem e12_slice (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure]
    {O : Set (E × D)} (hO : IsOpen O) {u u' : E × D → F} {v : E}
    (hu : LocallyIntegrableOn u O (μ.prod ν)) (hu' : LocallyIntegrableOn u' O (μ.prod ν))
    (h : e12ProdId μ ν O u u' v) :
    ∀ᵐ y ∂ν, LocallyIntegrableOn (fun x => u (x, y)) {x | (x, y) ∈ O} μ ∧
      LocallyIntegrableOn (fun x => u' (x, y)) {x | (x, y) ∈ O} μ ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ {x | (x, y) ∈ O} →
        ∫ x, fderiv ℝ φ x v • u (x, y) ∂μ = -∫ x, φ x • u' (x, y) ∂μ := by
  have hJ := e12_boxes_countable O
  have hdense : ∀ j : Set E × Set D, ∃ s : Set (E → ℝ), s ⊆ e12T j.1 ∧ s.Countable ∧
      (IsCompact (closure j.1) → ∀ φ ∈ e12T j.1, ∀ ε > 0, ∃ ψ ∈ s, ∀ x ∈ closure j.1,
        ‖φ x - ψ x‖ ≤ ε ∧ ‖fderiv ℝ φ x - fderiv ℝ ψ x‖ ≤ ε) := by
    intro j
    by_cases hc : IsCompact (closure j.1)
    · obtain ⟨s, h1, h2, h3⟩ := e12_dense_tests j.1 hc
      exact ⟨s, h1, h2, fun _ => h3⟩
    · exact ⟨∅, empty_subset _, countable_empty, fun h' => absurd h' hc⟩
  choose S hSsub hScount hSdense using hdense
  have hA : ∀ j ∈ e12Boxes O, ∀ᵐ y ∂ν, y ∈ j.2 →
      (Integrable ((closure j.1).indicator fun x => u (x, y)) μ ∧
        Integrable ((closure j.1).indicator fun x => u' (x, y)) μ) ∧
      ∀ φ ∈ S j, (∫ x, fderiv ℝ φ x v • u (x, y) ∂μ) + ∫ x, φ x • u' (x, y) ∂μ = 0 := by
    intro j hj
    have hVo := (e12_boxes_open hj).2
    obtain ⟨-, -, -, -, -, hUc, hVc, hUV⟩ := hj
    set K := closure j.1 ×ˢ closure j.2
    have hK : IsCompact K := hUc.prod hVc
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    have hw : Integrable (K.indicator u) (μ.prod ν) :=
      (integrable_indicator_iff hKm).2 (hu.integrableOn_compact_subset hUV hK)
    have hw' : Integrable (K.indicator u') (μ.prod ν) :=
      (integrable_indicator_iff hKm).2 (hu'.integrableOn_compact_subset hUV hK)
    have hphis := (ae_ball_iff (hScount j)).2 fun φ hφ =>
      e12_box_ae μ ν hu hu' h hVo hUc hVc hUV (hSsub j hφ)
    filter_upwards [hw.prod_left_ae, hw'.prod_left_ae, hphis] with y h1 h2 h3 hy
    have hind : ∀ (g : E × D → F), (fun x => K.indicator g (x, y)) =
        (closure j.1).indicator fun x => g (x, y) := by
      intro g; ext x
      by_cases hx : x ∈ closure j.1
      · rw [indicator_of_mem (show (x, y) ∈ K from ⟨hx, subset_closure hy⟩), indicator_of_mem hx]
      · rw [indicator_of_notMem (show (x, y) ∉ K from fun h' => hx h'.1), indicator_of_notMem hx]
    refine ⟨⟨?_, ?_⟩, fun φ hφ => h3 φ hφ hy⟩
    · rw [← hind]; exact h1
    · rw [← hind]; exact h2
  have hall := (ae_ball_iff hJ).2 hA
  filter_upwards [hall] with y hy
  have hbox : ∀ K : Set E, IsCompact K → K ⊆ {x | (x, y) ∈ O} →
      ∃ j ∈ e12Boxes O, K ⊆ j.1 ∧ y ∈ j.2 := fun K hK hKO => e12_exists_box hO y hK hKO
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, hxj, hyj⟩ := hbox {x} isCompact_singleton (by simpa using hx)
    refine ⟨closure j.1, nhdsWithin_le_nhds (mem_of_superset
      ((e12_boxes_open hj).1.mem_nhds (hxj rfl)) subset_closure), ?_⟩
    exact (integrable_indicator_iff isClosed_closure.measurableSet).1 (hy j hj hyj).1.1
  · intro x hx
    obtain ⟨j, hj, hxj, hyj⟩ := hbox {x} isCompact_singleton (by simpa using hx)
    refine ⟨closure j.1, nhdsWithin_le_nhds (mem_of_superset
      ((e12_boxes_open hj).1.mem_nhds (hxj rfl)) subset_closure), ?_⟩
    exact (integrable_indicator_iff isClosed_closure.measurableSet).1 (hy j hj hyj).1.2
  · intro φ hφs hφc hφO
    obtain ⟨j, hj, hKj, hyj⟩ := hbox _ hφc hφO
    obtain ⟨⟨hi, hi'⟩, hS⟩ := hy j hj hyj
    have hUc : IsCompact (closure j.1) := hj.choose_spec.2.2.2.2.1
    set w := (closure j.1).indicator fun x => u (x, y)
    set w' := (closure j.1).indicator fun x => u' (x, y)
    have hφT : φ ∈ e12T j.1 := ⟨hφs, hφc, hKj⟩
    have hout : ∀ ψ ∈ e12T j.1, ∀ x, x ∉ closure j.1 → ψ x = 0 ∧ fderiv ℝ ψ x = 0 := by
      intro ψ hψ x hx
      have : x ∉ tsupport ψ := fun h' => hx (subset_closure (hψ.2.2 h'))
      exact ⟨image_eq_zero_of_notMem_tsupport this, fderiv_of_notMem_tsupport ℝ this⟩
    have hrw : ∀ ψ ∈ e12T j.1, (∫ x, fderiv ℝ ψ x v • u (x, y) ∂μ) + ∫ x, ψ x • u' (x, y) ∂μ =
        (∫ x, fderiv ℝ ψ x v • w x ∂μ) + ∫ x, ψ x • w' x ∂μ := by
      intro ψ hψ
      congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun x => ?_) <;>
        by_cases hx : x ∈ closure j.1
      · simp [w, indicator_of_mem hx]
      · simp [(hout ψ hψ x hx).2]
      · simp [w', indicator_of_mem hx]
      · simp [(hout ψ hψ x hx).1]
    set A := (∫ x, fderiv ℝ φ x v • w x ∂μ) + ∫ x, φ x • w' x ∂μ
    set C := ‖v‖ * ∫ x, ‖w x‖ ∂μ + ∫ x, ‖w' x‖ ∂μ
    have hC : 0 ≤ C := add_nonneg (mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
      (integral_nonneg fun _ => norm_nonneg _)
    have hbd : ∀ ε > 0, ‖A‖ ≤ ε * C := by
      intro ε hε
      obtain ⟨ψ, hψS, hψ⟩ := hSdense j hUc φ hφT ε hε
      have hψT := hSsub j hψS
      have hψ0 : (∫ x, fderiv ℝ ψ x v • w x ∂μ) + ∫ x, ψ x • w' x ∂μ = 0 := by
        rw [← hrw ψ hψT]; exact hS ψ hψS
      have hD : ∀ x, ‖fderiv ℝ φ x v - fderiv ℝ ψ x v‖ ≤ ε * ‖v‖ := by
        intro x
        by_cases hx : x ∈ closure j.1
        · rw [show fderiv ℝ φ x v - fderiv ℝ ψ x v = (fderiv ℝ φ x - fderiv ℝ ψ x) v from rfl]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hψ x hx).2 (norm_nonneg _))
        · simp [(hout φ hφT x hx).2, (hout ψ hψT x hx).2]; positivity
      have hV : ∀ x, ‖φ x - ψ x‖ ≤ ε := by
        intro x
        by_cases hx : x ∈ closure j.1
        · exact (hψ x hx).1
        · simp [(hout φ hφT x hx).1, (hout ψ hψT x hx).1]; positivity
      have hcd : ∀ ψ ∈ e12T j.1, Continuous (fun x => fderiv ℝ ψ x v) ∧
          HasCompactSupport (fun x => fderiv ℝ ψ x v) := fun ψ hψ =>
        ⟨(hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const, hψ.2.1.fderiv_apply (𝕜 := ℝ) v⟩
      have b1 := e12_diff_bound μ hi (hcd φ hφT).1 (hcd φ hφT).2 (hcd ψ hψT).1 (hcd ψ hψT).2 hD
      have b2 := e12_diff_bound μ hi' hφs.continuous hφc hψT.1.continuous hψT.2.1 hV
      have e : A - 0 = ((∫ x, fderiv ℝ φ x v • w x ∂μ) - ∫ x, fderiv ℝ ψ x v • w x ∂μ) +
          ((∫ x, φ x • w' x ∂μ) - ∫ x, ψ x • w' x ∂μ) := by
        rw [← hψ0]; simp only [A]; abel
      rw [sub_zero] at e
      have := e
      rw [this]
      refine (norm_add_le _ _).trans ?_
      calc _ ≤ ε * ‖v‖ * ∫ x, ‖w x‖ ∂μ + ε * ∫ x, ‖w' x‖ ∂μ := add_le_add b1 b2
        _ = ε * C := by simp only [C]; ring
    have hA0 : A = 0 := by
      by_contra hne
      have hpos : 0 < ‖A‖ := norm_pos_iff.2 hne
      have := hbd (‖A‖ / (2 * (C + 1))) (by positivity)
      have h2 : ‖A‖ / (2 * (C + 1)) * C < ‖A‖ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    exact eq_neg_of_add_eq_zero_left ((hrw φ hφT).trans hA0)

/-- The slice lemma in the language of weak line derivatives. -/
theorem e12_slice_weak (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure]
    {O : Set (E × D)} (hO : IsOpen O) {u u' : E × D → F} {v : E}
    (hu : LocallyIntegrableOn u O (μ.prod ν)) (hu' : LocallyIntegrableOn u' O (μ.prod ν))
    (h : e12ProdId μ ν O u u' v) :
    ∀ᵐ y ∂ν, TauCeti.HasWeakLineDerivOn μ
      ⟨{x | (x, y) ∈ O}, hO.preimage (continuous_id.prodMk continuous_const)⟩
      (fun x => u (x, y)) (fun x => u' (x, y)) v := by
  filter_upwards [e12_slice μ ν hO hu hu' h] with y hy
  obtain ⟨h1, h2, h3⟩ := hy
  refine (TauCeti.hasWeakLineDerivOn_iff h1 h2).2 fun φ hφ hφc hφs => ?_
  simpa only [((hφ.of_le (by simp) : ContDiff ℝ 1 φ).differentiable one_ne_zero _
    ).lineDeriv_eq_fderiv] using h3 φ hφ hφc hφs

theorem e12_locInt_swap {μ : Measure E} [SFinite μ] {ν : Measure D} [SFinite ν]
    {O : Set (E × D)} (hO : IsOpen O) {u : E × D → F} (hu : LocallyIntegrableOn u O (μ.prod ν)) :
    LocallyIntegrableOn (fun q : D × E => u q.swap) (Prod.swap ⁻¹' O) (ν.prod μ) := by
  rw [locallyIntegrableOn_iff (hO.preimage continuous_swap).isLocallyClosed]
  intro k hk hkc
  have hk' : IsCompact (Prod.swap ⁻¹' k : Set (E × D)) := by
    exact (Homeomorph.prodComm E D).isCompact_preimage.2 hkc
  have := hu.integrableOn_compact_subset (fun p hp => by simpa using hk hp) hk'
  have e := (Measure.measurePreserving_swap (μ := ν) (ν := μ)).integrableOn_comp_preimage
    (MeasurableEquiv.prodComm (α := D) (β := E)).measurableEmbedding (f := u) (s := Prod.swap ⁻¹' k)
  rw [← e] at this
  simpa [Function.comp_def, Set.preimage_preimage] using this

/-- The slice lemma for the second variable. -/
theorem e12_slice_weak_snd (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure D) [ν.IsAddHaarMeasure]
    {O : Set (E × D)} (hO : IsOpen O) {u u' : E × D → F} {w : D}
    (hu : LocallyIntegrableOn u O (μ.prod ν)) (hu' : LocallyIntegrableOn u' O (μ.prod ν))
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ g : D → ℝ, ContDiff ℝ ∞ g →
      HasCompactSupport g → tsupport φ ×ˢ tsupport g ⊆ O →
      ∫ p, (φ p.1 * fderiv ℝ g p.2 w) • u p ∂(μ.prod ν) = -∫ p, (φ p.1 * g p.2) • u' p ∂(μ.prod ν)) :
    ∀ᵐ x ∂μ, TauCeti.HasWeakLineDerivOn ν
      ⟨{y | (x, y) ∈ O}, hO.preimage (continuous_const.prodMk continuous_id)⟩
      (fun y => u (x, y)) (fun y => u' (x, y)) w := by
  have hO' : IsOpen (Prod.swap ⁻¹' O : Set (D × E)) := hO.preimage continuous_swap
  have h' : e12ProdId ν μ (Prod.swap ⁻¹' O) (fun q => u q.swap) (fun q => u' q.swap) w := by
    intro g hg hgc φ hφ hφc hsupp
    have hs : tsupport φ ×ˢ tsupport g ⊆ O := fun p hp => hsupp (show (p.2, p.1) ∈ _ from ⟨hp.2, hp.1⟩)
    have := h φ hφ hφc g hg hgc hs
    rw [← integral_prod_swap (fun p : E × D => (φ p.1 * fderiv ℝ g p.2 w) • u p),
      ← integral_prod_swap (fun p : E × D => (φ p.1 * g p.2) • u' p)] at this
    simpa [Prod.swap, mul_comm] using this
  have := e12_slice_weak ν μ hO' (e12_locInt_swap hO hu) (e12_locInt_swap hO hu') h'
  exact this

theorem e12_lineDeriv_prod_fst {φ : E → ℝ} (hφ : Differentiable ℝ φ) (g : D → ℝ) (p : E × D) (v : E) :
    lineDeriv ℝ (fun q : E × D => φ q.1 * g q.2) p (v, 0) = fderiv ℝ φ p.1 v * g p.2 := by
  have : (fun t : ℝ => (fun q : E × D => φ q.1 * g q.2) (p + t • (v, (0 : D)))) =
      fun t => φ (p.1 + t • v) * g p.2 := by
    funext t; simp
  rw [lineDeriv, this, deriv_mul_const_field']
  beta_reduce
  rw [    show deriv (fun t : ℝ => φ (p.1 + t • v)) 0 = lineDeriv ℝ φ p.1 v from rfl,
    (hφ p.1).lineDeriv_eq_fderiv]

theorem e12_lineDeriv_prod_snd (φ : E → ℝ) {g : D → ℝ} (hg : Differentiable ℝ g) (p : E × D) (w : D) :
    lineDeriv ℝ (fun q : E × D => φ q.1 * g q.2) p (0, w) = φ p.1 * fderiv ℝ g p.2 w := by
  have : (fun t : ℝ => (fun q : E × D => φ q.1 * g q.2) (p + t • ((0 : E), w))) =
      fun t => φ p.1 * g (p.2 + t • w) := by
    funext t; simp
  rw [lineDeriv, this, deriv_const_mul_field']
  beta_reduce
  rw [    show deriv (fun t : ℝ => g (p.2 + t • w)) 0 = lineDeriv ℝ g p.2 w from rfl,
    (hg p.2).lineDeriv_eq_fderiv]

theorem e12_prod_test {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {g : D → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ (fun q : E × D => φ q.1 * g q.2) ∧ HasCompactSupport (fun q : E × D => φ q.1 * g q.2) ∧
      tsupport (fun q : E × D => φ q.1 * g q.2) ⊆ tsupport φ ×ˢ tsupport g := by
  have hsub : tsupport (fun q : E × D => φ q.1 * g q.2) ⊆ tsupport φ ×ˢ tsupport g := by
    refine closure_minimal (fun q hq => ?_) ((isClosed_tsupport _).prod (isClosed_tsupport _))
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hq), subset_tsupport _ (right_ne_zero_of_mul hq)⟩
  refine ⟨(hφ.comp contDiff_fst).mul (hg.comp contDiff_snd), ?_, hsub⟩
  exact (hφc.prod hgc).of_isClosed_subset (isClosed_tsupport _) hsub

theorem e12_prodId_of_weak (μ : Measure E) (ν : Measure D) {Ω : Opens (E × D)} {u u' : E × D → F}
    {v : E} (h : TauCeti.HasWeakLineDerivOn (μ.prod ν) Ω u u' (v, 0)) : e12ProdId μ ν Ω u u' v := by
  intro φ hφ hφc g hg hgc hsupp
  obtain ⟨hs, hc, ht⟩ := e12_prod_test hφ hφc hg hgc
  have := (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).1 h _
    hs hc (ht.trans hsupp)
  simp only [e12_lineDeriv_prod_fst (hφ.differentiable (by simp))] at this
  simpa [mul_comm] using this

theorem e12_prodId_of_weak_snd (μ : Measure E) (ν : Measure D) {Ω : Opens (E × D)} {u u' : E × D → F}
    {w : D} (h : TauCeti.HasWeakLineDerivOn (μ.prod ν) Ω u u' (0, w)) :
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ g : D → ℝ, ContDiff ℝ ∞ g →
      HasCompactSupport g → tsupport φ ×ˢ tsupport g ⊆ Ω →
      ∫ p, (φ p.1 * fderiv ℝ g p.2 w) • u p ∂(μ.prod ν) = -∫ p, (φ p.1 * g p.2) • u' p ∂(μ.prod ν) := by
  intro φ hφ hφc g hg hgc hsupp
  obtain ⟨hs, hc, ht⟩ := e12_prod_test hφ hφc hg hgc
  have := (TauCeti.hasWeakLineDerivOn_iff h.locallyIntegrableOn h.locallyIntegrableOn_deriv).1 h _
    hs hc (ht.trans hsupp)
  simpa only [e12_lineDeriv_prod_snd φ (hg.differentiable (by simp))] using this

end LocalCalderon.Thm21.E12
