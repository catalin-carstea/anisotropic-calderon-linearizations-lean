module

-- Adapted from environment/TauCeti-v2/TauCeti/MeasureTheory/Function/Lp/Curry.lean (Tau Ceti 38eb8b2)
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
public import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.Lp.Indicator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

section CurryLp

variable {α β E : Type*} [MeasurableSpace β] {ν : Measure β} [NormedAddCommGroup E] {p : ℝ≥0∞}

section Basic

/-- The class in `Lᵖ(ν; E)` of the section `y ↦ f (x, y)` of a function `f : α × β → E`, or `0`
when this section is not in `Lᵖ(ν; E)`. -/
def inhomCurryLp (p : ℝ≥0∞) (ν : Measure β) (f : α × β → E) (x : α) : Lp E p ν :=
  open Classical in
  if h : MemLp (fun y ↦ f (x, y)) p ν then h.toLp _ else 0

/-- A section in `Lᵖ(ν; E)` is sent to its class. -/
theorem inhomCurryLp_of_memLp {f : α × β → E} {x : α} (h : MemLp (fun y ↦ f (x, y)) p ν) :
    inhomCurryLp p ν f x = h.toLp _ := by
  simp [inhomCurryLp, h]

/-- A section outside `Lᵖ(ν; E)` is sent to `0`. -/
theorem inhomCurryLp_of_not_memLp {f : α × β → E} {x : α} (h : ¬MemLp (fun y ↦ f (x, y)) p ν) :
    inhomCurryLp p ν f x = 0 := by
  simp [inhomCurryLp, h]

/-- A section in `Lᵖ(ν; E)` is represented by its class. -/
theorem coeFn_inhomCurryLp {f : α × β → E} {x : α} (h : MemLp (fun y ↦ f (x, y)) p ν) :
    inhomCurryLp p ν f x =ᵐ[ν] fun y ↦ f (x, y) := by
  rw [inhomCurryLp_of_memLp h]
  exact h.coeFn_toLp

/-- The class of a section only depends on the section up to `ν`-null sets. -/
theorem inhomCurryLp_congr {f g : α × β → E} {x : α}
    (h : (fun y ↦ f (x, y)) =ᵐ[ν] fun y ↦ g (x, y)) : inhomCurryLp p ν f x = inhomCurryLp p ν g x := by
  by_cases hf : MemLp (fun y ↦ f (x, y)) p ν
  · rw [inhomCurryLp_of_memLp hf, inhomCurryLp_of_memLp (hf.ae_eq h)]
    exact MemLp.toLp_congr _ _ h
  · rw [inhomCurryLp_of_not_memLp hf, inhomCurryLp_of_not_memLp fun hg ↦ hf (hg.ae_eq h.symm)]

/-- The sections of the zero function have class `0`. -/
@[simp]
theorem inhomCurryLp_zero : inhomCurryLp p ν (0 : α × β → E) = 0 := by
  ext1 x
  rw [inhomCurryLp_of_memLp (by exact MemLp.zero), Pi.zero_apply]
  exact MemLp.toLp_zero _

/-- The class of the section of a sum is the sum of the classes when both sections are in
`Lᵖ(ν; E)`. -/
theorem inhomCurryLp_add {f g : α × β → E} {x : α} (hf : MemLp (fun y ↦ f (x, y)) p ν)
    (hg : MemLp (fun y ↦ g (x, y)) p ν) :
    inhomCurryLp p ν (f + g) x = inhomCurryLp p ν f x + inhomCurryLp p ν g x := by
  rw [inhomCurryLp_of_memLp (hf.add hg), inhomCurryLp_of_memLp hf, inhomCurryLp_of_memLp hg, ← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ Pi.add_apply _ _ _)

/-- The class of the section of a difference is the difference of the classes when both sections
are in `Lᵖ(ν; E)`. -/
theorem inhomCurryLp_sub {f g : α × β → E} {x : α} (hf : MemLp (fun y ↦ f (x, y)) p ν)
    (hg : MemLp (fun y ↦ g (x, y)) p ν) :
    inhomCurryLp p ν (f - g) x = inhomCurryLp p ν f x - inhomCurryLp p ν g x := by
  rw [inhomCurryLp_of_memLp (hf.sub hg), inhomCurryLp_of_memLp hf, inhomCurryLp_of_memLp hg, ← MemLp.toLp_sub]
  exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ Pi.sub_apply _ _ _)

/-- The class of the section of a negation is the negation of the class. -/
theorem inhomCurryLp_neg (f : α × β → E) (x : α) : inhomCurryLp p ν (-f) x = -inhomCurryLp p ν f x := by
  by_cases hf : MemLp (fun y ↦ f (x, y)) p ν
  · rw [inhomCurryLp_of_memLp hf.neg, inhomCurryLp_of_memLp hf, ← MemLp.toLp_neg]
    exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ Pi.neg_apply _ _)
  · rw [inhomCurryLp_of_not_memLp hf, neg_zero, inhomCurryLp_of_not_memLp]
    exact fun h ↦ hf (memLp_neg_iff.1 h)

/-- The class of the section of a scalar multiple is the scalar multiple of the class when the
section is in `Lᵖ(ν; E)`. -/
theorem inhomCurryLp_const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (c : 𝕜)
    {f : α × β → E} {x : α} (hf : MemLp (fun y ↦ f (x, y)) p ν) :
    inhomCurryLp p ν (c • f) x = c • inhomCurryLp p ν f x := by
  rw [inhomCurryLp_of_memLp (hf.const_smul c), inhomCurryLp_of_memLp hf, ← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (.of_forall fun _ ↦ Pi.smul_apply _ _ _)

/-- The norm of the class of a section in `Lᵖ(ν; E)` is the `Lᵖ(ν)` seminorm of the section. -/
theorem eNorm_inhomCurryLp {f : α × β → E} {x : α} (h : MemLp (fun y ↦ f (x, y)) p ν) :
    ‖inhomCurryLp p ν f x‖ₑ = eLpNorm (fun y ↦ f (x, y)) p ν := by
  rw [inhomCurryLp_of_memLp h, Lp.eNorm_toLp]

omit [MeasurableSpace β] in
/-- The section at `x` of the indicator of `A ⊆ α × β` is the indicator of the section of `A`. -/
private theorem inhom_indicator_section (A : Set (α × β)) (c : E) (x : α) :
    (fun y ↦ A.indicator (fun _ ↦ c) (x, y)) = (Prod.mk x ⁻¹' A).indicator fun _ ↦ c :=
  funext fun _ ↦ (indicator_comp_right (Prod.mk x)).symm

/-- The section classes of `(x, y) ↦ 𝟙_s(x) g(y)` are `𝟙_s g`. -/
@[simp]
theorem inhomCurryLp_indicator_prod_univ {s : Set α} (g : Lp E p ν) :
    inhomCurryLp p ν ((s ×ˢ univ).indicator fun z ↦ g z.2) = s.indicator fun _ ↦ g := by
  ext1 x
  by_cases hx : x ∈ s
  · have hsec : (fun y ↦ (s ×ˢ univ).indicator (fun z : α × β ↦ g z.2) (x, y)) = g :=
      funext fun y ↦ by simp [hx]
    rw [indicator_of_mem hx, inhomCurryLp_of_memLp (hsec.symm ▸ Lp.memLp g)]
    simp only [hsec, Lp.toLp_coeFn]
  · rw [indicator_of_notMem hx, inhomCurryLp_congr (g := 0) (.of_forall fun y ↦ by simp [hx]),
      inhomCurryLp_zero, Pi.zero_apply]

variable [MeasurableSpace α] {μ : Measure α}

/-- Functions that agree almost everywhere for `μ ⊗ ν` have almost everywhere equal section
classes. -/
theorem inhomCurryLp_congr_ae [SFinite ν] {f g : α × β → E} (h : f =ᵐ[μ.prod ν] g) :
    inhomCurryLp p ν f =ᵐ[μ] inhomCurryLp p ν g := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx using inhomCurryLp_congr hx

end Basic

section Measurability

variable [MeasurableSpace α]

/-- For a measurable set `A ⊆ α × β` and a measurable set `S ⊆ β` of finite measure, the class in
`Lᵖ(ν; E)` of the indicator of the truncated section `A_x ∩ S` depends strongly measurably on `x`.
The sets `A` with this property contain the measurable rectangles and are closed under
complements and countable disjoint unions. -/
private theorem inhom_stronglyMeasurable_indicatorConstLp_inter [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S : Set β} (hS : MeasurableSet S) (hνS : ν S ≠ ∞) (c : E) :
    ∀ (A : Set (α × β)) (hA : MeasurableSet A), StronglyMeasurable fun x : α ↦
      indicatorConstLp p ((measurable_prodMk_left (x := x) hA).inter hS)
        (ne_top_of_le_ne_top hνS (measure_mono inter_subset_right)) c := by
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
  · -- The empty set has empty sections.
    convert (stronglyMeasurable_const (b := (0 : Lp E p ν))) using 1
    ext1 x
    exact TauCeti.indicatorConstLp_eq_zero_iff.2 (.inl (by simp))
  · -- A rectangle `B ×ˢ C` has sections `C` over `B` and `∅` elsewhere.
    rintro _ ⟨B, hB, C, hC, rfl⟩
    have hνC : ν (C ∩ S) ≠ ∞ := ne_top_of_le_ne_top hνS (measure_mono inter_subset_right)
    convert (stronglyMeasurable_const (b := indicatorConstLp p (hC.inter hS) hνC c)).indicator
      (s := B) hB using 1
    ext1 x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      congr 1
      rw [mk_preimage_prod_right hx]
    · rw [indicator_of_notMem hx, TauCeti.indicatorConstLp_eq_zero_iff]
      exact .inl (by rw [mk_preimage_prod_right_eq_empty hx, empty_inter, measure_empty])
  · -- The section of a complement is the relative complement in `S` of the section.
    intro A hA hmeas
    convert (stronglyMeasurable_const (b := indicatorConstLp p hS hνS c)).sub hmeas using 1
    ext1 x
    rw [Pi.sub_apply, ← TauCeti.indicatorConstLp_sdiff hS
      ((measurable_prodMk_left (x := x) hA).inter hS) hνS inter_subset_right]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff]
    tauto
  · -- The section of a disjoint union is the disjoint union of the sections.
    intro A hd hA hmeas
    refine stronglyMeasurable_of_tendsto atTop
      (fun n ↦ Finset.stronglyMeasurable_sum (Finset.range n) fun i _ ↦ hmeas i)
      (tendsto_pi_nhds.2 fun x ↦ ?_)
    have hd' : Pairwise (Function.onFun Disjoint fun i ↦ Prod.mk x ⁻¹' A i ∩ S) :=
      fun i j hij ↦ ((hd hij).preimage _).mono inter_subset_left inter_subset_left
    have hU : (Prod.mk x ⁻¹' ⋃ i, A i) ∩ S = ⋃ i, (Prod.mk x ⁻¹' A i ∩ S) := by
      rw [preimage_iUnion, iUnion_inter]
    have hνU : ν (⋃ i, (Prod.mk x ⁻¹' A i ∩ S)) ≠ ∞ := by
      rw [← hU]
      exact ne_top_of_le_ne_top hνS (measure_mono inter_subset_right)
    have hsum := (TauCeti.hasSum_indicatorConstLp hp
      (fun i ↦ (measurable_prodMk_left (hA i)).inter hS) hd' hνU c).tendsto_sum_nat
    -- The limits differ only in how the union of the sections is written, which is `hU`.
    simp only [Finset.sum_apply, hU]
    exact hsum

/-- The section classes of the indicator of a measurable set with finite sections are the
indicator classes of the sections. -/
theorem inhomCurryLp_indicator {A : Set (α × β)} (hA : MeasurableSet A) (c : E) {x : α}
    (hx : ν (Prod.mk x ⁻¹' A) ≠ ∞) :
    inhomCurryLp p ν (A.indicator fun _ ↦ c) x =
      indicatorConstLp p (measurable_prodMk_left hA) hx c := by
  have hmem : MemLp (fun y ↦ A.indicator (fun _ ↦ c) (x, y)) p ν := by
    rw [inhom_indicator_section]
    exact memLp_indicator_const p (measurable_prodMk_left hA).nullMeasurableSet c (.inr hx)
  refine Lp.ext ((coeFn_inhomCurryLp hmem).trans ?_)
  rw [inhom_indicator_section]
  exact indicatorConstLp_coeFn.symm

/-- For a σ-finite `ν` and a measurable set `A ⊆ α × β`, the section classes of the indicator
`𝟙_A c` form a strongly measurable function. Truncating the sections to the sets of an exhaustion
of `β` by sets of finite measure reduces this to the finite case. -/
private theorem stronglyMeasurable_inhomCurryLp_indicator [Fact (1 ≤ p)] (hp : p ≠ ∞) [SigmaFinite ν]
    {A : Set (α × β)} (hA : MeasurableSet A) (c : E) :
    StronglyMeasurable (inhomCurryLp p ν (A.indicator fun _ ↦ c)) := by
  by_cases hc : c = 0
  · rw [hc, indicator_zero, ← Pi.zero_def, inhomCurryLp_zero]
    exact stronglyMeasurable_zero
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set G := {x : α | ν (Prod.mk x ⁻¹' A) < ∞}
  have hG : MeasurableSet G := measurableSet_lt (measurable_measure_prodMk_left hA) measurable_const
  have hS (k : ℕ) : ν (spanningSets ν k) ≠ ∞ := (measure_spanningSets_lt_top ν k).ne
  refine stronglyMeasurable_of_tendsto atTop (fun k ↦
    (inhom_stronglyMeasurable_indicatorConstLp_inter hp (measurableSet_spanningSets ν k) (hS k) c A
      hA).indicator hG) (tendsto_pi_nhds.2 fun x ↦ ?_)
  by_cases hx : x ∈ G
  · simp only [indicator_of_mem hx]
    rw [inhomCurryLp_indicator hA c hx.ne]
    -- The truncations `A_x ∩ S k` exhaust the finite-measure section `A_x`.
    exact TauCeti.tendsto_indicatorConstLp_of_monotone hp
      (fun k ↦ (measurable_prodMk_left hA).inter (measurableSet_spanningSets ν k))
      (fun i j hij ↦ inter_subset_inter_right _ (monotone_spanningSets ν hij))
      (by rw [← inter_iUnion, iUnion_spanningSets, inter_univ]) c
  · simp only [indicator_of_notMem hx]
    rw [inhomCurryLp_of_not_memLp]
    · exact tendsto_const_nhds
    rw [inhom_indicator_section,
      TauCeti.memLp_indicator_const_iff (measurable_prodMk_left hA).nullMeasurableSet hp0 hp]
    exact not_or.2 ⟨hc, not_not.2 (not_lt_top_iff.1 hx)⟩

variable {μ : Measure α}

/-- The `Lᵖ(ν)` distance of the section classes of two functions in `Lᵖ(μ ⊗ ν; E)` is, at almost
every point, the `Lᵖ(ν)` seminorm of the section of their difference. -/
private theorem ae_dist_inhomCurryLp [Fact (1 ≤ p)] [SFinite ν] {f g : α × β → E}
    (hf : MemLp f p (μ.prod ν)) (hg : MemLp g p (μ.prod ν)) :
    ∀ᵐ x ∂μ, dist (inhomCurryLp p ν f x) (inhomCurryLp p ν g x) =
      (eLpNorm (fun y ↦ (f - g) (x, y)) p ν).toReal := by
  filter_upwards [hf.ae_memLp_prod_right, hg.ae_memLp_prod_right] with x hfx hgx
  rw [dist_eq_norm, ← inhomCurryLp_sub hfx hgx, ← toReal_eNorm, eNorm_inhomCurryLp (hfx.sub hgx)]

/-- The functions in `Lᵖ(μ ⊗ ν; E)` whose section classes are almost everywhere strongly
measurable form a closed set: convergence in `Lᵖ(μ ⊗ ν; E)` is convergence in `μ`-measure of
the section classes, by Tonelli's theorem, hence almost everywhere along a subsequence. -/
private theorem isClosed_setOf_aestronglyMeasurable_inhomCurryLp [Fact (1 ≤ p)] [SFinite ν] :
    IsClosed {F : Lp E p (μ.prod ν) | AEStronglyMeasurable (inhomCurryLp p ν ⇑F) μ} := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine IsSeqClosed.isClosed fun F F₀ hF hlim ↦ ?_
  set g : ℕ → α → ℝ≥0∞ := fun n x ↦ eLpNorm (fun y ↦ (⇑(F n) - ⇑F₀) (x, y)) p ν
  have hsub (n : ℕ) : MemLp (⇑(F n) - ⇑F₀) p (μ.prod ν) := (Lp.memLp (F n)).sub (Lp.memLp F₀)
  have hg (n : ℕ) : AEStronglyMeasurable (g n) μ :=
    (hsub n).aestronglyMeasurable.eLpNorm_prod_right
  have hnorm (n : ℕ) :
      eLpNorm (fun x ↦ (g n x).toReal) p μ = eLpNorm (⇑(F n) - ⇑F₀) p (μ.prod ν) := by
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm (hsub n).aestronglyMeasurable]
    refine eLpNorm_congr_eNorm_ae (hg n).aemeasurable.ennreal_toReal.aestronglyMeasurable (hg n) ?_
    filter_upwards [(hsub n).ae_memLp_prod_right] with x hx
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.eLpNorm_ne_top,
      eNorm_eq_self]
  have hr : TendstoInMeasure μ (fun n x ↦ (g n x).toReal) atTop 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm hp0 (by
      simpa only [sub_zero, hnorm] using (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim)
  obtain ⟨ns, -, hns⟩ := hr.exists_seq_tendsto_ae
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hF (ns k)) ?_
  filter_upwards [hns, ae_all_iff.2 fun n ↦ ae_dist_inhomCurryLp (Lp.memLp (F n)) (Lp.memLp F₀)]
    with x hx hdist
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [hdist]
  exact hx

/-- **Measurability of the section map.** For `f ∈ Lᵖ(μ ⊗ ν; E)` with `p` finite and `ν`
σ-finite, the section classes `x ↦ [f (x, ·)]` form an almost everywhere strongly measurable
`Lᵖ(ν; E)`-valued function. -/
theorem MemLp.aestronglyMeasurable_inhomCurryLp [Fact (1 ≤ p)] (hp : p ≠ ∞) [SigmaFinite ν]
    {f : α × β → E} (hf : MemLp f p (μ.prod ν)) :
    AEStronglyMeasurable (inhomCurryLp p ν f) μ := by
  refine MemLp.induction hp (fun f ↦ AEStronglyMeasurable (inhomCurryLp p ν f) μ)
    (fun c A hA _ ↦ (stronglyMeasurable_inhomCurryLp_indicator hp hA c).aestronglyMeasurable)
    (fun f g _ hf hg hf' hg' ↦ (hf'.add hg').congr ?_)
    isClosed_setOf_aestronglyMeasurable_inhomCurryLp
    (fun f g hfg _ hf ↦ hf.congr (inhomCurryLp_congr_ae hfg)) hf
  filter_upwards [hf.ae_memLp_prod_right, hg.ae_memLp_prod_right] with x hfx hgx
  exact (inhomCurryLp_add hfx hgx).symm

/-- **Iterated norm of the section map.** For `f ∈ Lᵖ(μ ⊗ ν; E)`, the `Lᵖ(μ)` seminorm of the
section classes `x ↦ [f (x, ·)]` is the `Lᵖ(μ ⊗ ν)` seminorm of `f`, provided the section
classes are almost everywhere strongly measurable. -/
theorem MemLp.eLpNorm_inhomCurryLp [Fact (1 ≤ p)] [SFinite ν] {f : α × β → E} (hf : MemLp f p (μ.prod ν))
    (hmeas : AEStronglyMeasurable (inhomCurryLp p ν f) μ) :
    eLpNorm (inhomCurryLp p ν f) p μ = eLpNorm f p (μ.prod ν) := by
  rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf.aestronglyMeasurable]
  refine eLpNorm_congr_eNorm_ae hmeas hf.aestronglyMeasurable.eLpNorm_prod_right ?_
  filter_upwards [hf.ae_memLp_prod_right] with x hx
  rw [eNorm_inhomCurryLp hx, eNorm_eq_self]

/-- For `f ∈ Lᵖ(μ ⊗ ν; E)` with `p` finite and `ν` σ-finite, the section classes form an element
of `Lᵖ(μ; Lᵖ(ν; E))`. -/
theorem MemLp.memLp_inhomCurryLp [Fact (1 ≤ p)] (hp : p ≠ ∞) [SigmaFinite ν] {f : α × β → E}
    (hf : MemLp f p (μ.prod ν)) : MemLp (inhomCurryLp p ν f) p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne',
    hf.eLpNorm_inhomCurryLp (hf.aestronglyMeasurable_inhomCurryLp hp)]
  exact hf.eLpNorm_lt_top

end Measurability

end CurryLp

namespace Lp

variable (𝕜 : Type*) {α β : Type*} (E : Type*) [MeasurableSpace α] [MeasurableSpace β]
  [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (μ : Measure α)
  (ν : Measure β)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [SigmaFinite ν]

/-- **Fubini's theorem for Bochner spaces**, isometric part: for a finite exponent `p` and a
σ-finite `ν`, sending `F ∈ Lᵖ(μ ⊗ ν; E)` to the classes of its sections `x ↦ [F (x, ·)]` is a
linear isometry `Lᵖ(μ ⊗ ν; E) → Lᵖ(μ; Lᵖ(ν; E))`. -/
def inhomCurryₗᵢ (hp : p ≠ ∞) : Lp E p (μ.prod ν) →ₗᵢ[𝕜] Lp (Lp E p ν) p μ where
  toFun F := ((Lp.memLp F).memLp_inhomCurryLp hp).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [inhomCurryLp_congr_ae (Lp.coeFn_add F G), (Lp.memLp F).ae_memLp_prod_right,
      (Lp.memLp G).ae_memLp_prod_right] with x hx hF hG
    rw [hx, Pi.add_apply, ← inhomCurryLp_add hF hG]
  map_smul' c F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [inhomCurryLp_congr_ae (Lp.coeFn_smul c F), (Lp.memLp F).ae_memLp_prod_right]
      with x hx hF
    rw [hx, Pi.smul_apply, ← inhomCurryLp_const_smul c hF]
  norm_map' F := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      (Lp.memLp F).eLpNorm_inhomCurryLp ((Lp.memLp F).aestronglyMeasurable_inhomCurryLp hp), Lp.norm_def]

variable {E μ ν}

/-- The image of `F` under `Lp.inhomCurryₗᵢ` is represented by the classes of the sections of `F`. -/
theorem coeFn_inhomCurryₗᵢ (hp : p ≠ ∞) (F : Lp E p (μ.prod ν)) :
    inhomCurryₗᵢ 𝕜 E μ ν hp F =ᵐ[μ] inhomCurryLp p ν F :=
  MemLp.coeFn_toLp ((Lp.memLp F).memLp_inhomCurryLp hp)

/-- **Section formula.** For almost every `x`, the value of `Lp.inhomCurryₗᵢ F` at `x` is represented
by the section `y ↦ F (x, y)`. -/
theorem ae_ae_inhomCurryₗᵢ_apply (hp : p ≠ ∞) (F : Lp E p (μ.prod ν)) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, inhomCurryₗᵢ 𝕜 E μ ν hp F x y = F (x, y) := by
  filter_upwards [coeFn_inhomCurryₗᵢ 𝕜 hp F, (Lp.memLp F).ae_memLp_prod_right] with x hx hFx
  rw [hx]
  exact coeFn_inhomCurryLp hFx
/-- Every indicator class `𝟙_s g` with `g ∈ Lᵖ(ν; E)` is in the image of `Lp.inhomCurryₗᵢ`: it is the
image of the class of `(x, y) ↦ 𝟙_s(x) g(y)`. -/
private theorem indicatorConstLp_mem_range_inhomCurryₗᵢ (hp : p ≠ ∞) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (g : Lp E p ν) :
    indicatorConstLp p hs hμs g ∈ range (inhomCurryₗᵢ 𝕜 E μ ν hp) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  set f := (s ×ˢ univ).indicator fun z : α × β ↦ g z.2
  have hf : AEStronglyMeasurable f (μ.prod ν) :=
    ((Lp.stronglyMeasurable g).comp_measurable measurable_snd).indicator
      (hs.prod MeasurableSet.univ) |>.aestronglyMeasurable
  have hmem : MemLp f p (μ.prod ν) := by
    -- The section seminorms are `𝟙_s ‖g‖`, by Tonelli's theorem.
    have hsec : (fun x ↦ eLpNorm (fun y ↦ f (x, y)) p ν) =
        s.indicator fun _ ↦ eLpNorm g p ν := by
      ext1 x
      by_cases hx : x ∈ s <;> simp [f, hx]
    rw [memLp_iff_eLpNorm_of_ne_zero hp0, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf, hsec,
      eLpNorm_indicator_const hs.nullMeasurableSet hp0 hp, eNorm_eq_self]
    exact ENNReal.mul_lt_top (Lp.eLpNorm_lt_top g)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμs)
  refine ⟨hmem.toLp f, Lp.ext ?_⟩
  filter_upwards [coeFn_inhomCurryₗᵢ 𝕜 hp (hmem.toLp f), inhomCurryLp_congr_ae hmem.coeFn_toLp,
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := g)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, inhomCurryLp_indicator_prod_univ]

/-- `Lp.inhomCurryₗᵢ` is onto when `E` is complete. -/
theorem inhomCurryₗᵢ_surjective [CompleteSpace E] (hp : p ≠ ∞) :
    Function.Surjective (inhomCurryₗᵢ 𝕜 E μ ν hp) := by
  intro G
  refine Lp.induction hp (fun G ↦ G ∈ range (inhomCurryₗᵢ 𝕜 E μ ν hp))
    (fun c s hs hμs ↦ ?_) (fun f g hf hg _ hF hG ↦ ?_)
    (inhomCurryₗᵢ 𝕜 E μ ν hp).isometry.isClosedEmbedding.isClosed_range G
  · rw [Lp.simpleFunc.coe_indicatorConst]
    exact indicatorConstLp_mem_range_inhomCurryₗᵢ 𝕜 hp hs hμs.ne c
  · obtain ⟨F, hF⟩ := hF
    obtain ⟨G, hG⟩ := hG
    exact ⟨F + G, by rw [map_add, hF, hG]⟩

variable (E μ ν) in
/-- **Fubini's theorem for Bochner spaces.** For a finite exponent `1 ≤ p < ∞`, a σ-finite `ν`
and a complete `E`, sending `F ∈ Lᵖ(μ ⊗ ν; E)` to the classes of its sections
`x ↦ [F (x, ·)]` is a linear isometric equivalence `Lᵖ(μ ⊗ ν; E) ≃ Lᵖ(μ; Lᵖ(ν; E))`. -/
def inhomCurryEquiv [CompleteSpace E] (hp : p ≠ ∞) : Lp E p (μ.prod ν) ≃ₗᵢ[𝕜] Lp (Lp E p ν) p μ :=
  LinearIsometryEquiv.ofSurjective (inhomCurryₗᵢ 𝕜 E μ ν hp) (inhomCurryₗᵢ_surjective 𝕜 hp)

/-- `Lp.inhomCurryEquiv` acts as `Lp.inhomCurryₗᵢ`. -/
@[simp]
theorem inhomCurryEquiv_apply [CompleteSpace E] (hp : p ≠ ∞) (F : Lp E p (μ.prod ν)) :
    inhomCurryEquiv 𝕜 E μ ν hp F = inhomCurryₗᵢ 𝕜 E μ ν hp F :=
  congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) F

/-- The inverse of `Lp.inhomCurryEquiv` undoes `Lp.inhomCurryₗᵢ`. -/
@[simp]
theorem inhomCurryEquiv_symm_inhomCurryₗᵢ [CompleteSpace E] (hp : p ≠ ∞) (F : Lp E p (μ.prod ν)) :
    (inhomCurryEquiv 𝕜 E μ ν hp).symm (inhomCurryₗᵢ 𝕜 E μ ν hp F) = F := by
  rw [← inhomCurryEquiv_apply, LinearIsometryEquiv.symm_apply_apply]

/-- `Lp.inhomCurryₗᵢ` undoes the inverse of `Lp.inhomCurryEquiv`. -/
@[simp]
theorem inhomCurryₗᵢ_inhomCurryEquiv_symm [CompleteSpace E] (hp : p ≠ ∞) (G : Lp (Lp E p ν) p μ) :
    inhomCurryₗᵢ 𝕜 E μ ν hp ((inhomCurryEquiv 𝕜 E μ ν hp).symm G) = G := by
  rw [← inhomCurryEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
/-- **Section formula for the inverse.** For `G ∈ Lᵖ(μ; Lᵖ(ν; E))`, for almost every `x` the
value `G x` is represented by the section `y ↦ (Lp.inhomCurryEquiv).symm G (x, y)`. -/
theorem ae_ae_inhomCurryEquiv_symm_apply [CompleteSpace E] (hp : p ≠ ∞) (G : Lp (Lp E p ν) p μ) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, G x y = (inhomCurryEquiv 𝕜 E μ ν hp).symm G (x, y) := by
  have h := ae_ae_inhomCurryₗᵢ_apply 𝕜 hp ((inhomCurryEquiv 𝕜 E μ ν hp).symm G)
  rwa [inhomCurryₗᵢ_inhomCurryEquiv_symm] at h

end Lp
end MeasureTheory
