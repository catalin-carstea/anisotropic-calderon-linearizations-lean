module
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib

-- Adapted from TauCeti/Analysis/Calculus/Deriv/CountableLevels.lean (Tau Ceti)

/-! # E1 support: derivatives vanish almost everywhere on countably many levels

For `f : E → ℝ` on a finite-dimensional space, `fderiv f = 0` almost everywhere on the
preimage of a countable set of values inside an open set on which `f` is continuous.  The
one-dimensional case is the isolation of level points with nonzero derivative; the general case
follows by disintegration of Haar measure along lines. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter
open scoped Topology

/-- Points of a level set of a function on `ℝ` with nonzero derivative are countable. -/
theorem e12_countable_level_deriv (f : ℝ → ℝ) (c : ℝ) :
    {t | f t = c ∧ deriv f t ≠ 0}.Countable := by
  refine (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete <|
    isDiscrete_iff_nhdsNE.2 fun t ⟨_, hderiv⟩ ↦ ?_
  have hne : ∀ᶠ u in 𝓝[≠] t, f u ≠ c := by
    rw [← Filter.not_frequently]
    exact fun h ↦ hderiv (deriv_zero_of_frequently_const h)
  exact Filter.inf_principal_eq_bot.2 (hne.mono fun _ hu h ↦ hu h.1)

theorem e12_countable_levels_deriv (f : ℝ → ℝ) {S : Set ℝ} (hS : S.Countable) :
    {t | f t ∈ S ∧ deriv f t ≠ 0}.Countable := by
  refine (hS.biUnion (fun c _ ↦ e12_countable_level_deriv f c)).mono fun t ht ↦ ?_
  exact mem_iUnion.mpr ⟨f t, mem_iUnion.mpr ⟨ht.1, ⟨rfl, ht.2⟩⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem e12_measurableSet_open_preimage {U : Set E} (hU : IsOpen U) {f : E → ℝ}
    (hf : ContinuousOn f U) {S : Set ℝ} (hS : S.Countable) :
    MeasurableSet {x | x ∈ U ∧ f x ∈ S} := by
  have : {x | x ∈ U ∧ f x ∈ S} = ⋃ c ∈ S, (U \ (U ∩ f ⁻¹' {c}ᶜ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨hx, hS⟩; exact ⟨f x, hS, hx, fun h => h.2 rfl⟩
    · rintro ⟨c, hc, hx, h⟩
      refine ⟨hx, ?_⟩
      by_cases hfc : f x = c
      · exact hfc ▸ hc
      · exact absurd ⟨hx, hfc⟩ h
  rw [this]
  exact MeasurableSet.biUnion hS fun c _ =>
    hU.measurableSet.diff (hf.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl).measurableSet

/-- Directional version. -/
theorem e12_ae_fderiv_apply_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContinuousOn f U) {S : Set ℝ} (hS : S.Countable) (v : E) :
    ∀ᵐ x ∂μ, x ∈ U → f x ∈ S → fderiv ℝ f x v = 0 := by
  let A : Set E := {x | x ∈ U ∧ f x ∈ S} ∩ {x | fderiv ℝ f x v ≠ 0}
  have hA : MeasurableSet A := by
    refine (e12_measurableSet_open_preimage hU hf hS).inter ?_
    exact (measurableSet_eq_fun (measurable_fderiv_apply_const ℝ f v)
      measurable_const).compl
  let L : ℝ →ₗ[ℝ] E := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v).toLinearMap
  have key : ∀ y : E, ∀ᵐ t ∂(volume : Measure ℝ), y + L t ∈ Aᶜ := by
    intro y
    have hc := e12_countable_levels_deriv (fun t : ℝ => f (y + t • v)) hS
    filter_upwards [hc.ae_notMem volume] with t ht
    intro hmem
    apply ht
    have hL : L t = t • v := by simp [L]
    rw [hL] at hmem
    obtain ⟨⟨_, hS'⟩, hne⟩ := hmem
    refine ⟨hS', ?_⟩
    have hd : DifferentiableAt ℝ f (y + t • v) := by
      by_contra hnd
      exact hne (by simp [fderiv_zero_of_not_differentiableAt hnd])
    have hline : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have := (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv
    simp only [Function.comp_def] at this
    rw [this]; exact hne
  have := ae_mem_of_ae_add_linearMap_mem L (volume : Measure ℝ) μ hA.compl key
  filter_upwards [this] with x hx hxU hxS
  by_contra hne
  exact hx ⟨⟨hxU, hxS⟩, hne⟩

/-- **Level sets.** The derivative vanishes almost everywhere on the preimage of a countable set
of values, inside an open set where the function is continuous. -/
theorem e12_ae_fderiv_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : ContinuousOn f U) {S : Set ℝ} (hS : S.Countable) :
    ∀ᵐ x ∂μ, x ∈ U → f x ∈ S → fderiv ℝ f x = 0 := by
  let b := Module.finBasis ℝ E
  have h := ae_all_iff.2 fun i => e12_ae_fderiv_apply_eq_zero μ hU hf hS (b i)
  filter_upwards [h] with x hx hxU hxS
  apply ContinuousLinearMap.coe_injective
  exact b.ext fun i => by simpa using hx i hxU hxS

end LocalCalderon.Thm21.E12
