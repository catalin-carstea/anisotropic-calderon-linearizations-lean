/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 as described in the Tau Ceti LICENSE.

Adapted from the pinned Tau Ceti sources at 38eb8b2de5379f07b2aea8747ab644d8f6f3aef9:
TauCeti/Analysis/Sobolev/WeakDeriv/Bilinear/Holder.lean
TauCeti/Analysis/Calculus/LineDeriv/Bilinear.lean

This local module exposes only the L² pairing needed by the weighted annulus
test and uses the existing compiled dependencies.
-/
module
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.Holder
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

public section
open MeasureTheory Filter Set TopologicalSpace Metric TauCeti
open scoped Convolution ContDiff ENNReal Topology
namespace LocalCalderon.Thm21.Geom.Trace

variable {E F G H : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Ω : Opens E} {v : E}

private theorem hasWeakLineDerivOn_bilin_convolution (B : F →L[ℝ] G →L[ℝ] H)
    {U U' : E → F} {V V' : E → G}
    (hf : HasWeakLineDerivOn μ Ω U U' v) (hg : HasWeakLineDerivOn μ Ω V V' v)
    (hU : LocallyIntegrable U μ) (hU' : LocallyIntegrable U' μ)
    (hV : LocallyIntegrable V μ) (hV' : LocallyIntegrable V' μ)
    {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) {W : Opens E}
    (hsupp : ∀ x ∈ (W : Set E), ∀ y ∈ tsupport ρ, x - y ∈ Ω) :
    HasWeakLineDerivOn μ W
      (fun x => B ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V) x))
      (fun x => B ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U') x)
        ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V) x) +
        B ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x)
          ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V') x)) v := by
  let u := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U
  let u' := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U'
  let w := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V
  let w' := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] V'
  have huc : Continuous u := hρc.continuous_convolution_left
    _ hρ.continuous hU
  have hu'c : Continuous u' := hρc.continuous_convolution_left
    _ hρ.continuous hU'
  have hwc : Continuous w := hρc.continuous_convolution_left
    _ hρ.continuous hV
  have hw'c : Continuous w' := hρc.continuous_convolution_left
    _ hρ.continuous hV'
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((B.continuous₂.comp (huc.prodMk hwc)).locallyIntegrable.locallyIntegrableOn _)
    (((B.continuous₂.comp (hu'c.prodMk hwc)).add
      (B.continuous₂.comp (huc.prodMk hw'c))).locallyIntegrable.locallyIntegrableOn _) ?_
  intro x hx
  have hud := hf.hasLineDerivAt_convolution_right hU
    _ hρ hρc x (hsupp x hx)
  have hwd := hg.hasLineDerivAt_convolution_right hV
    _ hρ hρc x (hsupp x hx)
  rw [convolution_flip, convolution_flip] at hud hwd
  rw [HasLineDerivAt] at hud hwd ⊢
  simpa only [Function.comp_apply, zero_smul, add_zero] using
    (B.hasFDerivAt.comp_hasDerivAt 0 hud).clm_apply hwd

/-- The bilinear weak Leibniz rule at finite Hölder exponents. Neither factor is assumed
classically differentiable. Each factor and its derivative may carry their own exponents; only
the three products in the identity need Hölder triples. The targets include `1`. -/
private theorem hasWeakLineDerivOn_bilin_of_memLp (B : F →L[ℝ] G →L[ℝ] H)
    {p p' q q' r r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ p')] [Fact (1 ≤ q)] [Fact (1 ≤ q')]
    [Fact (1 ≤ r)] [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)]
    [ENNReal.HolderTriple p q r] [ENNReal.HolderTriple p' q r₁] [ENNReal.HolderTriple p q' r₂]
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤) (hq : q ≠ ⊤) (hq' : q' ≠ ⊤)
    {f f' : E → F} {g g' : E → G}
    (hf : HasWeakLineDerivOn μ Ω f f' v) (hg : HasWeakLineDerivOn μ Ω g g' v)
    (hfp : MemLp f p (μ.restrict Ω)) (hf'p : MemLp f' p' (μ.restrict Ω))
    (hgq : MemLp g q (μ.restrict Ω)) (hg'q : MemLp g' q' (μ.restrict Ω)) :
    HasWeakLineDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B (f' x) (g x) + B (f x) (g' x)) v := by
  let _ : CompleteSpace F := hf.completeSpace
  let _ : CompleteSpace G := hg.completeSpace
  -- Zero extensions provide global Lp inputs for the native approximate identity.
  have hΩm := Ω.isOpen.measurableSet.nullMeasurableSet (μ := μ)
  have hU := (memLp_indicator_iff_restrict hΩm).2 hfp
  have hU' := (memLp_indicator_iff_restrict hΩm).2 hf'p
  have hV := (memLp_indicator_iff_restrict hΩm).2 hgq
  have hV' := (memLp_indicator_iff_restrict hΩm).2 hg'q
  -- Work locally, where the kernels stay inside the domain and the measure is finite.
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  have hWΩ' : (W : Set E) ⊆ Ω := subset_closure.trans hWΩ
  have hWμ : μ (W : Set E) < ⊤ := (measure_mono subset_closure).trans_lt hWc.measure_lt_top
  let _ : IsFiniteMeasure (μ.restrict (W : Set E)) := isFiniteMeasure_restrict.2 hWμ.ne
  have hle : μ.restrict (W : Set E) ≤ μ.restrict (Ω : Set E) := Measure.restrict_mono hWΩ' le_rfl
  have hlim := ((B.memLp_of_bilin r hfp hgq).mono_measure hle).integrable (Fact.out : 1 ≤ r)
  have hlim₁ := ((B.memLp_of_bilin r₁ hf'p hgq).mono_measure hle).integrable (Fact.out : 1 ≤ r₁)
  have hlim₂ := ((B.memLp_of_bilin r₂ hfp hg'q).mono_measure hle).integrable (Fact.out : 1 ≤ r₂)
  obtain ⟨φ, hφ, hsupp⟩ :=
    ContDiffBump.exists_seq_sub_tsupport_subset (μ := μ) hWc (Ω.isOpen.mem_nhdsSet.2 hWΩ)
  let u := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator f)
  let u' := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator f')
  let w := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator g)
  let w' := fun n => (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] ((Ω : Set E).indicator g')
  have hweak (n : ℕ) : HasWeakLineDerivOn μ W (fun x => B (u n x) (w n x))
      (fun x => B (u' n x) (w n x) + B (u n x) (w' n x)) v :=
    hasWeakLineDerivOn_bilin_convolution B hf.indicator hg.indicator
      (hU.locallyIntegrable Fact.out) (hU'.locallyIntegrable Fact.out)
      (hV.locallyIntegrable Fact.out) (hV'.locallyIntegrable Fact.out)
      (φ n).contDiff_normed (φ n).hasCompactSupport_normed
      (fun x hx ↦ hsupp n x (subset_closure hx))
  have hUae := hU.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hU'ae := hU'.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hVae := hV.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have hV'ae := hV'.coeFn_toLp_indicator_restrict W.isOpen.measurableSet hWΩ'
  have h₁ := B.tendsto_setLIntegral_enorm_bilin_normedBump_sub (r := r₁) hp' hq hU' hV hφ hWμ
    hU'ae hVae
  have h₂ := B.tendsto_setLIntegral_enorm_bilin_normedBump_sub (r := r₂) hp hq' hU hV' hφ hWμ
    hUae hV'ae
  -- The derivative error is bounded by the sum of the two product errors.
  have hm₁ (n : ℕ) : AEStronglyMeasurable (fun x => B (u' n x) (w n x) - B (f' x) (g x))
      (μ.restrict (W : Set E)) :=
    (B.continuous₂.comp_aestronglyMeasurable₂
      ((Lp.aestronglyMeasurable _).congr (normedBumpLp_ae_eq_convolution hp' (φ n) hU')).restrict
      ((Lp.aestronglyMeasurable _).congr (normedBumpLp_ae_eq_convolution hq (φ n) hV)).restrict).sub
        hlim₁.aestronglyMeasurable
  exact hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub (IntegrableOn.locallyIntegrableOn hlim)
    (IntegrableOn.locallyIntegrableOn (hlim₁.add hlim₂)) hweak
    (B.tendsto_setLIntegral_enorm_bilin_normedBump_sub (r := r) hp hq hU hV hφ hWμ hUae hVae)
    (tendsto_setLIntegral_enorm_add_sub hm₁ h₁ h₂)

/-- The local bilinear rule at exponent two, as needed for a weighted weak
test with a square-integrable value and directional derivative. -/
theorem weak_bilinear_pairing (B : F →L[ℝ] G →L[ℝ] H)
    {f f' : E → F} {g g' : E → G}
    (hf : HasWeakLineDerivOn μ Ω f f' v) (hg : HasWeakLineDerivOn μ Ω g g' v)
    (hfp : ∀ K, IsCompact K → K ⊆ Ω → MemLp f 2 (μ.restrict K))
    (hf'p : ∀ K, IsCompact K → K ⊆ Ω → MemLp f' 2 (μ.restrict K))
    (hgq : ∀ K, IsCompact K → K ⊆ Ω → MemLp g 2 (μ.restrict K))
    (hg'q : ∀ K, IsCompact K → K ⊆ Ω → MemLp g' 2 (μ.restrict K)) :
    HasWeakLineDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B (f' x) (g x) + B (f x) (g' x)) v := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  rw [hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWΩ
  have hWΩ' : (W : Set E) ⊆ Ω := subset_closure.trans hWΩ
  have hμ : μ.restrict (W : Set E) ≤ μ.restrict (closure (W : Set E)) :=
    Measure.restrict_mono_set μ subset_closure
  exact hasWeakLineDerivOn_bilin_of_memLp (r := 1) (r₁ := 1) (r₂ := 1) B
    (by simp) (by simp) (by simp) (by simp) (hf.mono hWΩ') (hg.mono hWΩ')
    ((hfp _ hWc hWΩ).mono_measure hμ) ((hf'p _ hWc hWΩ).mono_measure hμ)
    ((hgq _ hWc hWΩ).mono_measure hμ) ((hg'q _ hWc hWΩ).mono_measure hμ)

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.weak_bilinear_pairing
