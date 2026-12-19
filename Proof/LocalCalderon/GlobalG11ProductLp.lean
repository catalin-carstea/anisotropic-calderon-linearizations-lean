module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! The (L^2) section representative, using the approximation argument in Tau Ceti's
MeasureTheory/Function/Lp/Curry.lean at 38eb8b2de5379f07b2aea8747ab644d8f6f3aef9. -/

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  [SFinite μ] [SFinite ν]

theorem simple_rows_aestronglyMeasurable (f : SimpleFunc X (Lp ℂ 2 ν)) :
    AEStronglyMeasurable (fun z : X × Y => f z.1 z.2) (μ.prod ν) := by
  classical
  have he : (fun z : X × Y => f z.1 z.2) =
      fun z => ∑ v ∈ f.range, ((f ⁻¹' {v}) ×ˢ (univ : Set Y)).indicator (fun z => v z.2) z := by
    funext z
    rw [Finset.sum_eq_single (f z.1)]
    · simp
    · intro v _ hv
      simp [hv, Ne.symm hv]
    · exact fun hn => False.elim (hn (f.mem_range_self _))
  rw [he]
  have hm (v : Lp ℂ 2 ν) :
      AEStronglyMeasurable (((f ⁻¹' {v}) ×ˢ (univ : Set Y)).indicator (fun z => v z.2)) (μ.prod ν) :=
    (Lp.aestronglyMeasurable v).comp_snd.indicator ((f.measurableSet_fiber v).prod MeasurableSet.univ)
  induction f.range using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
  | insert v s hv ih =>
    simp only [Finset.sum_insert hv]
    exact (hm v).add ih

theorem lp_of_rows {a : X × Y → ℂ} (ha : AEStronglyMeasurable a (μ.prod ν))
    {b : X → Lp ℂ 2 ν} (hb : MemLp b 2 μ) (he : ∀ᵐ x ∂μ, (fun y => a (x, y)) =ᵐ[ν] b x) :
    ∃ ha₂ : MemLp a 2 (μ.prod ν), ‖ha₂.toLp a‖ = ‖hb.toLp b‖ := by
  have hI : Integrable (fun z => ‖a z‖ ^ 2) (μ.prod ν) := by
    apply (integrable_prod_iff (ha.norm.pow 2)).2
    refine ⟨he.mono (fun x hx => ((Lp.memLp (b x)).integrable_norm_pow (by norm_num : 2 ≠ 0)).congr
      (hx.symm.mono fun y hy => by
        change ‖b x y‖ ^ 2 = ‖a (x, y)‖ ^ 2
        rw [hy])), ?_⟩
    have hnorm := (memLp_two_iff_integrable_sq_norm hb.aestronglyMeasurable).1 hb
    refine hnorm.congr (he.mono fun x hx => ?_)
    calc
      ‖b x‖ ^ 2 = ∫ y, ‖b x y‖ ^ 2 ∂ν := (Lp.integral_norm_sq_eq_norm_sq _).symm
      _ = ∫ y, ‖‖a (x, y)‖ ^ 2‖ ∂ν := integral_congr_ae (hx.mono fun y hy => by simp [hy])
  have ha₂ := (memLp_two_iff_integrable_sq_norm ha).2 hI
  refine ⟨ha₂, ?_⟩
  have hnorm₁ : ∫ z, ‖a z‖ ^ 2 ∂(μ.prod ν) = ‖ha₂.toLp a‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (ha₂.coeFn_toLp.symm.mono fun z hz => congrArg (fun w : ℂ => ‖w‖ ^ 2) hz)
  have hnorm₂ : ∫ x, ‖b x‖ ^ 2 ∂μ = ‖hb.toLp b‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hb.coeFn_toLp.symm.mono fun x hx => congrArg (fun w : Lp ℂ 2 ν => ‖w‖ ^ 2) hx)
  have hh : ∫ z, ‖a z‖ ^ 2 ∂(μ.prod ν) = ∫ x, ‖b x‖ ^ 2 ∂μ := by
    rw [integral_prod _ hI]
    refine integral_congr_ae (he.mono fun x hx => ?_)
    change (∫ y, ‖a (x, y)‖ ^ 2 ∂ν) = ‖b x‖ ^ 2
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hx.mono fun y hy => congrArg (fun w : ℂ => ‖w‖ ^ 2) hy)
  nlinarith only [norm_nonneg (ha₂.toLp a), norm_nonneg (hb.toLp b), hnorm₁.symm.trans (hh.trans hnorm₂)]

/-- A square-integrable field of (L^2) rows has a jointly square-integrable representative. -/
theorem exists_joint_rep [SeparableSpace (Lp ℂ 2 ν)] {b : X → Lp ℂ 2 ν} (hb : MemLp b 2 μ) :
    ∃ a : X × Y → ℂ, MemLp a 2 (μ.prod ν) ∧
      ∀ᵐ x ∂μ, (fun y => a (x, y)) =ᵐ[ν] b x := by
  let H := Lp ℂ 2 ν
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let v := hb.aestronglyMeasurable.mk b
  have hvm : Measurable v := hb.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hv : MemLp v 2 μ := hb.ae_eq hb.aestronglyMeasurable.ae_eq_mk
  let s := fun j => SimpleFunc.approxOn v hvm (range v ∪ {0}) 0 (by simp) j
  have hs : ∀ j, MemLp (s j) 2 μ := fun j => SimpleFunc.memLp_approxOn_range hvm hv j
  have hlim : Tendsto (fun j => (hs j).toLp (s j)) atTop (𝓝 (hv.toLp v)) :=
    SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hvm hv
  let u (j : ℕ) (p : X × Y) := s j p.1 p.2
  have hum (j : ℕ) : AEStronglyMeasurable (u j) (μ.prod ν) := simple_rows_aestronglyMeasurable (s j)
  have hu (j : ℕ) : MemLp (u j) 2 (μ.prod ν) :=
    (lp_of_rows (hum j) (hs j) (Eventually.of_forall fun _ => EventuallyEq.rfl)).choose
  let U := fun j => (hu j).toLp (u j)
  have hc (i j : ℕ) : dist (U i) (U j) = dist ((hs i).toLp (s i)) ((hs j).toLp (s j)) := by
    have hrows : ∀ᵐ x ∂μ, (fun y => u i (x, y) - u j (x, y)) =ᵐ[ν]
        ((s i x - s j x : H) : Y → ℂ) :=
      Eventually.of_forall fun x => (Lp.coeFn_sub (s i x) (s j x)).symm
    have hsij : MemLp (fun x => s i x - s j x) 2 μ := (hs i).sub (hs j)
    obtain ⟨hl, he⟩ := lp_of_rows ((hum i).sub (hum j)) hsij hrows
    rw [dist_eq_norm, dist_eq_norm,
      ← MemLp.toLp_sub (hu i) (hu j), ← MemLp.toLp_sub (hs i) (hs j)]
    exact he
  have cU : CauchySeq U := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 hlim.cauchySeq) ε hε
    exact ⟨N, fun i hi j hj => (hc i j).trans_lt (hN i hi j hj)⟩
  obtain ⟨a, halim⟩ := cauchySeq_tendsto_of_complete cU
  obtain ⟨ϕ, hϕ, haϕ⟩ := (tendstoInMeasure_of_tendsto_Lp halim).exists_seq_tendsto_ae
  have hpt : ∀ x, Tendsto (fun j => s j x) atTop (𝓝 (v x)) := fun x =>
    SimpleFunc.tendsto_approxOn hvm (by simp) (subset_closure (by simp))
  have heu : ∀ᵐ z ∂μ.prod ν, ∀ j, U (ϕ j) z = u (ϕ j) z :=
    ae_all_iff.2 fun j => (hu (ϕ j)).coeFn_toLp
  have hU : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Tendsto (fun j => u (ϕ j) (x, y)) atTop (𝓝 (a (x, y))) := by
    apply Measure.ae_ae_of_ae_prod (p := fun z => Tendsto (fun j => u (ϕ j) z) atTop (𝓝 (a z)))
    filter_upwards [haϕ, heu] with z hz he
    simpa only [← he] using hz
  refine ⟨a, Lp.memLp a, ?_⟩
  filter_upwards [hU, hb.aestronglyMeasurable.ae_eq_mk] with x hx he
  obtain ⟨ψ, hψ, hl⟩ := (tendstoInMeasure_of_tendsto_Lp ((hpt x).comp hϕ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hx, hl] with y hy hy'
  rw [he]
  exact tendsto_nhds_unique (hy.comp hψ.tendsto_atTop) hy'

end LocalCalderon.Global.G11
