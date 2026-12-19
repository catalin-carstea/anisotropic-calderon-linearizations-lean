module

public import Proof.LocalCalderon.GlobalT12NormalIntegral
import Proof.LocalCalderon.ENodeE1Slice
import Mathlib

/-! # T12: integrate the vertical estimate in the transverse variable -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

/-- In a product collar, the existing local values and the full vertical derivative control
the values up to the lower face. The interior band belongs to the same collar. -/
theorem memLp_of_normal_slice {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    (ν : Measure D) [ν.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    {U : Set D} (hU : IsOpen U) {u g : ℝ × D → ℝ}
    (h : TauCeti.HasWeakLineDerivOn ((volume : Measure ℝ).prod ν)
      ⟨Ioo 0 r ×ˢ U, isOpen_Ioo.prod hU⟩ u g (1, 0))
    (hg : MemLp g 2 (((volume : Measure ℝ).prod ν).restrict (Ioo 0 r ×ˢ U)))
    (hu : MemLp u 2 (((volume : Measure ℝ).prod ν).restrict (Ioo (r / 2) r ×ˢ U))) :
    MemLp u 2 (((volume : Measure ℝ).prod ν).restrict (Ioo 0 r ×ˢ U)) := by
  let μI := (volume : Measure ℝ).restrict (Ioo 0 r)
  let μB := (volume : Measure ℝ).restrict (Ioo (r / 2) r)
  let νU := ν.restrict U
  have hprodI : μI.prod νU = ((volume : Measure ℝ).prod ν).restrict (Ioo 0 r ×ˢ U) :=
    Measure.prod_restrict _ _
  have hprodB : μB.prod νU = ((volume : Measure ℝ).prod ν).restrict (Ioo (r / 2) r ×ˢ U) :=
    Measure.prod_restrict _ _
  have hgm : MemLp g 2 (μI.prod νU) := hprodI ▸ hg
  have hum : MemLp u 2 (μB.prod νU) := hprodB ▸ hu
  have hgi : Integrable (fun p => (g p)^2) (μI.prod νU) :=
    (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).1 hgm
  have hui : Integrable (fun p => (u p)^2) (μB.prod νU) :=
    (memLp_two_iff_integrable_sq hum.aestronglyMeasurable).1 hum
  have heval := LocalCalderon.Thm21.E12.e12_slice_weak volume ν (isOpen_Ioo.prod hU)
    h.locallyIntegrableOn h.locallyIntegrableOn_deriv
    (LocalCalderon.Thm21.E12.e12_prodId_of_weak volume ν h)
  have hslice : ∀ᵐ y ∂νU,
      Integrable (fun t => (u (t, y))^2) μI ∧
      (∫ t, (u (t, y))^2 ∂μI) ≤
        4 * (∫ t, (u (t, y))^2 ∂μB) + 8 * r^2 * (∫ t, (g (t, y))^2 ∂μI) := by
    filter_upwards [ae_restrict_of_ae heval, ae_restrict_mem hU.measurableSet, hgi.prod_left_ae,
      hui.prod_left_ae, hgm.aestronglyMeasurable.prod_swap.prodMk_left] with y hy hyU hgy huy hmeas
    have hset : {x : ℝ | (x, y) ∈ Ioo 0 r ×ˢ U} = Ioo 0 r := by
      ext x
      simp [hyU]
    have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 r, isOpen_Ioo⟩
        (fun x => u (x, y)) (fun x => g (x, y)) 1 := by
      convert hy using 2
      exact hset.symm
    exact normal_interval_integrable_sq hr hweak ((memLp_two_iff_integrable_sq hmeas).2 hgy) huy
  have hm : AEStronglyMeasurable u (μI.prod νU) := hprodI ▸ h.locallyIntegrableOn.aestronglyMeasurable
  rw [← hprodI, memLp_two_iff_integrable_sq hm]
  refine (integrable_prod_iff' (hm.pow 2)).2 ⟨hslice.mono fun _ hy => hy.1, ?_⟩
  have hmajor := (hui.integral_prod_right.const_mul 4).add
    (hgi.integral_prod_right.const_mul (8 * r^2))
  refine hmajor.mono' ?_ (hslice.mono fun y hy => ?_)
  · exact (hm.pow 2).norm.prod_swap.integral_prod_right'
  · change ‖∫ t, ‖(u (t, y))^2‖ ∂μI‖ ≤
      4 * (∫ t, (u (t, y))^2 ∂μB) + 8 * r^2 * (∫ t, (g (t, y))^2 ∂μI)
    have hn (t : ℝ) : ‖(u (t, y))^2‖ = (u (t, y))^2 := by simp
    simp_rw [hn]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => sq_nonneg (u (t, y)))]
    exact hy.2

end LocalCalderon.Global.T12
