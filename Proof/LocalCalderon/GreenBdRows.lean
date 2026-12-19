module

public import Proof.LocalCalderon.GreenBdGreenOperator
import Proof.LocalCalderon.GreenBdWeakEvaluation
import Proof.LocalCalderon.GreenBdDuality
import Proof.LocalCalderon.InteriorH2
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter TauCeti _root_.Metric
open LocalCalderon.Thm21.GK0
open TauCeti.MeasureTheory
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

/-- Integrating a continuous kernel on a separated compact rectangle against
integrable data gives a continuous function of the observation point. -/
theorem continuousOn_block_integral {W B : Set (E n)} (hW : IsOpen W) (hB : IsCompact B)
    {g : P n → ℂ} (hg : ContinuousOn g (W ×ˢ B)) {f : E n → ℂ}
    (hf : Integrable f (volume.restrict B)) :
    ContinuousOn (fun x => ∫ z in B, g (x, z) * f z) W := by
  intro x hx
  obtain ⟨t, ht, htx⟩ := Metric.isOpen_iff.mp hW x hx
  let A := closedBall x (t / 2)
  have hAW : A ⊆ W := (closedBall_subset_ball (by linarith : t / 2 < t)).trans htx
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x (t / 2)).prod hB).exists_bound_of_continuousOn
    (hg.mono (prod_mono hAW Subset.rfl))
  have hAn : ∀ᶠ a in 𝓝[W] x, a ∈ A :=
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds x (half_pos ht))
  have hrow (a : E n) (ha : a ∈ W) := hg.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun z => (a, z)) B (W ×ˢ B) from fun z hz => ⟨ha, hz⟩)
  apply continuousWithinAt_of_dominated (bound := fun z => M * ‖f z‖)
  · exact (Filter.Eventually.mono (self_mem_nhdsWithin (s := W))) fun a ha =>
      ((hrow a ha).aestronglyMeasurable hB.measurableSet).mul hf.aestronglyMeasurable
  · exact hAn.mono fun a ha => (ae_restrict_mem hB.measurableSet).mono fun z hz =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM (a, z) ⟨ha, hz⟩) (norm_nonneg _))
  · exact hf.norm.const_mul M
  · exact (ae_restrict_mem hB.measurableSet).mono fun z hz =>
      ((hg.comp (continuous_id.prodMk continuous_const).continuousOn
        (show MapsTo (fun a => (a, z)) W (W ×ˢ B) from fun a ha => ⟨ha, hz⟩)) x hx).mul
        continuousWithinAt_const

/-- Left evaluation turns a block operator bound into a row bound. No
regularity for the derivative of a kernel row is needed. -/
theorem green_row_of_block (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G g : P n → ℂ} (hG : GreenKernel L U G)
    (hg : g =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G)
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ R > 0, ∃ D ≥ (0 : ℝ), ∀ {W : Opens (E n)} (hWU : W ≤ U)
      {B : Set (E n)} (hB : IsCompact B) (hBU : B ⊆ U) (hWB : Disjoint (W : Set (E n)) B)
      (hgc : ContinuousOn g ((W : Set (E n)) ×ˢ B))
      {x : E n} (hx : x ∈ K) {r : ℝ} (hr : r ∈ Ioo 0 R) (hxW : closedBall x r ⊆ W)
      {M : ℝ} (hM : 0 ≤ M)
      (hblock : ∀ f : E n → ℂ, MemLp f 2 volume → (∀ z ∉ B, f z = 0) →
        lpNorm (kernelOp U G f) 2 (volume.restrict (ball x r)) ≤ M * lpNorm f 2 volume),
      eLpNorm (fun z => g (x, z)) 2 (volume.restrict B) ≤
        ENNReal.ofReal (D * r ^ (-(n : ℝ) / 2) * M) := by
  obtain ⟨R, hR, D, hD, hest⟩ := veryWeak_compact_evaluation hn hL hK hKU
  refine ⟨R, hR, D, hD, ?_⟩
  intro W hWU B hB hBU hWB hgc x hx r hr hxW M hM hblock
  have hxW' : x ∈ W := hxW (mem_closedBall_self hr.1.le)
  let : IsFiniteMeasure ((volume : Measure (E n)).restrict B) :=
    isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  have hrowC : ContinuousOn (fun z => g (x, z)) B :=
    hgc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => show (x, z) ∈ (W : Set (E n)) ×ˢ B from ⟨hxW', hz⟩)
  obtain ⟨N, hN⟩ := hB.exists_bound_of_continuousOn hrowC
  have hrow : MemLp (fun z => g (x, z)) 2 (volume.restrict B) :=
    MemLp.of_bound (hrowC.aestronglyMeasurable hB.measurableSet) N
      ((ae_restrict_mem hB.measurableSet).mono hN)
  have hcoef : 0 ≤ D * r ^ (-(n : ℝ) / 2) := mul_nonneg hD (Real.rpow_nonneg hr.1.le _)
  apply row_l2_of_evaluation hrow (mul_nonneg hcoef hM)
  intro f hf
  let f₀ := B.indicator f
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hB.measurableSet.nullMeasurableSet).2 hf
  have hf₀zero : ∀ z ∉ B, f₀ z = 0 := fun z hz => indicator_of_notMem hz f
  let u := kernelOp U G f₀
  let v := fun a => ∫ z in B, g (a, z) * f z
  have hv : ContinuousOn v W := continuousOn_block_integral W.isOpen hB hgc
    (hf.integrable (by norm_num))
  have hsol := (green_solOp hG hB hBU).sol f₀ ⟨hf₀, hf₀zero⟩
  have hu : VeryWeakSol L W u 0 := by
    refine ⟨l2Loc_mono hsol.1 hWU, ?_⟩
    intro φ hφ hφc hs
    rw [hsol.2 φ hφ hφc (hs.trans hWU)]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    apply integral_eq_zero_of_ae
    exact .of_forall fun z => by
      change f₀ z * φ z = 0
      by_cases hz : z ∈ W
      · rw [hf₀zero z (fun hh => disjoint_left.mp hWB hz hh), zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hs h)), mul_zero]
  have heq : u =ᵐ[volume.restrict (W : Set (E n))] v := by
    apply (kernelOp_ae_eq_block hWU hBU hg hf₀zero).symm.trans
    exact .of_forall fun a => integral_congr_ae ((ae_restrict_mem hB.measurableSet).mono
      fun z hz => congrArg (g (a, z) * ·) (indicator_of_mem hz f))
  have hp := eqOn_preciseRepresentative_of_continuousOn W.isOpen
    (l2Loc_locallyIntegrableOn W.isOpen hu.1) heq hv
  have heval := hest x hx r hr hWU hxW hu
  change ‖prep u x‖ + _ ≤ _ at heval
  rw [show prep u x = v x from hp hxW'] at heval
  have hmem : MemLp u 2 (volume.restrict (ball x r)) :=
    (hu.1 (closedBall x r) hxW (isCompact_closedBall _ _)).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)
  rw [int_sq_eq_gen hmem, Real.sqrt_sq ENNReal.toReal_nonneg] at heval
  have hn₀ : lpNorm f₀ 2 volume = (eLpNorm f 2 (volume.restrict B)).toReal := by
    change (eLpNorm f₀ 2 volume).toReal = _
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hB.measurableSet.nullMeasurableSet]
  calc
    ‖v x‖ ≤ D * r ^ (-(n : ℝ) / 2) * lpNorm u 2 (volume.restrict (ball x r)) :=
      (le_add_of_nonneg_right (mul_nonneg hr.1.le (norm_nonneg _))).trans heval
    _ ≤ (D * r ^ (-(n : ℝ) / 2) * M) * (eLpNorm f 2 (volume.restrict B)).toReal := by
      rw [← hn₀, mul_assoc (D * r ^ (-(n : ℝ) / 2)) M]
      exact mul_le_mul_of_nonneg_left (hblock f₀ hf₀ hf₀zero) hcoef

end LocalCalderon.Thm21.GB
