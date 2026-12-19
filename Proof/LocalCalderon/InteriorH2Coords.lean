module

public import Proof.LocalCalderon.InteriorH2T1
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! Linear maps on `E n` assembled from their values on the coordinate axes. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The continuous linear map with prescribed values on the axes. -/
def ofCoords (c : Fin n → F) : E n →L[ℝ] F :=
  ∑ k, (EuclideanSpace.proj k : E n →L[ℝ] ℝ).smulRight (c k)

theorem ofCoords_apply (c : Fin n → F) (h : E n) : ofCoords c h = ∑ k, h k • c k := by
  simp [ofCoords]

theorem ofCoords_axis (c : Fin n → F) (k : Fin n) : ofCoords c (axis k) = c k := by
  rw [ofCoords_apply]
  simp [axis, Pi.single_apply]

theorem ofCoords_fderiv (L : E n →L[ℝ] F) : ofCoords (fun k => L (axis k)) = L := by
  ext1 h
  rw [ofCoords_apply]
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr h]
  simp [map_sum, axis]

theorem norm_ofCoords_le (c : Fin n → F) : ‖ofCoords c‖ ≤ ∑ k, ‖c k‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have : ‖(EuclideanSpace.proj k : E n →L[ℝ] ℝ)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
    simpa using PiLp.norm_apply_le h k
  simpa using mul_le_mul_of_nonneg_right this (norm_nonneg (c k))

theorem ofCoords_sub (c d : Fin n → F) : ofCoords c - ofCoords d = ofCoords (fun k => c k - d k) := by
  ext1 h
  simp [ofCoords_apply, smul_sub, Finset.sum_sub_distrib]

theorem tendsto_L1_of_L2 {μ : Measure (E n)} [IsFiniteMeasure μ] {f : ℕ → E n → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (f j) μ) (h : Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x, ‖f j x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hexp : (0 : ℝ) ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by norm_num
  have hc : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)
  have h2 : Tendsto (fun j => eLpNorm (f j) 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const h (Or.inr hc)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun j => bot_le) fun j => ?_
  rw [← eLpNorm_one_eq_lintegral_eNorm (hm j)]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := f j) (p := 1) (q := 2) (by norm_num) (hm j)

theorem weak_limit {v : E n → ℂ} (hv : MemLp v 2 volume) {w : ℕ → E n → ℂ}
    (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hwv : Tendsto (fun j => eLpNorm (fun x => w j x - v x) 2 volume) atTop (𝓝 0))
    {K : Set (E n)} (hK : IsCompact K) {g : Fin n → E n → ℂ}
    (hg : ∀ k, MemLp (g k) 2 (volume.restrict K))
    (hgl : ∀ k, Tendsto (fun j => eLpNorm (fun x => d1 (w j) k x - g k x) 2 (volume.restrict K))
      atTop (𝓝 0)) (V : TopologicalSpace.Opens (E n)) (hV : (V : Set (E n)) ⊆ K) :
    TauCeti.HasWeakFDerivOn volume V v (fun x => ofCoords fun k => g k x) := by
  have hfin : IsFiniteMeasure (volume.restrict (V : Set (E n))) :=
    ⟨by simpa using (measure_mono hV).trans_lt hK.measure_lt_top⟩
  have hle : volume.restrict (V : Set (E n)) ≤ volume.restrict K := Measure.restrict_mono hV le_rfl
  have hgV : ∀ k, Integrable (g k) (volume.restrict (V : Set (E n))) := fun k =>
    ((hg k).mono_measure hle).integrable (by norm_num)
  refine TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub (l := atTop) (u := w)
    (U := fun j x => fderiv ℝ (w j) x) ?_ ?_ (fun j => ((hw j).contDiffOn (s := (V : Set (E n)))
      |>.of_le (by exact_mod_cast le_top)).hasWeakFDerivOn_fderiv) ?_ ?_
  · exact (hv.locallyIntegrable (by norm_num)).locallyIntegrableOn _
  · intro h
    refine IntegrableOn.locallyIntegrableOn ?_
    show Integrable (fun x => ofCoords (fun k => g k x) h) (volume.restrict (V : Set (E n)))
    simp_rw [ofCoords_apply]
    exact integrable_finsetSum _ fun k _ => (hgV k).smul _
  · exact tendsto_L1_of_L2 (μ := volume.restrict (V : Set (E n))) (f := fun j x => w j x - v x)
      (fun j => (((hw j).continuous.aestronglyMeasurable).sub hv.aestronglyMeasurable).mono_measure
        Measure.restrict_le_self) (tendsto_restrict hwv _)
  · have hk : ∀ k, Tendsto (fun j => ∫⁻ x in (V : Set (E n)), ‖d1 (w j) k x - g k x‖ₑ) atTop (𝓝 0) :=
      fun k => tendsto_L1_of_L2 (μ := volume.restrict (V : Set (E n)))
        (f := fun j x => d1 (w j) k x - g k x)
        (fun j => ((contDiff_d1_top (hw j) k).continuous.aestronglyMeasurable).sub
          (hgV k).aestronglyMeasurable)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hgl k) (fun j => bot_le)
          fun j => eLpNorm_mono_measure _ hle)
    have hsum := tendsto_finsetSum Finset.univ fun k _ => hk k
    rw [Finset.sum_const_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun j => bot_le)
      fun j => ?_
    have hmeas : ∀ k, AEMeasurable (fun x => ‖d1 (w j) k x - g k x‖ₑ) (volume.restrict (V : Set (E n))) :=
      fun k => (((contDiff_d1_top (hw j) k).continuous.aestronglyMeasurable).sub
        (hgV k).aestronglyMeasurable).enorm
    rw [← lintegral_finsetSum' _ fun k _ => hmeas k]
    refine lintegral_mono fun x => ?_
    have e : fderiv ℝ (w j) x - ofCoords (fun k => g k x) = ofCoords (fun k => d1 (w j) k x - g k x) := by
      rw [← ofCoords_sub]
      congr 1
      exact (ofCoords_fderiv (fderiv ℝ (w j) x)).symm
    rw [e, ← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (norm_ofCoords_le _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => norm_nonneg _]
    exact le_of_eq (Finset.sum_congr rfl fun k _ => ofReal_norm _)

end LocalCalderon.Thm21.IH
