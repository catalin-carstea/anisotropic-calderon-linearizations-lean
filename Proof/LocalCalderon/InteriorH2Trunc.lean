module

public import Proof.LocalCalderon.InteriorH2Stage2
import Mathlib

/-! Truncation of the data of a weak identity. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem weakAt_indicator {m : E n → Matrix (Fin n) (Fin n) ℝ} {v G : E n → ℂ} {H : Fin n → E n → ℂ}
    {ψ : E n → ℂ} {S : Set (E n)} (hψS : tsupport ψ ⊆ S) (h : WeakAt m v G H ψ) :
    WeakAt m (S.indicator v) (S.indicator G) (fun i => S.indicator (H i)) ψ := by
  unfold WeakAt at h ⊢
  have e1 : ∫ y, S.indicator v y * ∑ i, ∑ k, d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i y =
      ∫ y, v y * ∑ i, ∑ k, d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · simp [hy]
    · have : y ∉ tsupport ψ := fun h' => hy (hψS h')
      have h0 := Zt_zero_off (m := m) this
      unfold Zt at h0
      simp [hy, h0]
  have e2 : ∫ y, S.indicator G y * ψ y = ∫ y, G y * ψ y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · simp [hy]
    · have : y ∉ tsupport ψ := fun h' => hy (hψS h')
      have : ψ y = 0 := image_eq_zero_of_notMem_tsupport this
      simp [hy, this]
  have e3 : ∫ y, ∑ i, S.indicator (H i) y * d1 ψ i y = ∫ y, ∑ i, H i y * d1 ψ i y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · simp [hy]
    · have hn : y ∉ tsupport ψ := fun h' => hy (hψS h')
      have : ∀ i, d1 ψ i y = 0 := fun i => d1_eq_zero_of_ev (notMem_tsupport_iff_eventuallyEq.1 hn) i
      simp [hy, this]
  rw [e1, e2, e3]; exact h

theorem memLp_ind_mul {K : Set (E n)} (hK : IsCompact K) {c w : E n → ℂ} (hc : Continuous c)
    (hw : MemLp w 2 (volume.restrict K)) :
    MemLp (K.indicator (fun x => c x * w x)) 2 volume := by
  rw [memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet]
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine hw.of_le_mul (c := B) (hc.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)

theorem memLp_ind {K : Set (E n)} (hK : IsCompact K) {w : E n → ℂ}
    (hw : MemLp w 2 (volume.restrict K)) : MemLp (K.indicator w) 2 volume :=
  (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hw

end LocalCalderon.Thm21.IH
