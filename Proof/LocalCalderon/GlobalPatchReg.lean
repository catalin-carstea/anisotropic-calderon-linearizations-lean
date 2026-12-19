module

public import Proof.LocalCalderon.GlobalPatchVolume
import Mathlib

/-! # G1' : regularity of the patch read-outs of the coefficients -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section Reg

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

theorem GP.patchMeasure_ac_restrict (g : Metric n M) (c : CoordPatch n M) :
    volume.restrict (c.U : Set (E n)) ≪ GP.patchMeasure g c := by
  intro A hA
  rw [GP.patchMeasure_eq_zero_iff] at hA
  rwa [Measure.restrict_apply' c.U.isOpen.measurableSet]

theorem GP.aestronglyMeasurable_comp {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {f : M → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (f ∘ c.φ) (volume.restrict (c.U : Set (E n))) := by
  have h1 : AEStronglyMeasurable f ((GP.patchMeasure g c).map c.φ) := by
    rw [← GP.restrict_eq_map hμ c]; exact hf.mono_measure Measure.restrict_le_self
  exact (h1.comp_aemeasurable (GP.aemeasurable_phi g c)).mono_ac (GP.patchMeasure_ac_restrict g c)

theorem GP.lInfLoc {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {q : M → ℂ} (hq : MemLp q ⊤ μ) :
    LInfLoc (c.U : Set (E n)) (q ∘ c.φ) := by
  intro K hK hKc
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖q x‖ ≤ C := ⟨_, ae_le_lpNorm_exponent_top hq⟩
  have hae : ∀ᵐ y ∂(volume.restrict (c.U : Set (E n))), ‖q (c.φ y)‖ ≤ C := by
    have := (ae_patch n M) hμ c (fun x => ‖q x‖ ≤ C)
    exact this.1 (ae_restrict_of_ae hC)
  refine memLp_top_of_bound ?_ C ?_
  · exact (GP.aestronglyMeasurable_comp hμ c hq.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hK le_rfl)
  · exact ae_restrict_of_ae_restrict_of_subset hK hae

theorem GP.l2Loc {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {f : M → ℂ} (hf : MemLp f 2 μ) :
    L2Loc (c.U : Set (E n)) (f ∘ c.φ) := by
  intro K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x0, hx0, hmin⟩ := hKc.exists_isMinOn hne ((GP.jg_continuousOn g c).mono hK)
  have hδ := GP.jg_pos g c (hK hx0)
  set δ := Thm21.Jg (pullMetric g c.φ) x0 with hδdef
  have hfν : MemLp f 2 ((GP.patchMeasure g c).map c.φ) := by
    rw [← GP.restrict_eq_map hμ c]; exact hf.mono_measure Measure.restrict_le_self
  have h1 : MemLp (f ∘ c.φ) 2 (GP.patchMeasure g c) :=
    (memLp_map_measure_iff hfν.aestronglyMeasurable (GP.aemeasurable_phi g c)).1 hfν
  have h2 : MemLp (f ∘ c.φ) 2 (ENNReal.ofReal δ⁻¹ • GP.patchMeasure g c) :=
    h1.smul_measure ENNReal.ofReal_ne_top
  refine h2.mono_measure ?_
  rw [Measure.le_iff']
  intro A
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hKc.measurableSet,
    GP.patchMeasure, withDensity_apply', Measure.restrict_restrict' c.U.isOpen.measurableSet]
  have h3 : ENNReal.ofReal δ * volume (A ∩ K) ≤
      ∫⁻ y in A ∩ (c.U : Set (E n)), ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) := by
    calc ENNReal.ofReal δ * volume (A ∩ K) = ∫⁻ y in A ∩ K, ENNReal.ofReal δ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ y in A ∩ K, ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) := by
          refine lintegral_mono_ae ?_
          refine ae_restrict_of_ae_restrict_of_subset (inter_subset_right (s := A)) ?_
          refine ae_restrict_of_forall_mem hKc.measurableSet fun x hx => ?_
          exact ENNReal.ofReal_le_ofReal (hmin hx)
      _ ≤ _ := lintegral_mono_set (inter_subset_inter_right _ hK)
  calc volume (A ∩ K) = ENNReal.ofReal δ⁻¹ * (ENNReal.ofReal δ * volume (A ∩ K)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hδ.le), inv_mul_cancel₀ hδ.ne']
        simp
    _ ≤ _ := by gcongr

theorem patch_regularity : patch_regularityStmt n M := by
  intro _ _ _ _ _ _ g μ hμ c A hA q f hq hf
  exact ⟨fun i => GP.pullForm_contDiffOn c hA i, GP.lInfLoc hμ c hq, GP.l2Loc hμ c hf⟩

end Reg

end LocalCalderon.Global
