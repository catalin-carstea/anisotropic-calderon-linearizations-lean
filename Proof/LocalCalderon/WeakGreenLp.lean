module

public import Proof.LocalCalderon.Volume
public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.WeakGreenChart
import Mathlib

/-! `L²` bookkeeping for the weak Green formula: transfer of `L²` from chart targets to the
compact manifold (`memLp_of_localL2`), and closure properties of `LocalL2`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section LocalL2Algebra

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F]

theorem localL2_of_continuousOn {D : Set (E n)} {f : E n → F} (hf : ContinuousOn f D) :
    LocalL2 D f := by
  intro K hKD hK
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKD)
  exact MemLp.of_bound ((hf.mono hKD).aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall hC))

theorem LocalL2.add {D : Set (E n)} {f g : E n → F} (hf : LocalL2 D f) (hg : LocalL2 D g) :
    LocalL2 D (fun y => f y + g y) := fun K hK hKc => (hf K hK hKc).add (hg K hK hKc)

theorem LocalL2.sub {D : Set (E n)} {f g : E n → F} (hf : LocalL2 D f) (hg : LocalL2 D g) :
    LocalL2 D (fun y => f y - g y) := fun K hK hKc => (hf K hK hKc).sub (hg K hK hKc)

theorem LocalL2.sum {ι : Type*} (s : Finset ι) {D : Set (E n)} {f : ι → E n → F}
    (hf : ∀ i ∈ s, LocalL2 D (f i)) : LocalL2 D (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro K _ _
    simpa using (MemLp.zero : MemLp (fun _ : E n => (0 : F)) 2 (volume.restrict K))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    intro K hK hKc
    have := (h1 K hK hKc).add (h2 K hK hKc)
    simpa [Finset.sum_insert ha, Pi.add_def] using this

theorem LocalL2.smul_continuousOn {D : Set (E n)} {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    {c : E n → 𝕜} {f : E n → F} (hc : ContinuousOn c D) (hf : LocalL2 D f) :
    LocalL2 D (fun y => c y • f y) := by
  intro K hKD hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKD)
  refine (hf K hKD hK).of_le_mul (c := C) ?_ ?_
  · exact ((hc.mono hKD).aestronglyMeasurable hK.measurableSet).smul (hf K hKD hK).aestronglyMeasurable
  · refine (ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall fun y hy => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)

end LocalL2Algebra

section ChartTransfer

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- `L^q` on a compact part of the chart target gives `L^q` of the pulled back function on the
corresponding part of the manifold. -/
theorem MetricVolume.memLp_restrict_chart {F : Type*} [NormedAddCommGroup F]
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {K : Set (E (m + 1))} (hK : IsCompact K) (hKT : K ⊆ (extChartAt (𝓡∂ (m + 1)) p).target)
    {f : M → F} {q : ℝ≥0∞}
    (hf : MemLp (fun y => f ((extChartAt (𝓡∂ (m + 1)) p).symm y)) q (volume.restrict K)) :
    MemLp f q (μ.restrict ((extChartAt (𝓡∂ (m + 1)) p).source ∩
      (extChartAt (𝓡∂ (m + 1)) p) ⁻¹' K)) := by
  set e := extChartAt (𝓡∂ (m + 1)) p with he
  have hS : MeasurableSet e.source := measurableSet_extChartAt_source p
  have hKm : MeasurableSet K := hK.measurableSet
  have hmap : (μ.restrict (e.source ∩ e ⁻¹' K)).map e =
      (volume.restrict K).withDensity (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det)) := by
    have h1 := hμ p
    have h2 : ((μ.restrict e.source).map e).restrict K =
        (μ.restrict (e ⁻¹' K ∩ e.source)).map e := by
      rw [Measure.restrict_map_of_aemeasurable ((continuousOn_extChartAt (I := 𝓡∂ (m + 1)) p).aemeasurable hS) hKm,
        Measure.restrict_restrict' hS]
    have h1' : (μ.restrict e.source).map e =
        (volume.restrict e.target).withDensity
          (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det)) := h1
    rw [h1', restrict_withDensity hKm, Measure.restrict_restrict hKm,
      inter_eq_left.mpr hKT] at h2
    rw [inter_comm]; exact h2.symm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((coeff_det_continuousOn g p).mono hKT)
  have hle : (volume.restrict K).withDensity
      (fun y => ENNReal.ofReal (Real.sqrt (coeff g p y).det)) ≤
      ENNReal.ofReal C • volume.restrict K := by
    rw [← withDensity_const]
    refine withDensity_mono ?_
    refine (ae_restrict_iff' hKm).mpr (Eventually.of_forall fun y hy => ?_)
    exact ENNReal.ofReal_le_ofReal (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hC y hy)
  have hf' : MemLp (fun y => f (e.symm y)) q
      ((μ.restrict (e.source ∩ e ⁻¹' K)).map e) := by
    rw [hmap]
    exact hf.of_measure_le_smul ENNReal.ofReal_ne_top hle
  have hae : AEMeasurable e (μ.restrict (e.source ∩ e ⁻¹' K)) :=
    ((continuousOn_extChartAt (I := 𝓡∂ (m + 1)) p).aemeasurable hS).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  have h3 := (memLp_map_measure_iff hf'.aestronglyMeasurable hae).mp hf'
  refine h3.ae_eq ?_
  refine ae_restrict_of_ae_restrict_of_subset (inter_subset_left : e.source ∩ e ⁻¹' K ⊆ e.source) ?_
  exact ae_restrict_of_forall_mem hS fun x hx => by simp [e.left_inv hx]

theorem memLp_biUnion {ι α F : Type*} [NormedAddCommGroup F] {_ : MeasurableSpace α} {μ : Measure α}
    {f : α → F} {q : ℝ≥0∞} (W : ι → Set α) (hW : ∀ i, MemLp f q (μ.restrict (W i)))
    (t : Finset ι) : MemLp f q (μ.restrict (⋃ i ∈ t, W i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact ((hW a).add_measure ih).mono_measure (Measure.restrict_union_le _ _)

/-- **`L²` from the charts.** On a compact manifold, a function which is `L²` on compact subsets
of every chart target (up to the face) is `L²` for any measure with `MetricVolume`. -/
theorem MetricVolume.memLp_two_of_localL2 [CompactSpace M] {F : Type*} [NormedAddCommGroup F]
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) {f : M → F}
    (h : ∀ p : M, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun y => f ((extChartAt (𝓡∂ (m + 1)) p).symm y))) :
    MemLp f 2 μ := by
  have hpt : ∀ p : M, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall ((extChartAt (𝓡∂ (m + 1)) p) p) r ∩ range (𝓡∂ (m + 1)) ⊆
        (extChartAt (𝓡∂ (m + 1)) p).target := by
    intro p
    obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
    have hpO : (extChartAt (𝓡∂ (m + 1)) p) p ∈ O := by
      have := mem_extChartAt_target (I := 𝓡∂ (m + 1)) p
      rw [hOT] at this; exact this.1
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO _ hpO
    refine ⟨r / 2, half_pos hr, ?_⟩
    rw [hOT]
    exact inter_subset_inter_left _ ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrO)
  choose r hr hrT using hpt
  let K : M → Set (E (m + 1)) := fun p =>
    Metric.closedBall ((extChartAt (𝓡∂ (m + 1)) p) p) (r p) ∩ range (𝓡∂ (m + 1))
  have hK : ∀ p, IsCompact (K p) := fun p =>
    (isCompact_closedBall _ _).inter_right (𝓡∂ (m + 1)).isClosed_range
  let V : M → Set M := fun p => (extChartAt (𝓡∂ (m + 1)) p).source ∩
    (extChartAt (𝓡∂ (m + 1)) p) ⁻¹' Metric.ball ((extChartAt (𝓡∂ (m + 1)) p) p) (r p)
  have hVo : ∀ p, IsOpen (V p) := fun p =>
    (continuousOn_extChartAt (I := 𝓡∂ (m + 1)) p).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓡∂ (m + 1)) p) Metric.isOpen_ball
  have hpV : ∀ p, p ∈ V p := fun p =>
    ⟨mem_extChartAt_source p, Metric.mem_ball_self (hr p)⟩
  have hVK : ∀ p, V p ⊆ (extChartAt (𝓡∂ (m + 1)) p).source ∩
      (extChartAt (𝓡∂ (m + 1)) p) ⁻¹' K p := by
    intro p x hx
    refine ⟨hx.1, Metric.ball_subset_closedBall hx.2, ?_⟩
    exact extChartAt_target_subset_range p ((extChartAt (𝓡∂ (m + 1)) p).map_source hx.1)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover V (fun p _ => (hVo p).mem_nhds (hpV p))
  have hmem : MemLp f 2 (μ.restrict (⋃ p ∈ t, V p)) :=
    memLp_biUnion V (fun p => ((hμ.memLp_restrict_chart p (hK p) (hrT p) (h p (K p) (hrT p) (hK p))).mono_measure
      (Measure.restrict_mono (hVK p) le_rfl))) t
  have := hmem.mono_measure (μ := μ.restrict (⋃ p ∈ t, V p)) (ν := μ.restrict univ)
    (Measure.restrict_mono ht.2 le_rfl)
  simpa using this

end ChartTransfer

end LocalCalderon
