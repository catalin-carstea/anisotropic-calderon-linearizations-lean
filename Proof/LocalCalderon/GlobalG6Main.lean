module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalG6Chart
public import Proof.LocalCalderon.GlobalG6Forcing
import Mathlib
import Proof.LocalCalderon.H10Forward
import Proof.LocalCalderon.H10Frame
import Proof.LocalCalderon.WeakGreenChart

/-! **G6.** Weak Dirichlet solutions with `L²` source have weak second partials in every chart
and zero trace: `H2Trace u Du 0`. Each chart equation is put in divergence form with the
forcing of `GlobalG6Forcing`, and the complex core of `GlobalG6CoreC` (flat-boundary `H²`
regularity of Tau Ceti) gives the second partials. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G6
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section inv
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ∞ω} {n : ℕ}

-- Adapted from Proof/LocalCalderon/CollarD1Tools.lean (anisotropic-calderon-linearizations)
theorem g6_contDiffOn_det {M : X → Matrix (Fin n) (Fin n) ℝ} {s : Set X}
    (hM : ∀ i j, ContDiffOn ℝ k (fun z => M z i j) s) :
    ContDiffOn ℝ k (fun z => (M z).det) s := by
  simp_rw [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  have : ContDiffOn ℝ k (fun z => ∏ i, M z (σ i) i) s := contDiffOn_prod fun i _ => hM _ _
  simpa [Units.smul_def] using this.const_smul ((Equiv.Perm.sign σ : ℤ) : ℝ)

-- Adapted from Proof/LocalCalderon/CollarD1Tools.lean (anisotropic-calderon-linearizations)
theorem g6_contDiffOn_adjugate {M : X → Matrix (Fin n) (Fin n) ℝ} {s : Set X}
    (hM : ∀ i j, ContDiffOn ℝ k (fun z => M z i j) s) (i j : Fin n) :
    ContDiffOn ℝ k (fun z => (M z).adjugate i j) s := by
  simp_rw [Matrix.adjugate_apply]
  refine g6_contDiffOn_det fun a b => ?_
  simp only [Matrix.updateRow_apply]
  by_cases h : a = j
  · simp only [h, ite_true]; exact contDiffOn_const
  · simpa [h] using hM a b

-- Adapted from Proof/LocalCalderon/CollarD1Tools.lean (anisotropic-calderon-linearizations)
theorem g6_contDiffOn_inv_entry {M : X → Matrix (Fin n) (Fin n) ℝ} {s : Set X}
    (hM : ∀ i j, ContDiffOn ℝ k (fun z => M z i j) s) (hdet : ∀ z ∈ s, (M z).det ≠ 0)
    (l m : Fin n) : ContDiffOn ℝ k (fun z => (M z)⁻¹ l m) s := by
  have h1 : (fun z => (M z)⁻¹ l m) = fun z => (M z).det⁻¹ * (M z).adjugate l m := by
    funext z
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv']
  rw [h1]
  exact ((g6_contDiffOn_det hM).inv hdet).mul (g6_contDiffOn_adjugate hM l m)

end inv

section Chart

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

theorem chart_aesm {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {f : M → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun y => f ((extChartAt J p).symm y))
      (volume.restrict (extChartAt J p).target) := by
  have h1 : AEMeasurable (extChartAt J p).symm (volume.restrict (extChartAt J p).target) :=
    (continuousOn_extChartAt_symm (I := J) p).aemeasurable
      (measurableSet_extChartAt_target (n := m + 1) p)
  have h2 : AEStronglyMeasurable (fun y => hf.mk f ((extChartAt J p).symm y))
      (volume.restrict (extChartAt J p).target) :=
    hf.stronglyMeasurable_mk.aestronglyMeasurable.comp_aemeasurable h1
  refine h2.congr ?_
  exact (hμ.ae_iff_chart p (fun x => hf.mk f x = f x)).1 (ae_restrict_of_ae hf.ae_eq_mk.symm)

theorem localL2_chart_of_memLp {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (p : M) {F : M → ℂ} (hF : MemLp F 2 μ) :
    LocalL2 (extChartAt J p).target (fun y => F ((extChartAt J p).symm y)) := by
  intro K hKT hK
  obtain ⟨Λ, -, mK, hmK, hb⟩ := exists_chart_bounds g p hK hKT
  have hKm := hK.measurableSet
  have hle := lintegral_chart_le_ae hμ p hKm hKT (c := mK) (fun y hy => (hb y hy).2.1)
    (F := fun x => ‖F x‖ₑ ^ 2) (hF.aestronglyMeasurable.eNorm.pow_const 2)
  have hfin : ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ < ⊤ := by
    have := (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hF.aestronglyMeasurable).1 hF
    simpa [ENNReal.rpow_two] using this
  refine memLp_two_of_lintegral ((chart_aesm hμ p hF.aestronglyMeasurable).mono_measure
    (Measure.restrict_mono hKT le_rfl)) ?_
  have h0 : ENNReal.ofReal mK ≠ 0 := by simpa using hmK
  exact ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hfin).ne h0

theorem localL2_chart_mul_top {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (p : M) {q : M → ℂ} (hq : MemLp q ⊤ μ) {U : E (m + 1) → ℂ}
    (hU : LocalL2 (extChartAt J p).target U) :
    LocalL2 (extChartAt J p).target (fun y => q ((extChartAt J p).symm y) * U y) := by
  intro K hKT hK
  set C := (eLpNormEssSup q μ).toReal
  have hfin : eLpNormEssSup q μ ≠ ⊤ := by
    have := hq.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at this
    · exact this.ne
    · exact hq.aestronglyMeasurable
  have hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := q) (μ := μ)] with x hx
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hfin hx
  have hbK := chart_ae hμ p hKT hb
  have hQm : AEStronglyMeasurable (fun y => q ((extChartAt J p).symm y)) (volume.restrict K) :=
    (chart_aesm hμ p hq.aestronglyMeasurable).mono_measure (Measure.restrict_mono hKT le_rfl)
  have hUK := hU K hKT hK
  refine MemLp.of_le_mul (c := C) hUK (hQm.mul hUK.aestronglyMeasurable) ?_
  filter_upwards [hbK] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem sqrtDet_contDiffOn (g : Metric (m + 1) M) (p : M) :
    ContDiffOn ℝ ∞ (fun y => Real.sqrt (coeff g p y).det) (extChartAt J p).target :=
  (g6_contDiffOn_det fun a b => coeff_contDiffOn g p a b).sqrt fun _ hy =>
    (coeff_det_pos g p hy).ne'

theorem coeffInv_contDiffOn (g : Metric (m + 1) M) (p : M) (i j : Fin (m + 1)) :
    ContDiffOn ℝ ∞ (fun y => (coeff g p y)⁻¹ i j) (extChartAt J p).target :=
  g6_contDiffOn_inv_entry (fun a b => coeff_contDiffOn g p a b)
    (fun _ hy => (coeff_det_pos g p hy).ne') i j

/-- Second partials in one chart. -/
theorem chart_second {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) {u : M → ℂ}
    {Du : Form (m + 1) M} {F : M → ℂ} (hF : MemLp F 2 μ) (h : WeakDirichlet g μ A q u Du F)
    (p : M) (i j : Fin (m + 1)) :
    ∃ w, WeakPartial (extChartAt J p).target j
      (fun y => Du ((extChartAt J p).symm y) (frame p y i)) w := by
  obtain ⟨O, hO, hT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  obtain ⟨hU, hD, hb⟩ := h.1 p
  have hJd := sqrtDet_contDiffOn g p
  have hgi := coeffInv_contDiffOn g p
  have hα : ∀ i, ContDiffOn ℝ ∞ (fun y => A ((extChartAt J p).symm y) (frame p y i))
      (extChartAt J p).target := hA p
  have hQU := localL2_chart_mul_top hμ p hq hU
  have hFc := localL2_chart_of_memLp hμ p hF
  have heqC := fun (φ : E (m + 1) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ (extChartAt J p).target) (hpos : ∀ y ∈ tsupport φ, 0 < y 0) =>
    chart_weakEq hμ h.2 p hφ hc hs hpos
  rw [hT] at hU hD hb hJd hgi hα hQU hFc heqC ⊢
  obtain ⟨hG, heq⟩ := forcing_eq hO hU hD hJd hgi hα hQU hFc heqC
  refine core_complex hO hU hD hb (a := fun y => Real.sqrt (coeff g p y).det • Matrix.transpose (coeff g p y)⁻¹)
    (fun a b => ?_) (fun y hy => ?_) hG (fun φ hφ hc hs => ?_) i j
  · simpa [Matrix.smul_apply, Matrix.transpose_apply] using (hJd.mul (hgi b a)).of_le (by simp)
  · have hy' : y ∈ (extChartAt J p).target := hT ▸ hy
    exact ((coeff_posDef g p hy').inv.transpose).smul
      (Real.sqrt_pos.2 (coeff_det_pos g p hy'))
  · simpa [Matrix.smul_apply, Matrix.transpose_apply] using heq φ hφ hc hs

theorem h2Trace_of_weakDirichlet_succ [CompactSpace M] {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : MemLp q ⊤ μ) {u : M → ℂ} {Du : Form (m + 1) M} {F : M → ℂ} (hF : MemLp F 2 μ)
    (h : WeakDirichlet g μ A q u Du F) : H2Trace u Du 0 := by
  intro p
  obtain ⟨hU, hD, hb⟩ := h.1 p
  refine ⟨hU, fun i => ⟨hD i, fun j => chart_second hμ hA hq hF h p i j⟩, ?_⟩
  have h0 : ∀ x : M, mfderiv J 𝓘(ℝ, ℂ) (0 : M → ℂ) x = 0 := fun x => mfderiv_const
  intro φ hφ hc hs
  have e := hb φ hφ hc hs
  simp only [Pi.zero_apply, sub_zero]
  refine e.trans ?_
  congr 2
  funext y
  congr 1
  erw [h0]
  exact (sub_zero _).symm

end Chart

/-- **G6.** -/
theorem h2Trace_of_weakDirichlet {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] :
    LocalCalderon.Global.h2Trace_of_weakDirichletStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A hA q hq u Du F hF h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact h2Trace_of_weakDirichlet_succ hμ hA hq hF h

end LocalCalderon.G6
