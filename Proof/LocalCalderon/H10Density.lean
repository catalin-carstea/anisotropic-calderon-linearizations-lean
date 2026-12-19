module

public import Proof.LocalCalderon.H10Forward
public import Proof.LocalCalderon.H10Assembly
import Mathlib

/-! # Measurability of `H¹₀` data and membership in `H` from smooth density

`H1Zero` data have measurable jets (chart readings transfer back to `M`). If smooth zero-trace
functions approximate them in energy, their jets lie in `H`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section Def

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M]

/-- **Density of smooth zero-trace functions in `H¹₀`**: every `H1Zero` pair is the energy
limit of smooth functions vanishing on `∂M`. -/
def SmoothDensity (g : Metric n M) (μ : Measure M) : Prop :=
  ∀ (u : M → ℂ) (Du : Form n M), H1Zero u Du →
    ∃ v : ℕ → M → ℂ,
      (∀ k, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ (v k) ∧ EqOn (v k) 0 ((𝓡∂ n).boundary M)) ∧
      Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (‖v k x - u x‖ ^ 2 +
        formNormSq g (fun x => dform (n := n) (v k) x - Du x) x) ∂μ) atTop (𝓝 0)

end Def

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

/-- Measurability transfers back from a chart. -/
theorem h10_aestronglyMeasurable_of_chart {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) (p : M) {K : Set (E (m + 1))} (hK : MeasurableSet K)
    (hKT : K ⊆ (extChartAt J p).target)
    (hS : MeasurableSet ((extChartAt J p).source ∩ extChartAt J p ⁻¹' K))
    {F : Type*} [NormedAddCommGroup F] {f : M → F}
    (hf : AEStronglyMeasurable (fun y => f ((extChartAt J p).symm y)) (volume.restrict K)) :
    AEStronglyMeasurable f (μ.restrict ((extChartAt J p).source ∩ extChartAt J p ⁻¹' K)) := by
  set e := extChartAt J p with he
  set S := e.source ∩ e ⁻¹' K
  have hSm : MeasurableSet e.source := measurableSet_extChartAt_source (n := m + 1) p
  have hTm : MeasurableSet e.target := measurableSet_extChartAt_target (n := m + 1) p
  have hea : AEMeasurable e (μ.restrict e.source) := (continuousOn_extChartAt p).aemeasurable hSm
  have h1 : AEStronglyMeasurable (fun x => hf.mk _ (e x)) (μ.restrict S) :=
    ((StronglyMeasurable.aestronglyMeasurable hf.stronglyMeasurable_mk).comp_aemeasurable
      hea).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)
  refine h1.congr ?_
  have h2 : ∀ᵐ y ∂(volume.restrict e.target), y ∈ K → f (e.symm y) = hf.mk _ y :=
    ae_restrict_of_ae ((ae_restrict_iff' hK).1 hf.ae_eq_mk)
  have h3 : ∀ᵐ y ∂(volume.restrict e.target),
      (fun x => x ∈ S → hf.mk _ (e x) = f x) (e.symm y) := by
    filter_upwards [h2, ae_restrict_mem hTm] with y hy hyT
    intro hS'
    have hyK : y ∈ K := by
      have := hS'.2
      simp only [mem_preimage, e.right_inv hyT] at this
      exact this
    simp only [e.right_inv hyT]
    exact (hy hyK).symm
  have h4 := (hμ.ae_iff_chart p (fun x => x ∈ S → hf.mk _ (e x) = f x)).2 h3
  have h5 := (ae_restrict_iff' hSm).1 h4
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [h5] with x hx hxS
  exact hx hxS.1 hxS

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M) {μ : Measure M}

/-- The jets of `H¹₀` data are measurable. -/
theorem aestronglyMeasurable_jet {g : Metric (m + 1) M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (h : H1Zero u Du) :
    AEStronglyMeasurable (𝒜.jet u Du) μ := by
  refine 𝒜.aestronglyMeasurable_sel (fun b x => jetAt (𝒜.pt b) u Du x) fun b => ?_
  set p := 𝒜.pt b
  set e := extChartAt J p with he
  have hKT := 𝒜.K_sub b
  have hK := 𝒜.isCompact_K b
  obtain ⟨hu, hd, -⟩ := h p
  have hTm : MeasurableSet e.target := measurableSet_extChartAt_target (n := m + 1) p
  refine h10_aestronglyMeasurable_of_chart hμ p hK.measurableSet hKT (𝒜.measurableSet_S b) ?_
  have hcomp : ∀ o : Option (Fin (m + 1)), AEMeasurable
      (fun y => (jetAt p u Du (e.symm y)) o) (volume.restrict (𝒜.K b)) := by
    intro o
    cases o with
    | none => exact (hu _ hKT hK).aestronglyMeasurable.aemeasurable
    | some j =>
      refine ((hd j).1 _ hKT hK).aestronglyMeasurable.aemeasurable.congr ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      have hyT := hKT hy
      show Du (e.symm y) (frame p y j) = Du (e.symm y) (fr p (e.symm y) j)
      have : fr p (e.symm y) j = frame p y j := by
        show frame p (e (e.symm y)) j = frame p y j
        rw [e.right_inv hyT]
      rw [this]
  have hpi : AEMeasurable (fun y => WithLp.ofLp (jetAt p u Du (e.symm y)))
      (volume.restrict (𝒜.K b)) := aemeasurable_pi_iff.2 hcomp
  have := (PiLp.continuous_toLp 2 (fun _ : Option (Fin (m + 1)) => ℂ)).measurable.comp_aemeasurable
    hpi
  exact this.aestronglyMeasurable

/-- Pointwise control of jet differences by the energy density. -/
theorem norm_sq_jet_sub_le (g : Metric (m + 1) M) {Λ : ℝ}
    (hΛ : ∀ x i j, |coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x) i j| ≤ Λ)
    (u v : M → ℂ) (Du Dv : Form (m + 1) M) (x : M) :
    ‖𝒜.jet v Dv x - 𝒜.jet u Du x‖ ^ 2 ≤ (1 + ((m + 1 : ℕ) : ℝ) * Λ) *
      (‖v x - u x‖ ^ 2 + formNormSq g (fun x => Dv x - Du x) x) := by
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) (hΛ x 0 0)
  set α : TangentSpace J x →L[ℝ] ℂ := Dv x - Du x
  have hf0 := fns_nonneg g x α
  have hj : ∀ j, ‖α (fr (𝒜.sel x) x j)‖ ^ 2 ≤ fns g x α * Λ := by
    intro j
    refine (norm_sq_apply_le g x α _).trans (mul_le_mul_of_nonneg_left ?_ hf0)
    rw [inner_fr g (𝒜.sel x) (𝒜.sel_source x)]
    exact le_trans (le_abs_self _) (hΛ x j j)
  have hsum : ∑ j : Fin (m + 1), ‖α (fr (𝒜.sel x) x j)‖ ^ 2 ≤
      ((m + 1 : ℕ) : ℝ) * Λ * fns g x α := by
    calc _ ≤ ∑ _j : Fin (m + 1), fns g x α * Λ := Finset.sum_le_sum fun j _ => hj j
      _ = _ := by simp; ring
  rw [norm_sq_jet, formNormSq_eq_fns]
  have h1 : (𝒜.jet v Dv x - 𝒜.jet u Du x) none = v x - u x := by simp [FinAtlas.jet]
  have h2 : ∀ j, (𝒜.jet v Dv x - 𝒜.jet u Du x) (some j) = α (fr (𝒜.sel x) x j) := by
    intro j; simp [FinAtlas.jet, α]
  simp only [h1, h2]
  change ‖v x - u x‖ ^ 2 + ∑ j : Fin (m + 1), ‖α (fr (𝒜.sel x) x j)‖ ^ 2 ≤
    (1 + ((m + 1 : ℕ) : ℝ) * Λ) * (‖v x - u x‖ ^ 2 + fns g x α)
  have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (m + 1)) hΛ0) (sq_nonneg ‖v x - u x‖)
  nlinarith

variable [IsFiniteMeasure μ]

/-- **Membership in `H` from smooth density.** -/
theorem exists_mem_H_of_density {g : Metric (m + 1) M} (hμ : MetricVolume g μ) {Λ : ℝ}
    (hΛ : ∀ x i j, |coeff g (𝒜.sel x) (extChartAt J (𝒜.sel x) x) i j| ≤ Λ)
    (hden : SmoothDensity g μ) {u : M → ℂ} {Du : Form (m + 1) M} (h : H1Zero u Du) :
    ∃ a ∈ 𝒜.H μ, (a : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet u Du := by
  obtain ⟨v, hv, hconv⟩ := hden u Du h
  set w : ℕ → testSub m M := fun k => ⟨v k, hv k⟩
  have hJ := 𝒜.aestronglyMeasurable_jet hμ h
  set B : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * Λ
  set L : ℕ → ℝ≥0∞ := fun k => ∫⁻ x, ‖𝒜.jet (v k) (dform (v k)) x - 𝒜.jet u Du x‖ₑ ^ 2 ∂μ
  have hLb : ∀ k, L k ≤ ENNReal.ofReal B * ∫⁻ x, ENNReal.ofReal (‖v k x - u x‖ ^ 2 +
      formNormSq g (fun x => dform (n := m + 1) (v k) x - Du x) x) ∂μ := by
    intro k
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x => ?_
    have hB : 0 ≤ B := by
      have := (abs_nonneg _).trans (hΛ x 0 0)
      positivity
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (𝒜.norm_sq_jet_sub_le g hΛ u (v k) Du (dform (v k)) x)
  have hL : Tendsto L atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hconv
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun k => bot_le) hLb
  obtain ⟨k, hk⟩ := (hL.eventually (gt_mem_nhds zero_lt_one)).exists
  have hjk := 𝒜.memLp_jet (μ := μ) (hv k).1
  have hd : MemLp (𝒜.jet (v k) (dform (v k)) - 𝒜.jet u Du) 2 μ := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (hjk.aestronglyMeasurable.sub hJ)]
    simpa [ENNReal.rpow_two] using hk.trans ENNReal.one_lt_top
  have hJm : MemLp (𝒜.jet u Du) 2 μ := by
    refine (hjk.sub hd).congr_norm hJ (Eventually.of_forall fun x => ?_)
    simp
  refine ⟨hJm.toLp _, ?_, hJm.coeFn_toLp⟩
  have hT : Tendsto (fun k => 𝒜.ι μ (w k)) atTop (𝓝 (hJm.toLp _)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have hc : ∀ k, eLpNorm (⇑(𝒜.ι μ (w k)) - ⇑(hJm.toLp _)) 2 μ = L k ^ (1 / (2 : ℝ)) := by
      intro k
      rw [eLpNorm_congr_ae ((𝒜.coeFn_ι μ (w k)).sub hJm.coeFn_toLp),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (((𝒜.memLp_jet (μ := μ) (hv k).1).aestronglyMeasurable.sub hJ))]
      simp [L, w, ENNReal.rpow_two]
    simp only [hc]
    have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp hL
    simp only [ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at this
    exact this
  exact (𝒜.isClosed_H μ).mem_of_tendsto hT (Eventually.of_forall fun k => 𝒜.ι_mem_H μ (w k))

end FinAtlas

end LocalCalderon
