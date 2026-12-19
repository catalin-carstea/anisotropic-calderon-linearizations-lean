module

public import Proof.LocalCalderon.InteriorH2Diff
import Mathlib

/-! Convergence of mollified `H¹` seminorms: Cauchy property. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem memLp_cont_restrict {f : E n → ℂ} (hf : Continuous f) {S : Set (E n)} (hS : IsCompact S) :
    MemLp f 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx using hC x hx

theorem sq_sub_sq (a b c : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a - c‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have h : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
    calc ‖a - b‖ = ‖(a - c) - (b - c)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  nlinarith [norm_nonneg (a - c), norm_nonneg (b - c), sq_nonneg (‖a - c‖ - ‖b - c‖),
    norm_nonneg (a - b)]

/-- The squared distance of the data of the `j`-th mollification from the limit data. -/
def qd (m : E n → Matrix (Fin n) (Fin n) ℝ) (v G : E n → ℂ) (H : Fin n → E n → ℂ) (δ : ℝ)
    (hδ : 0 < δ) (j : ℕ) (x : E n) : ℝ :=
  ‖mol (kern δ hδ j) v x - v x‖ ^ 2 + ‖mol (kern δ hδ j) G x - G x‖ ^ 2 +
    ∑ i, ‖Hmol m (kern δ hδ j) v H i x - H i x‖ ^ 2

variable {m : E n → Matrix (Fin n) (Fin n) ℝ} {v G : E n → ℂ} {H : Fin n → E n → ℂ} {O : Set (E n)}

theorem memLp_restrict {f : E n → ℂ} (hf : MemLp f 2 volume) (S : Set (E n)) :
    MemLp f 2 (volume.restrict S) := hf.mono_measure Measure.restrict_le_self

theorem tendsto_restrict {f : ℕ → E n → ℂ} (h : Tendsto (fun j => eLpNorm (f j) 2 volume) atTop (𝓝 0))
    (S : Set (E n)) : Tendsto (fun j => eLpNorm (f j) 2 (volume.restrict S)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun j => bot_le) fun j =>
    eLpNorm_mono_measure _ Measure.restrict_le_self

theorem memLp_diff (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {S : Set (E n)}
    (hS : IsCompact S) :
    MemLp (fun x => mol (kern δ hδ j) v x - v x) 2 (volume.restrict S) ∧
    MemLp (fun x => mol (kern δ hδ j) G x - G x) 2 (volume.restrict S) ∧
    ∀ i, MemLp (fun x => Hmol m (kern δ hδ j) v H i x - H i x) 2 (volume.restrict S) := by
  have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
  have hGl : LocallyIntegrable G volume := H1.hG.locallyIntegrable (by norm_num)
  refine ⟨?_, ?_, fun i => ?_⟩
  · exact (memLp_cont_restrict (contDiff_mol (kern_compact δ hδ j) (kern_smooth δ hδ j) hvl).continuous hS).sub
      (memLp_restrict H1.hv S)
  · exact (memLp_cont_restrict (contDiff_mol (kern_compact δ hδ j) (kern_smooth δ hδ j) hGl).continuous hS).sub
      (memLp_restrict H1.hG S)
  · exact (memLp_cont_restrict (contDiff_Hmol H1.hm (kern_compact δ hδ j) (kern_smooth δ hδ j) H1.hv H1.hH i).continuous hS).sub
      (memLp_restrict (H1.hH i) S)

theorem tendsto_qd (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) {S : Set (E n)} (hS : IsCompact S) :
    Tendsto (fun j => ∫ x in S, qd m v G H δ hδ j x) atTop (𝓝 0) := by
  have hd := fun j => memLp_diff H1 hδ j hS
  have z : MemLp (0 : E n → ℂ) 2 (volume.restrict S) := MemLp.zero
  have t1 : Tendsto (fun j => ∫ x in S, ‖mol (kern δ hδ j) v x - v x‖ ^ 2) atTop (𝓝 0) := by
    have := tendsto_int_sq (μ := volume.restrict S) (f := fun j x => mol (kern δ hδ j) v x - v x)
      (g := 0) (fun j => (hd j).1) z (by
        simp only [sub_zero]; exact tendsto_restrict (tendsto_mol hδ H1.hv) S)
    simpa using this
  have t2 : Tendsto (fun j => ∫ x in S, ‖mol (kern δ hδ j) G x - G x‖ ^ 2) atTop (𝓝 0) := by
    have := tendsto_int_sq (μ := volume.restrict S) (f := fun j x => mol (kern δ hδ j) G x - G x)
      (g := 0) (fun j => (hd j).2.1) z (by
        simp only [sub_zero]; exact tendsto_restrict (tendsto_mol hδ H1.hG) S)
    simpa using this
  have t3 : ∀ i, Tendsto (fun j => ∫ x in S, ‖Hmol m (kern δ hδ j) v H i x - H i x‖ ^ 2) atTop (𝓝 0) := by
    intro i
    have := tendsto_int_sq (μ := volume.restrict S) (f := fun j x => Hmol m (kern δ hδ j) v H i x - H i x)
      (g := 0) (fun j => (hd j).2.2 i) z (by
        simp only [sub_zero]; exact tendsto_restrict (tendsto_Hmol H1.hm hδ H1.hv H1.hH i) S)
    simpa using this
  have key : ∀ j, ∫ x in S, qd m v G H δ hδ j x = (∫ x in S, ‖mol (kern δ hδ j) v x - v x‖ ^ 2) +
      (∫ x in S, ‖mol (kern δ hδ j) G x - G x‖ ^ 2) +
      ∑ i, ∫ x in S, ‖Hmol m (kern δ hδ j) v H i x - H i x‖ ^ 2 := by
    intro j
    unfold qd
    have i1 := (hd j).1.norm.integrable_sq
    have i2 := (hd j).2.1.norm.integrable_sq
    have i3 : ∀ i ∈ Finset.univ, Integrable (fun x => ‖Hmol m (kern δ hδ j) v H i x - H i x‖ ^ 2)
        (volume.restrict S) := fun i _ => ((hd j).2.2 i).norm.integrable_sq
    have i12 : Integrable (fun x => ‖mol (kern δ hδ j) v x - v x‖ ^ 2 +
        ‖mol (kern δ hδ j) G x - G x‖ ^ 2) (volume.restrict S) := i1.add i2
    have i3' : Integrable (fun x => ∑ i, ‖Hmol m (kern δ hδ j) v H i x - H i x‖ ^ 2)
        (volume.restrict S) := integrable_finsetSum _ i3
    rw [integral_add i12 i3', integral_add i1 i2, integral_finsetSum _ i3]
  simp_rw [key]
  have := (t1.add t2).add (tendsto_finsetSum Finset.univ fun i _ => t3 i)
  simpa using this

theorem integrable_qd (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {S : Set (E n)}
    (hS : IsCompact S) : Integrable (qd m v G H δ hδ j) (volume.restrict S) := by
  have hd := memLp_diff H1 hδ j hS
  have i1 := (hd.1).norm.integrable_sq
  have i2 := (hd.2.1).norm.integrable_sq
  have i3 : ∀ i ∈ Finset.univ, Integrable (fun x => ‖Hmol m (kern δ hδ j) v H i x - H i x‖ ^ 2)
      (volume.restrict S) := fun i _ => (hd.2.2 i).norm.integrable_sq
  have i12 : Integrable (fun x => ‖mol (kern δ hδ j) v x - v x‖ ^ 2 +
      ‖mol (kern δ hδ j) G x - G x‖ ^ 2) (volume.restrict S) := i1.add i2
  have i3' : Integrable (fun x => ∑ i, ‖Hmol m (kern δ hδ j) v H i x - H i x‖ ^ 2)
      (volume.restrict S) := integrable_finsetSum _ i3
  exact i12.add i3'

theorem cauchy_bound (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) {ζ : E n → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) {M Bz B1 lam : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x i k, |m x i k| ≤ M) (hBz : 0 ≤ Bz) (hB1 : 0 ≤ B1) (hz : ∀ x, |ζ x| ≤ Bz)
    (hdz : ∀ x i, |d1 ζ i x| ≤ B1) (hlam : 0 < lam)
    (hc : ∀ x ∈ tsupport ζ, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ)
    (hO : ∀ x ∈ tsupport ζ, Metric.closedBall x δ ⊆ O) (j l : ℕ) :
    ∫ x, ζ x ^ 2 * ∑ k, ‖d1 (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) k x‖ ^ 2 ≤
      (4 * pwC n lam M Bz B1 / (3 * lam)) *
        (2 * (∫ x in tsupport ζ, qd m v G H δ hδ j x) + 2 * ∫ x in tsupport ζ, qd m v G H δ hδ l x) := by
  have hS : IsCompact (tsupport ζ) := hζc.isCompact
  have hCpos : 0 ≤ 4 * pwC n lam M Bz B1 / (3 * lam) := by
    unfold pwC; positivity
  refine (diff_estimate H1 hδ hζ hζc hM0 hM hBz hB1 hz hdz hlam hc hO j l).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hCpos
  have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
  have hGl : LocallyIntegrable G volume := H1.hG.locallyIntegrable (by norm_num)
  have hwj := contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hvl
  have hwl := contDiff_mol (kern_compact (n := n) δ hδ l) (kern_smooth δ hδ l) hvl
  have hGj := contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hGl
  have hGlc := contDiff_mol (kern_compact (n := n) δ hδ l) (kern_smooth δ hδ l) hGl
  have hHj := contDiff_Hmol H1.hm (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) H1.hv H1.hH
  have hHl := contDiff_Hmol H1.hm (kern_compact (n := n) δ hδ l) (kern_smooth δ hδ l) H1.hv H1.hH
  have cQ : Continuous (fun x => ‖mol (kern δ hδ j) v x - mol (kern δ hδ l) v x‖ ^ 2 +
          ‖mol (kern δ hδ j) G x - mol (kern δ hδ l) G x‖ ^ 2 +
          ∑ i, ‖Hmol m (kern δ hδ j) v H i x - Hmol m (kern δ hδ l) v H i x‖ ^ 2) := by
    refine (((hwj.continuous.sub hwl.continuous).norm.pow 2).add
      ((hGj.continuous.sub hGlc.continuous).norm.pow 2)).add ?_
    exact continuous_finsetSum _ fun i _ => ((hHj i).continuous.sub (hHl i).continuous).norm.pow 2
  have iQ : Integrable _ (volume.restrict (tsupport ζ)) := cQ.continuousOn.integrableOn_compact hS
  have iq1 := integrable_qd H1 hδ j hS
  have iq2 := integrable_qd H1 hδ l hS
  have : ∫ x in tsupport ζ, (2 * qd m v G H δ hδ j x + 2 * qd m v G H δ hδ l x) =
      2 * (∫ x in tsupport ζ, qd m v G H δ hδ j x) + 2 * ∫ x in tsupport ζ, qd m v G H δ hδ l x := by
    rw [integral_add (iq1.const_mul 2) (iq2.const_mul 2), integral_const_mul, integral_const_mul]
  rw [← this]
  refine integral_mono iQ ((iq1.const_mul 2).add (iq2.const_mul 2)) fun x => ?_
  simp only [qd]
  have e1 := sq_sub_sq (mol (kern δ hδ j) v x) (mol (kern δ hδ l) v x) (v x)
  have e2 := sq_sub_sq (mol (kern δ hδ j) G x) (mol (kern δ hδ l) G x) (G x)
  have e3 : ∑ i, ‖Hmol m (kern δ hδ j) v H i x - Hmol m (kern δ hδ l) v H i x‖ ^ 2 ≤
      2 * ∑ i, ‖Hmol m (kern δ hδ j) v H i x - H i x‖ ^ 2 +
        2 * ∑ i, ‖Hmol m (kern δ hδ l) v H i x - H i x‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => sq_sub_sq _ _ _
  linarith

end LocalCalderon.Thm21.IH
