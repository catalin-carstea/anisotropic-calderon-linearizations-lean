module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter
open scoped Topology ENNReal

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X}

theorem closed_ae_norm_ball (S : Set X) (b : ℝ) :
    IsClosed {f : Lp ℂ 2 μ | ∀ᵐ x ∂μ.restrict S, ‖f x‖ ≤ b} := by
  rw [← isSeqClosed_iff_isClosed]
  intro f g hf hfg
  obtain ⟨a, -, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  have hs : ∀ᵐ x ∂μ.restrict S, ∀ j, ‖f (a j) x‖ ≤ b :=
    ae_all_iff.mpr (fun j => hf (a j))
  filter_upwards [ae_restrict_of_ae ha, hs] with x hx hb
  exact le_of_tendsto hx.norm (Eventually.of_forall hb)

/-- Pointwise local essential boundedness of all images of an operator yields an operator norm
bound on one member of the countable family of localization sets. -/

theorem uniform_ae_bound_of_countable (T : E →L[ℂ] Lp ℂ 2 μ) {ι : Type*} [Countable ι]
    (S : ι → Set X)
    (h : ∀ f, ∃ i, ∃ b : ℝ, ∀ᵐ x ∂μ.restrict (S i), ‖T f x‖ ≤ b) :
    ∃ i, ∃ C ≥ (0 : ℝ), ∀ f, ∀ᵐ x ∂μ.restrict (S i), ‖T f x‖ ≤ C * ‖f‖ := by
  let V : ι × ℕ → Set E := fun p => {f | ∀ᵐ x ∂μ.restrict (S p.1), ‖T f x‖ ≤ (p.2 : ℝ)}
  have hc : ∀ p, IsClosed (V p) :=
    fun p => (closed_ae_norm_ball (S p.1) p.2).preimage T.continuous
  have hcov : ⋃ p, V p = univ := by
    refine eq_univ_of_forall fun f => ?_
    obtain ⟨i, b, hb⟩ := h f
    obtain ⟨k, hk⟩ := exists_nat_ge b
    exact mem_iUnion.2 ⟨⟨i, k⟩, hb.mono fun _ hx => hx.trans hk⟩
  obtain ⟨⟨i, k⟩, ⟨c, hci⟩⟩ := nonempty_interior_of_iUnion_of_closed hc hcov
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 isOpen_interior c hci
  have hcV := interior_subset hci
  refine ⟨i, 4 * k / r, by positivity, fun f => ?_⟩
  by_cases hf : f = 0
  · subst f
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ) |> ae_restrict_of_ae] with x hx
    rw [map_zero]
    change ‖(0 : Lp ℂ 2 μ) x‖ ≤ _
    rw [hx]
    simp
  have hn : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let t : ℝ := r / (2 * ‖f‖)
  have ht : 0 < t := by positivity
  let d := (t : ℂ) • f
  have hdc : c + d ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hr hn]
  have hdV := interior_subset (hrV hdc)
  have heq : ∀ᵐ x ∂μ, T (c + d) x = T c x + (t : ℂ) * T f x := by
    have h1 := Lp.coeFn_add (T c) (T d)
    have h2 := Lp.coeFn_smul (t : ℂ) (T f)
    rw [← map_add] at h1
    rw [← map_smul] at h2
    filter_upwards [h1, h2] with x hx hy
    change T (c + d) x = _
    rw [hx]
    change T c x + T d x = _
    rw [show T d x = (t : ℂ) * T f x from hy]
  filter_upwards [hcV, hdV, ae_restrict_of_ae heq] with x hx hy he
  have hsum : ‖(t : ℂ) * T f x‖ ≤ 2 * (k : ℝ) := calc
    _ = ‖T (c + d) x - T c x‖ := by rw [he, add_sub_cancel_left]
    _ ≤ ‖T (c + d) x‖ + ‖T c x‖ := norm_sub_le _ _
    _ ≤ 2 * (k : ℝ) := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hsum
  calc
    ‖T f x‖ ≤ (2 * (k : ℝ)) / t := (le_div_iff₀ ht).2 (by simpa [mul_comm] using hsum)
    _ = _ := by dsimp [t]; field_simp; ring

end LocalCalderon.Global.G11
