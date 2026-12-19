module

public import Proof.LocalCalderon.InteriorH2Coords
import Mathlib
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! The core regularity theorem: `L²` solutions of divergence-form equations with `L²` data
are `H¹_loc`, with a uniform estimate. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem exists_d1_bound {ζ : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x i, |d1 ζ i x| ≤ B := by
  have : ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |d1 ζ i x| ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (hasCompactSupport_d1 hζc i).exists_bound_of_continuous
      (contDiff_d1_top hζ i).continuous
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    have := hB x
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  choose B hB0 hB using this
  refine ⟨∑ i, B i, Finset.sum_nonneg fun i _ => hB0 i, fun x i => (hB i x).trans ?_⟩
  exact Finset.single_le_sum (f := B) (fun i _ => hB0 i) (Finset.mem_univ i)

theorem h1_reg {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {O : Set (E n)}
    (hO : IsOpen O) {K S : Set (E n)} (hK : IsCompact K) (hS : IsCompact S)
    (hKS : K ⊆ interior S) (hSO : S ⊆ O) (hpd : ∀ x ∈ S, (m x).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v G : E n → ℂ) (H : Fin n → E n → ℂ), T1Hyp m v G H O →
      ∃ g : Fin n → E n → ℂ, (∀ k, MemLp (g k) 2 (volume.restrict K)) ∧
        (∀ V : TopologicalSpace.Opens (E n), (V : Set (E n)) ⊆ K →
          TauCeti.HasWeakFDerivOn volume V v (fun x => ofCoords fun k => g k x)) ∧
        ∫ x in K, ∑ k, ‖g k x‖ ^ 2 ≤ C * ∫ x in S, (‖v x‖ ^ 2 + ‖G x‖ ^ 2 + ∑ i, ‖H i x‖ ^ 2) := by
  obtain ⟨ζ, hζ, hrange, h1, hζc, hζs⟩ := hK.exists_contDiff_cutoff isOpen_interior hKS
  have hζK : ∀ x ∈ K, ζ x = 1 := fun x hx => interior_subset (h1 hx)
  have hts : tsupport ζ ⊆ S := hζs.trans interior_subset
  obtain ⟨δ, hδ, hδO⟩ := hζc.isCompact.exists_cthickening_subset_open hO (hts.trans hSO)
  have hδb : ∀ x ∈ tsupport ζ, Metric.closedBall x δ ⊆ O := fun x hx =>
    (Metric.closedBall_subset_cthickening hx δ).trans hδO
  obtain ⟨M, hM0, hM⟩ := exists_bound hm
  obtain ⟨B1, hB1, hdz⟩ := exists_d1_bound hζ hζc
  obtain ⟨lam, hlam, hc⟩ := exists_coerc (fun i k => (hm.smooth i k).continuous) hζc.isCompact
    (fun x hx => hpd x (hts hx))
  have hz : ∀ x, |ζ x| ≤ 1 := fun x => by
    have : ζ x ∈ Icc (0 : ℝ) 1 := hrange ⟨x, rfl⟩
    rw [abs_of_nonneg this.1]; exact this.2
  set C := 4 * pwC n lam M 1 B1 / (3 * lam) with hCdef
  have hC0 : 0 ≤ C := by rw [hCdef]; unfold pwC; positivity
  refine ⟨C, hC0, fun v G H H1 => ?_⟩
  obtain ⟨g, hg1, hg2⟩ := exists_grad_limit H1 hδ hζ hζc hM0 hM zero_le_one hB1 hz hdz hlam hc hδb hK hζK
  refine ⟨g, hg1, fun V hV => ?_, ?_⟩
  · have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
    exact weak_limit H1.hv (w := fun j => mol (kern δ hδ j) v)
      (fun j => contDiff_mol (kern_compact δ hδ j) (kern_smooth δ hδ j) hvl)
      (tendsto_mol hδ H1.hv) hK hg1 hg2 V hV
  · refine (grad_limit_estimate H1 hδ hζ hζc hM0 hM zero_le_one hB1 hz hdz hlam hc hδb hK hζK hg1 hg2).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have i1 := H1.hv.norm.integrable_sq
    have i2 := H1.hG.norm.integrable_sq
    have i3 : ∀ i ∈ Finset.univ, Integrable (fun x => ‖H i x‖ ^ 2) volume := fun i _ =>
      (H1.hH i).norm.integrable_sq
    have iall : Integrable (fun x => ‖v x‖ ^ 2 + ‖G x‖ ^ 2 + ∑ i, ‖H i x‖ ^ 2) volume :=
      (i1.add i2).add (integrable_finsetSum _ i3)
    exact setIntegral_mono_set iall.integrableOn
      (Eventually.of_forall fun x => by positivity) (Eventually.of_forall hts)

end LocalCalderon.Thm21.IH
