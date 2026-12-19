module

public import Proof.LocalCalderon.TransportChain
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Connected

/-! # G10a, local step: a half-space function with vanishing weak derivatives and zero trace

If `f` on `D = O ∩ {y 0 ≥ 0}` satisfies `ByParts D i f 0` for every `i`, then near every point of
`D` it is almost everywhere constant, and the constant is `0` near the face. The proof extends
`f` by zero across the face (`TransportGhost`) and applies the Tau Ceti theorem that a weakly
constant function on a ball is constant. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G10a
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

theorem local_const {O : Set (E n)} (hO : IsOpen O) {f : E n → ℂ}
    (hf : LocalL2 (O ∩ range (𝓡∂ n)) f)
    (hby : ∀ i, ByParts (O ∩ range (𝓡∂ n)) i f (0 : E n → ℂ)) {y : E n} (hy : y ∈ O) :
    ∃ r > 0, Metric.ball y r ⊆ O ∧ ∃ c : ℂ,
      (∀ᵐ z ∂(volume : Measure (E n)).restrict (Metric.ball y r ∩ range (𝓡∂ n)), f z = c) ∧
      (y 0 = 0 → c = 0) := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO y hy
  refine ⟨r, hr, hrO, ?_⟩
  have hv : LocalL2 (O ∩ range (𝓡∂ n)) (0 : E n → ℂ) := fun K _ _ => MemLp.zero
  have hg : ∀ i, TauCeti.HasWeakLineDerivOn volume (ghostOpen hO)
      ((O ∩ range (𝓡∂ n)).indicator f) (0 : E n → ℂ) (axis i) := fun i => by
    have := hasWeakLineDerivOn_ghost hO hf hv (hby i)
    simpa using this
  let Ω : Opens (E n) := ⟨Metric.ball y r, Metric.isOpen_ball⟩
  have hΩ : Ω ≤ ghostOpen hO := fun z hz => Or.inl (hrO hz)
  have hb : ∀ i, TauCeti.HasWeakLineDerivOn volume Ω ((O ∩ range (𝓡∂ n)).indicator f)
      (0 : E n → ℂ) (axisBasis n i) := fun i => by
    rw [axisBasis_apply]; exact (hg i).mono hΩ
  obtain ⟨c, hc⟩ := (axisBasis n).exists_ae_eq_const_of_hasWeakLineDerivOn_zero hb
    (show IsPreconnected (Ω : Set (E n)) from (convex_ball y r).isPreconnected)
  refine ⟨c, ?_, fun hy0 => ?_⟩
  · have hm : MeasurableSet (Metric.ball y r ∩ range (𝓡∂ n)) :=
      Metric.isOpen_ball.measurableSet.inter isClosed_range_J.measurableSet
    have hc' : ∀ᵐ z ∂(volume : Measure (E n)), z ∈ Metric.ball y r → (O ∩ range (𝓡∂ n)).indicator f z = c :=
      (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 hc
    refine (ae_restrict_iff' hm).2 ?_
    filter_upwards [hc'] with z hz hzm
    have := hz hzm.1
    rwa [indicator_of_mem (show z ∈ O ∩ range (𝓡∂ n) from ⟨hrO hzm.1, hzm.2⟩)] at this
  · -- the lower half of the ball
    let S : Set (E n) := Metric.ball y r ∩ {z | z 0 < 0}
    have hSo : IsOpen S := Metric.isOpen_ball.inter isOpen_lt_zero
    have hSne : S.Nonempty := by
      refine ⟨y - (r / 2) • axis 0, ?_, ?_⟩
      · have : ‖(r / 2) • axis (0 : Fin n)‖ = r / 2 := by
          rw [norm_smul, axis, EuclideanSpace.norm_eq]
          simp [abs_of_pos hr]
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, this]
        linarith
      · show (y - (r / 2) • axis (0 : Fin n)) 0 < 0
        simp [axis, hy0]; exact hr
    have h1 : ∀ᵐ z ∂(volume : Measure (E n)).restrict S, (O ∩ range (𝓡∂ n)).indicator f z = c :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hc
    have h2 : ∀ᵐ z ∂(volume : Measure (E n)).restrict S, (O ∩ range (𝓡∂ n)).indicator f z = 0 := by
      refine (ae_restrict_iff' hSo.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
      exact indicator_of_notMem (fun (h : z ∈ O ∩ range (𝓡∂ n)) => absurd (mem_range_iff.mp h.2) (not_le.mpr hz.2)) _
    have hne : (ae ((volume : Measure (E n)).restrict S)).NeBot :=
      ae_restrict_neBot.2 (hSo.measure_pos volume hSne).ne'
    obtain ⟨z, hz1, hz2⟩ := (h1.and h2).exists
    rw [← hz1, hz2]

end LocalCalderon.G10a
