module

public import Proof.LocalCalderon.GlobalT1DivChart
public import Proof.LocalCalderon.WeakGreenData
public import Proof.LocalCalderon.WeakGreenChart
public import Proof.LocalCalderon.H10Frame
import Mathlib

/-! # T1, piece B5 (tools): charts, partitions of unity and chart test functions. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.T1Div
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

section Tools

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "J" => 𝓡∂ (m + 1)

/-- Finite smooth partition of unity subordinate to the chart sources. -/
theorem exists_finite_pou [T2Space M] [CompactSpace M] :
    ∃ (s : Finset M) (ρ : M → M → ℝ), (∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧
      (∀ i, tsupport (ρ i) ⊆ (extChartAt J i).source) ∧ ∀ x, ∑ i ∈ s, ρ i x = 1 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := J) (ι := M) isClosed_univ
    (fun x => (extChartAt J x).source) (fun x => isOpen_extChartAt_source x)
    (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
  have hfin : {i | (Function.support (f i) ∩ (univ : Set M)).Nonempty}.Finite :=
    f.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  refine ⟨hfin.toFinset, fun i => f i, fun i => (f i).contMDiff, fun i => hf i, fun x => ?_⟩
  rw [← f.sum_eq_one (Set.mem_univ x)]
  symm
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  simp only [Function.mem_support] at hi
  simp only [Finite.coe_toFinset, mem_setOf_eq]
  exact ⟨x, hi, mem_univ x⟩

variable (m) in
/-- The differential of a real function, with the real target made explicit. -/
def dr (f : M → ℝ) (x : M) : TangentSpace J x →L[ℝ] ℝ := mfderiv J 𝓘(ℝ, ℝ) f x

theorem dr_finset_sum {ι : Type*} (s : Finset ι) (ρ : ι → M → ℝ)
    (hρ : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (ρ i)) (x : M) :
    dr m (fun y => ∑ i ∈ s, ρ i y) x = ∑ i ∈ s, dr m (ρ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact mfderiv_const
  | insert a s ha ih =>
    have hs : MDifferentiableAt J 𝓘(ℝ, ℝ) (fun y => ∑ i ∈ s, ρ i y) x :=
      (ContMDiff.sum fun i _ => hρ i).mdifferentiable (by simp) x
    have h1 : (fun y => ∑ i ∈ insert a s, ρ i y) = ρ a + (fun y => ∑ i ∈ s, ρ i y) := by
      funext y; simp [Finset.sum_insert ha]
    rw [Finset.sum_insert ha, ← ih]
    rw [h1]
    exact mfderiv_add ((hρ a).mdifferentiable (by simp) x) hs

theorem sum_dr_eq_zero {ι : Type*} (s : Finset ι) (ρ : ι → M → ℝ)
    (hρ : ∀ i, ContMDiff J 𝓘(ℝ, ℝ) ∞ (ρ i)) (h1 : ∀ x, ∑ i ∈ s, ρ i x = 1) (x : M)
    (v : TangentSpace J x) : ∑ i ∈ s, dr m (ρ i) x v = 0 := by
  have h := dr_finset_sum s ρ hρ x
  have h2 : (fun y => ∑ i ∈ s, ρ i y) = fun _ => (1 : ℝ) := funext h1
  rw [h2] at h
  have h3 : (∑ i ∈ s, dr m (ρ i) x) v = 0 := by
    rw [← h]; exact congrArg (fun L : TangentSpace J x →L[ℝ] ℝ => L v) mfderiv_const
  rw [_root_.sum_apply] at h3
  exact h3

/-- Components of a tangent vector against the chart frame, real version of `dhk`. -/
theorem sum_partial_mul_comp (p : M) {z : E (m + 1)} (hz : z ∈ (extChartAt J p).target)
    (ρ : M → ℝ) (X : ∀ x : M, TangentSpace J x) :
    ∑ a : Fin (m + 1), fderivWithin ℝ (ρ ∘ (extChartAt J p).symm) (range J) z (axis a) *
        components X p a z =
      dr m ρ ((extChartAt J p).symm z) (X ((extChartAt J p).symm z)) := by
  set x := (extChartAt J p).symm z with hx
  have hxs : x ∈ (extChartAt J p).source := (extChartAt J p).map_target hz
  have hdec := eq_sum_fr p hxs (X x)
  have hez : extChartAt J p x = z := (extChartAt J p).right_inv hz
  conv_rhs => rw [hdec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  have h := (stdB m).fderivWithin_comp_extChartAt_symm_apply p hz ρ a
  rw [stdB_apply] at h
  rw [h, localFrame_stdB p hz a]
  have : fr p x a = frame p z a := by rw [fr, hez]
  rw [this]
  show _ = components X p a z * (dr m ρ x (frame p z a))
  rw [mul_comm]; rfl

theorem contDiffOn_real_comp_symm {h : M → ℝ} (hh : ContMDiff J 𝓘(ℝ, ℝ) ∞ h) (p : M) :
    ContDiffOn ℝ ∞ (h ∘ (extChartAt J p).symm) (extChartAt J p).target := by
  have h1 := hh.contMDiffOn (s := Set.univ)
  have h2 := h1.comp (contMDiffOn_extChartAt_symm (I := J) p) (fun _ _ => mem_univ _)
  exact contMDiffOn_iff_contDiffOn.mp h2

/-- Chart test function of a smooth function supported in the chart source. -/
theorem exists_chart_test [T2Space M] [CompactSpace M] (p : M) {ρ : M → ℝ}
    (hρ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ρ) (hs : tsupport ρ ⊆ (extChartAt J p).source) :
    ∃ Ψ : E (m + 1) → ℝ, ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      tsupport Ψ ∩ range J ⊆ (extChartAt J p).target ∧
      (∀ y ∈ (extChartAt J p).target, Ψ y = ρ ((extChartAt J p).symm y)) ∧
      ∀ y ∈ (extChartAt J p).target, ∀ a,
        partialD a Ψ y = fderivWithin ℝ (ρ ∘ (extChartAt J p).symm) (range J) y (axis a) := by
  set e := extChartAt J p with he
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  set F : E (m + 1) → ℝ := e.target.indicator (ρ ∘ e.symm) with hF
  set K := e '' tsupport ρ with hK
  have hKc : IsCompact K :=
    (isClosed_tsupport ρ).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (I := J) p).mono hs)
  have hKT : K ⊆ e.target := (e.mapsTo.mono_left hs).image_subset
  have hTO : e.target ⊆ O := hOT ▸ inter_subset_left
  have hF0 : ∀ y, y ∉ K → F y = 0 := by
    intro y hy
    by_cases hyT : y ∈ e.target
    · rw [hF, indicator_of_mem hyT]
      have : e.symm y ∉ tsupport ρ := fun h => hy ⟨_, h, e.right_inv hyT⟩
      exact (image_eq_zero_of_notMem_tsupport this : ρ (e.symm y) = 0)
    · rw [hF, indicator_of_notMem hyT]
  have hFc : HasCompactSupport F := HasCompactSupport.intro hKc hF0
  have hFs : tsupport F ⊆ K :=
    closure_minimal (fun y hy => by_contra fun h => hy (hF0 y h)) hKc.isClosed
  have hρT := contDiffOn_real_comp_symm hρ p
  have hFd : ContDiffOn ℝ ∞ F (range J) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hxT : x ∈ e.target
    · refine ⟨O, hO, hTO hxT, ?_⟩
      have hrO : range J ∩ O = e.target := by rw [hOT, inter_comm]
      rw [hrO]
      exact hρT.congr fun y hy => by rw [hF, indicator_of_mem hy]
    · refine ⟨Kᶜ, hKc.isClosed.isOpen_compl, fun h => hxT (hKT h), ?_⟩
      exact contDiffOn_const.congr fun y hy => hF0 y hy.2
  obtain ⟨Ψ, hΨ, hΨc, hΨs, hΨe⟩ := exists_test_of_contDiffOn hO hFd hFc ((hFs.trans hKT).trans hTO)
  refine ⟨Ψ, hΨ, hΨc, ?_, fun y hy => ?_, fun y hy a => ?_⟩
  · intro y hy
    rw [hOT]; exact ⟨hΨs hy.1, hy.2⟩
  · rw [hΨe (extChartAt_target_subset_range p hy), hF, indicator_of_mem hy]; rfl
  · have hyH := extChartAt_target_subset_range p hy
    have hU : UniqueDiffWithinAt ℝ (range J) y := (𝓡∂ (m + 1)).uniqueDiffOn y hyH
    have h1 : fderiv ℝ Ψ y = fderivWithin ℝ Ψ (range J) y :=
      ((hΨ.differentiable (by simp)) y).fderivWithin hU |>.symm
    have h2 : Ψ =ᶠ[𝓝[range J] y] (ρ ∘ e.symm) :=
      Filter.eventually_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hy) fun z hz => by
        rw [hΨe (extChartAt_target_subset_range p hz), hF, indicator_of_mem hz]
    show fderiv ℝ Ψ y (axis a) = _
    rw [h1, h2.fderivWithin_eq_of_mem hyH]

end Tools

end LocalCalderon.T1Div
