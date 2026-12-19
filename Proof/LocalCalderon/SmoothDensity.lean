module

public import Proof.LocalCalderon.SmoothDensityLocal
import Mathlib

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.SmoothDens
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Manifold

section Conv

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

theorem qform_add_le (g : Metric n M) (x : M) (a b : TangentSpace (𝓡∂ n) x →L[ℝ] ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * (a + b) (axis i) * (a + b) (axis j) ≤
      2 * (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * a (axis i) * a (axis j)) +
      2 * (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * b (axis i) * b (axis j)) := by
  have h := qform_nonneg g x (a - b)
  have h2 : (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * (a + b) (axis i) * (a + b) (axis j)) +
      (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * (a - b) (axis i) * (a - b) (axis j)) =
      2 * (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * a (axis i) * a (axis j)) +
      2 * (∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j * b (axis i) * b (axis j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e1 : (a + b) (axis i) = a (axis i) + b (axis i) := rfl
    have e2 : (a + b) (axis j) = a (axis j) + b (axis j) := rfl
    have e3 : (a - b) (axis i) = a (axis i) - b (axis i) := rfl
    have e4 : (a - b) (axis j) = a (axis j) - b (axis j) := rfl
    rw [e1, e2, e3, e4]; ring
  linarith

theorem fns_add_le (g : Metric n M) (x : M) (α β : TangentSpace (𝓡∂ n) x →L[ℝ] ℂ) :
    fns g x (α + β) ≤ 2 * fns g x α + 2 * fns g x β := by
  rw [fns_eq_re_im, fns_eq_re_im g x α, fns_eq_re_im g x β, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add]
  have h1 := qform_add_le g x (Complex.reCLM.comp α) (Complex.reCLM.comp β)
  have h2 := qform_add_le g x (Complex.imCLM.comp α) (Complex.imCLM.comp β)
  linarith

end Conv

section Closure

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓡∂ (m + 1)

theorem approx_zero (g : Metric (m + 1) M) (μ : Measure M) :
    Approx g μ (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ => 0, fun k => ⟨contMDiff_const, fun _ _ => rfl⟩, fun _ _ => 0,
    fun _ => aemeasurable_const, fun k x => ?_, by simp⟩
  have h : fns g x (0 : TangentSpace J x →L[ℝ] ℂ) = 0 := by
    unfold fns
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have e : ∀ k : Fin (m + 1), (0 : TangentSpace J x →L[ℝ] ℂ) (axis k) = 0 := fun k => rfl
    rw [e i, e j]; simp
  have hz : dform (n := m + 1) (fun _ : M => (0 : ℂ)) x = 0 := by
    unfold dform; exact mfderiv_const
  show ENNReal.ofReal (‖(0 : ℂ) - 0‖ ^ 2 + fns g x (dform (n := m + 1) (fun _ : M => (0 : ℂ)) x - 0))
    ≤ 0
  rw [hz, sub_self (0 : TangentSpace J x →L[ℝ] ℂ), h]
  simp

theorem approx_add {g : Metric (m + 1) M} {μ : Measure M} {P₁ P₂ : M → ℂ}
    {D₁ D₂ : Form (m + 1) M} (h₁ : Approx g μ P₁ D₁) (h₂ : Approx g μ P₂ D₂) :
    Approx g μ (fun x => P₁ x + P₂ x) (fun x => D₁ x + D₂ x) := by
  obtain ⟨v₁, hv₁, H₁, hm₁, hle₁, ht₁⟩ := h₁
  obtain ⟨v₂, hv₂, H₂, hm₂, hle₂, ht₂⟩ := h₂
  refine ⟨fun k x => v₁ k x + v₂ k x, fun k => ⟨(hv₁ k).1.add (hv₂ k).1, fun x hx => ?_⟩,
    fun k x => 2 * H₁ k x + 2 * H₂ k x, fun k => ((hm₁ k).const_mul 2).add ((hm₂ k).const_mul 2),
    fun k x => ?_, ?_⟩
  · simp [(hv₁ k).2 hx, (hv₂ k).2 hx]
  · have hd : dform (n := m + 1) (fun x => v₁ k x + v₂ k x) x =
        dform (v₁ k) x + dform (v₂ k) x := dform_add (hv₁ k).1 (hv₂ k).1 x
    have hα : dform (n := m + 1) (fun x => v₁ k x + v₂ k x) x - (D₁ x + D₂ x) =
        (dform (v₁ k) x - D₁ x) + (dform (v₂ k) x - D₂ x) := by
      rw [hd]; abel
    have hf := fns_add_le g x (dform (v₁ k) x - D₁ x) (dform (v₂ k) x - D₂ x)
    have hn : ‖v₁ k x + v₂ k x - (P₁ x + P₂ x)‖ ^ 2 ≤
        2 * ‖v₁ k x - P₁ x‖ ^ 2 + 2 * ‖v₂ k x - P₂ x‖ ^ 2 := by
      have : v₁ k x + v₂ k x - (P₁ x + P₂ x) = (v₁ k x - P₁ x) + (v₂ k x - P₂ x) := by ring
      rw [this]
      have := norm_add_le (v₁ k x - P₁ x) (v₂ k x - P₂ x)
      have h3 := pow_le_pow_left₀ (norm_nonneg _) this 2
      nlinarith [norm_nonneg (v₁ k x - P₁ x), norm_nonneg (v₂ k x - P₂ x),
        sq_nonneg (‖v₁ k x - P₁ x‖ - ‖v₂ k x - P₂ x‖)]
    have e1 : 0 ≤ ‖v₁ k x - P₁ x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x :=
      add_nonneg (sq_nonneg _) (fns_nonneg g x _)
    have e2 : 0 ≤ ‖v₂ k x - P₂ x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x :=
      add_nonneg (sq_nonneg _) (fns_nonneg g x _)
    have hmain : ‖v₁ k x + v₂ k x - (P₁ x + P₂ x)‖ ^ 2 + formNormSq g
        (fun x => dform (n := m + 1) (fun x => v₁ k x + v₂ k x) x - (D₁ x + D₂ x)) x ≤
        2 * (‖v₁ k x - P₁ x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x) +
        2 * (‖v₂ k x - P₂ x‖ ^ 2 + formNormSq g (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x) := by
      rw [formNormSq_eq_fns, hα]
      have a1 : formNormSq g (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x =
        fns g x (dform (v₁ k) x - D₁ x) := rfl
      have a2 : formNormSq g (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x =
        fns g x (dform (v₂ k) x - D₂ x) := rfl
      rw [a1, a2]; linarith
    calc _ ≤ ENNReal.ofReal (2 * (‖v₁ k x - P₁ x‖ ^ 2 + formNormSq g
            (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x) +
          2 * (‖v₂ k x - P₂ x‖ ^ 2 + formNormSq g
            (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x)) := ENNReal.ofReal_le_ofReal hmain
      _ = 2 * ENNReal.ofReal (‖v₁ k x - P₁ x‖ ^ 2 + formNormSq g
            (fun x => dform (n := m + 1) (v₁ k) x - D₁ x) x) +
          2 * ENNReal.ofReal (‖v₂ k x - P₂ x‖ ^ 2 + formNormSq g
            (fun x => dform (n := m + 1) (v₂ k) x - D₂ x) x) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num)]
        simp
      _ ≤ _ := add_le_add (mul_le_mul' le_rfl (hle₁ k x)) (mul_le_mul' le_rfl (hle₂ k x))
  · have h := (ENNReal.Tendsto.const_mul ht₁ (a := 2) (Or.inr (by simp))).add
      (ENNReal.Tendsto.const_mul ht₂ (a := 2) (Or.inr (by simp)))
    simp only [mul_zero, add_zero] at h
    refine h.congr fun k => ?_
    rw [lintegral_add_left' ((hm₁ k).const_mul 2), lintegral_const_mul'' _ (hm₁ k),
      lintegral_const_mul'' _ (hm₂ k)]

theorem approx_finset_sum {ι : Type*} {g : Metric (m + 1) M} {μ : Measure M} (s : Finset ι)
    (P : ι → M → ℂ) (D : ι → Form (m + 1) M) (h : ∀ i ∈ s, Approx g μ (P i) (D i)) :
    Approx g μ (fun x => ∑ i ∈ s, P i x) (fun x => ∑ i ∈ s, D i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using approx_zero g μ
  | insert a s ha ih =>
    have h1 := approx_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1

theorem dform_finset_sum {ι : Type*} (s : Finset ι) (v : ι → M → ℂ)
    (hv : ∀ i ∈ s, ContMDiff J 𝓘(ℝ, ℂ) ∞ (v i)) (x : M) :
    dform (n := m + 1) (fun y => ∑ i ∈ s, v i y) x = ∑ i ∈ s, dform (n := m + 1) (v i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold dform; exact mfderiv_const
  | insert a s ha ih =>
    have hs : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun y => ∑ i ∈ s, v i y) := by
      refine ContMDiff.sum fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have h1 : (fun y => ∑ i ∈ insert a s, v i y) = v a + (fun y => ∑ i ∈ s, v i y) := by
      funext y; simp [Finset.sum_insert ha]
    rw [h1, dform_add (hv a (Finset.mem_insert_self a s)) hs, ih fun i hi =>
      hv i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

theorem smoothDensity_succ (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ) :
    SmoothDensity g μ := by
  intro u Du hu
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := J) (ι := M) isClosed_univ
    (fun x => (extChartAt J x).source) (fun x => isOpen_extChartAt_source x)
    (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
  have hfin : {i | (Function.support (f i) ∩ (univ : Set M)).Nonempty}.Finite :=
    f.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  set s := hfin.toFinset with hs
  have hsum : ∀ x, ∑ i ∈ s, f i x = 1 := by
    intro x
    rw [← f.sum_eq_one (Set.mem_univ x)]
    symm
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simp only [Function.mem_support] at hi
    simp only [hs, Finite.coe_toFinset, mem_ofPred_eq]
    exact ⟨x, hi, mem_univ x⟩
  have hap := approx_finset_sum (g := g) (μ := μ) s
    (fun j x => (f j x : ℂ) * u x)
    (fun j x => (f j x : ℂ) • Du x + u x • dform (n := m + 1) (fun x => (f j x : ℂ)) x)
    (fun j _ => approx_piece hμ hu j (f j).contMDiff (hf j))
  have hP : (fun x => ∑ j ∈ s, (f j x : ℂ) * u x) = u := by
    funext x
    rw [← Finset.sum_mul]
    have : ∑ j ∈ s, (f j x : ℂ) = 1 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (hsum x)
    rw [this, one_mul]
  have hD : (fun x => ∑ j ∈ s, ((f j x : ℂ) • Du x +
      u x • dform (n := m + 1) (fun x => (f j x : ℂ)) x)) = Du := by
    funext x
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum]
    have h1 : ∑ j ∈ s, (f j x : ℂ) = 1 := by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (hsum x)
    have h2 : ∑ j ∈ s, dform (n := m + 1) (fun x => (f j x : ℂ)) x = 0 := by
      rw [← dform_finset_sum s (fun j x => (f j x : ℂ))
        (fun j _ => (Complex.ofRealCLM.contDiff.contMDiff).comp (f j).contMDiff) x]
      have : (fun y => ∑ j ∈ s, (f j y : ℂ)) = fun _ => (1 : ℂ) := by
        funext y; exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (hsum y)
      rw [this]; unfold dform; exact mfderiv_const
    rw [h1, h2]; simp
  rw [hP, hD] at hap
  obtain ⟨v, hv, H, hm, hle, ht⟩ := hap
  refine ⟨v, hv, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun k => lintegral_mono fun x => hle k x⟩

end Closure

theorem smoothDensity {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    (g : Metric n M) {μ : Measure M} (hμ : MetricVolume g μ) : SmoothDensity g μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact smoothDensity_succ g hμ

end LocalCalderon.SmoothDens
