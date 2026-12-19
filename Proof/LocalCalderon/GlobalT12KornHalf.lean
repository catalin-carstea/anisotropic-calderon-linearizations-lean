module

public import Proof.LocalCalderon.GlobalT12KornWeak
import Mathlib

/-! # T12: tangential derivatives commute with zero extension across a flat face -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12
open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

variable {n : ℕ}

private def cutoffFace (k : Fin n) (m : ℕ) (x : E n) : ℝ :=
  Real.smoothTransition ((m + 1 : ℝ) * x k - 1)

private theorem contDiff_cutoffFace (k : Fin n) (m : ℕ) : ContDiff ℝ ∞ (cutoffFace k m) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (EuclideanSpace.proj k : E n →L[ℝ] ℝ).contDiff).sub contDiff_const)

private theorem partialD_cutoffFace {k i : Fin n} (hi : i ≠ k) (m : ℕ) (x : E n) :
    partialD i (cutoffFace k m) x = 0 := by
  let a : E n → ℝ := fun y => (m + 1 : ℝ) * y k - 1
  have ha : HasFDerivAt a ((m + 1 : ℝ) • (EuclideanSpace.proj k : E n →L[ℝ] ℝ)) x :=
    (((EuclideanSpace.proj k : E n →L[ℝ] ℝ).hasFDerivAt).const_mul (m + 1 : ℝ)).sub_const 1
  have hb := (Real.smoothTransition.contDiffAt (n := 1) (x := a x)).differentiableAt (by simp)
  have hc := (hb.hasFDerivAt.comp x ha).fderiv
  change fderiv ℝ (Real.smoothTransition ∘ a) x (axis i) = 0
  rw [hc]
  simp [axis, Ne.symm hi]

private theorem cutoffFace_mul_tsupport {φ : E n → ℝ} (m : ℕ) (k : Fin n) :
    tsupport (fun x => cutoffFace k m x * φ x) ⊆ {x | 0 < x k} := by
  have hm : 0 < (m + 1 : ℝ) := by positivity
  have hclosed : IsClosed {x : E n | (1 : ℝ) ≤ (m + 1 : ℝ) * x k} :=
    isClosed_le continuous_const (continuous_const.mul
      (EuclideanSpace.proj k : E n →L[ℝ] ℝ).continuous)
  refine (closure_minimal (fun x hx => ?_) hclosed).trans fun x hx => ?_
  · change (1 : ℝ) ≤ (m + 1 : ℝ) * x k
    by_contra! hn
    have hz : cutoffFace k m x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    exact hx (by simp [hz])
  · change 1 ≤ (m + 1 : ℝ) * x k at hx
    exact pos_of_mul_pos_right (by linarith : 0 < (m + 1 : ℝ) * x k) hm.le

private theorem tendsto_cutoffFace_integral (k : Fin n) {F : E n → ℝ}
    (hF : Integrable F) (h0 : ∀ x, ¬ 0 < x k → F x = 0) :
    Tendsto (fun m => ∫ x, cutoffFace k m x * F x) atTop (𝓝 (∫ x, F x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
    (fun m => (contDiff_cutoffFace k m).continuous.aestronglyMeasurable.mul
      hF.aestronglyMeasurable) hF.norm (fun m => .of_forall fun x => ?_)
    (.of_forall fun x => ?_)
  · rw [cutoffFace, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · by_cases hx : 0 < x k
    · obtain ⟨a, ha⟩ := exists_nat_ge (2 / x k)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop a] with m hm
      have h2 : 2 ≤ (m + 1 : ℝ) * x k := by
        apply (div_le_iff₀ hx).1
        exact ha.trans (by exact_mod_cast (Nat.le_succ_of_le hm))
      have hχ : cutoffFace k m x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      simp [hχ]
    · simp only [h0 x hx, mul_zero]
      exact tendsto_const_nhds

/-- Zero extension across the horizontal face preserves the distributional symmetric gradient
in the tangential directions. No normal derivative of the zero extension is needed. -/
theorem symmetricDerivative_of_flat_extension {k i j : Fin n} (hi : i ≠ k) (hj : j ≠ k)
    {u : E n → E n} (hu : MemLp u 2 volume) {e : E n → ℝ} (he : MemLp e 2 volume)
    (hu₀ : ∀ x, ¬ 0 < x k → u x = 0) (he₀ : ∀ x, ¬ 0 < x k → e x = 0)
    (hSym : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {x | 0 < x k} →
      (∫ x, φ x * e x) = -((∫ x, partialD i φ x * u x j) + ∫ x, partialD j φ x * u x i)) :
    SymmetricDerivative u i j e := by
  intro φ hφ hc
  let ψ (m : ℕ) : E n → ℝ := fun x => cutoffFace k m x * φ x
  have hψ (m : ℕ) : ContDiff ℝ ∞ (ψ m) := (contDiff_cutoffFace k m).mul hφ
  have hψc (m : ℕ) : HasCompactSupport (ψ m) := hc.mul_left
  have hψd (a : Fin n) (ha : a ≠ k) (m : ℕ) (x : E n) :
      partialD a (ψ m) x = cutoffFace k m x * partialD a φ x := by
    have ha' := ((contDiff_cutoffFace k m).differentiable (by simp) x).hasFDerivAt
    have hφ' := (hφ.differentiable (by simp) x).hasFDerivAt
    have hmul := congrArg (fun L : E n →L[ℝ] ℝ => L (axis a)) (ha'.mul hφ').fderiv
    change partialD a (ψ m) x = cutoffFace k m x * partialD a φ x +
      φ x * partialD a (cutoffFace k m) x at hmul
    simpa only [partialD_cutoffFace ha, mul_zero, add_zero] using hmul
  have hmφ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hmd (a : Fin n) : MemLp (partialD a φ) 2 volume :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (axis a))
  have hleft := tendsto_cutoffFace_integral k (hmφ.integrable_mul he) (fun x hx => by simp [he₀ x hx])
  have hright (a b : Fin n) :=
    tendsto_cutoffFace_integral k ((hmd a).integrable_mul
      ((EuclideanSpace.proj b : E n →L[ℝ] ℝ).comp_memLp' hu))
      (fun x hx => by simp [Function.comp_def, hu₀ x hx])
  have heq (m : ℕ) :
      (∫ x, cutoffFace k m x * (φ x * e x)) =
        -((∫ x, cutoffFace k m x * (partialD i φ x * u x j)) +
          ∫ x, cutoffFace k m x * (partialD j φ x * u x i)) := by
    have h := hSym (ψ m) (hψ m) (hψc m) (cutoffFace_mul_tsupport m k)
    simpa only [hψd i hi, hψd j hj, ψ, mul_assoc] using h
  exact tendsto_nhds_unique (hleft.congr heq) ((hright i j |>.add (hright j i)).neg)

/-- Tangential Korn up to a flat face for values and strains already extended by zero outside. -/
theorem exists_weak_tangentialDerivative_flat {k : Fin n} (s : Finset (Fin n)) (hk : k ∉ s)
    {u : E n → E n} (hu : MemLp u 2 volume)
    {e : Fin n → Fin n → E n → ℝ} (he : ∀ i ∈ s, ∀ j ∈ s, MemLp (e i j) 2 volume)
    (hu₀ : ∀ x, ¬ 0 < x k → u x = 0)
    (he₀ : ∀ i ∈ s, ∀ j ∈ s, ∀ x, ¬ 0 < x k → e i j x = 0)
    (hSym : ∀ i ∈ s, ∀ j ∈ s, ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {x | 0 < x k} →
      (∫ x, φ x * e i j x) = -((∫ x, partialD i φ x * u x j) + ∫ x, partialD j φ x * u x i))
    {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) :
    ∃ g : E n → ℝ, MemLp g 2 volume ∧
      TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E n)) (fun x => u x j) g (axis i) :=
  exists_weak_tangentialDerivative s hu he
    (fun a ha b hb => symmetricDerivative_of_flat_extension
      (show a ≠ k from fun eq => hk (eq ▸ ha)) (show b ≠ k from fun eq => hk (eq ▸ hb)) hu (he a ha b hb)
      hu₀ (he₀ a ha b hb) (hSym a ha b hb)) hi hj

end LocalCalderon.Global.T12
