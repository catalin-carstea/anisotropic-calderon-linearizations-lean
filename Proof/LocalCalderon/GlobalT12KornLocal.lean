module

public import Proof.LocalCalderon.GlobalT12KornHalf
import Mathlib

/-! # T12: localizing the tangential Korn argument inside a boundary chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

variable {n : ℕ}

private theorem memLp_compact_multiplier {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (E n)} {u : E n → F} (hu : MemLp u 2 μ) {a : E n → ℝ}
    (ha : Continuous a) (hac : HasCompactSupport a) : MemLp (fun x => a x • u x) 2 μ := by
  obtain ⟨C, hC⟩ := hac.exists_bound_of_continuous ha
  refine hu.of_le_mul (c := C) (ha.aestronglyMeasurable.smul hu.aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

private theorem partialD_product {a b : E n → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (i : Fin n) (x : E n) :
    partialD i (fun z => a z * b z) x = partialD i a x * b x + a x * partialD i b x := by
  have hp := congrArg (fun L : E n →L[ℝ] ℝ => L (axis i))
    ((ha x).hasFDerivAt.mul (hb x).hasFDerivAt).fderiv
  change partialD i (fun z => a z * b z) x =
    a x * partialD i b x + b x * partialD i a x at hp
  simpa [add_comm, mul_comm] using hp

private theorem mul_indicator_integral (S : Set (E n)) (hS : MeasurableSet S)
    (a b : E n → ℝ) : (∫ x, a x * S.indicator b x) = ∫ x in S, a x * b x := by
  rw [← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ S <;> simp [hx]

/-- Tangential Korn after a smooth compactly supported cutoff within the ambient boundary
chart. The distributional strains are supplied on its open positive side. -/
theorem exists_weak_tangentialDerivative_local {k : Fin n}
    {Ω : Set (E n)} (hΩ : IsOpen Ω) (s : Finset (Fin n)) (hk : k ∉ s)
    {u : E n → E n} {e : Fin n → Fin n → E n → ℝ}
    {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ω)
    (hu : MemLp u 2 (volume.restrict (Ω ∩ {x | 0 < x k})))
    (he : ∀ i ∈ s, ∀ j ∈ s, MemLp (e i j) 2 (volume.restrict (Ω ∩ {x | 0 < x k})))
    (hSym : ∀ i ∈ s, ∀ j ∈ s, ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω ∩ {x | 0 < x k} →
      (∫ x in Ω ∩ {x | 0 < x k}, φ x * e i j x) =
        -((∫ x in Ω ∩ {x | 0 < x k}, partialD i φ x * u x j) +
          ∫ x in Ω ∩ {x | 0 < x k}, partialD j φ x * u x i))
    {i j : Fin n} (hi : i ∈ s) (hj : j ∈ s) :
    ∃ g : E n → ℝ, MemLp g 2 volume ∧
      TauCeti.HasWeakLineDerivOn volume (⊤ : Opens (E n))
        (fun x => ((Ω ∩ {x | 0 < x k}).indicator (fun y => χ y • u y) x) j) g (axis i) := by
  let H := {x : E n | 0 < x k}
  let S := Ω ∩ H
  let μ := volume.restrict S
  have hS : MeasurableSet S :=
    (hΩ.inter (isOpen_lt continuous_const (EuclideanSpace.proj k).continuous)).measurableSet
  let Z : E n → E n := S.indicator (fun x => χ x • u x)
  let σ (a b : Fin n) : E n → ℝ :=
    fun x => χ x * e a b x + partialD a χ x * u x b + partialD b χ x * u x a
  have hZ : MemLp Z 2 volume := (memLp_indicator_iff_restrict hS.nullMeasurableSet).2
    (memLp_compact_multiplier hu hχ.continuous hχc)
  have huc (a : Fin n) : MemLp (fun x => u x a) 2 μ :=
    (EuclideanSpace.proj a : E n →L[ℝ] ℝ).comp_memLp' hu
  have hχ'd (a : Fin n) : Continuous (partialD a χ) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχ'c (a : Fin n) : HasCompactSupport (partialD a χ) := hχc.fderiv_apply ℝ (axis a)
  have hmul (a : Fin n) : MemLp (fun x => χ x * u x a) 2 μ :=
    memLp_compact_multiplier (huc a) hχ.continuous hχc
  have hdMul (a b : Fin n) : MemLp (fun x => partialD a χ x * u x b) 2 μ :=
    memLp_compact_multiplier (huc b) (hχ'd a) (hχ'c a)
  have hσ (a : Fin n) (ha : a ∈ s) (b : Fin n) (hb : b ∈ s) :
      MemLp (S.indicator (σ a b)) 2 volume := by
    apply (memLp_indicator_iff_restrict hS.nullMeasurableSet).2
    exact ((memLp_compact_multiplier (he a ha b hb) hχ.continuous hχc).add
      (hdMul a b)).add (hdMul b a)
  refine exists_weak_tangentialDerivative_flat s hk hZ hσ
    (fun x hx => indicator_of_notMem (fun hsx : x ∈ S => hx hsx.2) _)
    (fun _ _ _ _ x hx => indicator_of_notMem (fun hsx : x ∈ S => hx hsx.2) _)
    ?_ hi hj
  intro a ha b hb φ hφ hφc hφH
  have htest : tsupport (fun x => χ x * φ x) ⊆ S := fun x hx =>
    ⟨hχΩ (tsupport_mul_subset_left hx), hφH (tsupport_mul_subset_right hx)⟩
  have hp := hSym a ha b hb _ (hχ.mul hφ) hφc.mul_left htest
  have hmφ : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hmφ' (c : Fin n) : MemLp (partialD c φ) 2 μ :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (axis c))).restrict _
  have i₁ (c d : Fin n) : Integrable (fun x => φ x * (partialD c χ x * u x d)) μ :=
    (hmφ.restrict S).integrable_mul (hdMul c d)
  have i₂ (c d : Fin n) : Integrable (fun x => partialD c φ x * (χ x * u x d)) μ :=
    (hmφ' c).integrable_mul (hmul d)
  have i₃ : Integrable (fun x => φ x * (χ x * e a b x)) μ :=
    (hmφ.restrict S).integrable_mul (memLp_compact_multiplier (he a ha b hb) hχ.continuous hχc)
  have hproj (d : Fin n) (x : E n) :
      Z x d = S.indicator (fun y => χ y * u y d) x := by
    by_cases hx : x ∈ S <;> simp [Z, hx]
  simp only [hproj, mul_indicator_integral S hS]
  change (∫ x, φ x * σ a b x ∂μ) =
    -((∫ x, partialD a φ x * (χ x * u x b) ∂μ) + ∫ x, partialD b φ x * (χ x * u x a) ∂μ)
  have hparts (c d : Fin n) :
      (∫ x, partialD c (fun z => χ z * φ z) x * u x d ∂μ) =
        (∫ x, φ x * (partialD c χ x * u x d) ∂μ) +
          ∫ x, partialD c φ x * (χ x * u x d) ∂μ := by
    rw [← integral_add (i₁ c d) (i₂ c d)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change partialD c (fun z => χ z * φ z) x * u x d =
      φ x * (partialD c χ x * u x d) + partialD c φ x * (χ x * u x d)
    rw [partialD_product (hχ.differentiable (by simp)) (hφ.differentiable (by simp))]
    ring
  change (∫ x, χ x * φ x * e a b x ∂μ) = -((∫ x,
    partialD a (fun z => χ z * φ z) x * u x b ∂μ) + ∫ x,
    partialD b (fun z => χ z * φ z) x * u x a ∂μ) at hp
  rw [hparts a b, hparts b a] at hp
  have hσint :
      (∫ x, φ x * σ a b x ∂μ) = (∫ x, φ x * (χ x * e a b x) ∂μ) +
        (∫ x, φ x * (partialD a χ x * u x b) ∂μ) +
          ∫ x, φ x * (partialD b χ x * u x a) ∂μ := by
    have hinner := integral_add i₃ (i₁ a b)
    have houter := integral_add (i₃.add (i₁ a b)) (i₁ b a)
    simp only [Pi.add_apply] at hinner houter
    rw [hinner] at houter
    exact (integral_congr_ae (.of_forall fun x => by dsimp [σ]; ring)).trans houter
  rw [hσint, show (fun x => φ x * (χ x * e a b x)) = (fun x => χ x * φ x * e a b x)
      from funext fun _ => by ring, hp]
  ring

end LocalCalderon.Global.T12
