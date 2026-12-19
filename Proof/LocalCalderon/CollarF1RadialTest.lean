module

public import Proof.LocalCalderon.CollarF1CurrentTest
public import Proof.LocalCalderon.CollarF1RadialIdentity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib

/-! The multiplier that vanishes at the inner level yields a zero radial flux. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Filter
open scoped ContDiff Topology BigOperators Matrix
variable {n : ℕ}

theorem rellichCurrent_scale {A : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : E n → Fin n → ℝ} {u w : E n → ℝ} (x : E n) (i : Fin n) :
    rellichCurrent A (fun y j => w y * V y j) u x i =
      w x * rellichCurrent A V u x i := by
  simp only [rellichCurrent, coordDot, mul_assoc, ← Finset.mul_sum]
  ring

private theorem normalFlux_scaled_bound {a : ℝ → ℝ} {l u : E n → ℝ}
    {A : E n → Matrix (Fin n) (Fin n) ℝ} {V : E n → Fin n → ℝ} {J : E n → ℝ}
    (ha : ContinuousOn a (Ioi 0)) (ha₁ : DifferentiableAt ℝ a 1) (ha0 : a 1 = 0)
    (hl : ContDiff ℝ 1 l) (hlp : ∀ x, 0 < l x)
    (hA : ∀ i j, ContDiff ℝ 1 (fun y => A y i j)) (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i))
    (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) (hJ : Continuous J) :
    ∃ D ≥ (0 : ℝ), ∀ x, |coordDot (fun i => d1 l i x)
        (fun i => J x * rellichCurrent A (fun y j => a (l y) * V y j) u x i)| ≤ D * |l x - 1| := by
  let f := fun x => coordDot (fun i => d1 l i x) (fun i => J x * rellichCurrent A V u x i)
  have hF : Continuous f := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hl.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hJ.mul (rellichCurrent_contDiff hA hV hu i).continuous)
  have ht : ContinuousOn (dslope a 1) (Ioi 0) :=
    (continuousOn_dslope (Ioi_mem_nhds zero_lt_one)).2 ⟨ha, ha₁⟩
  have htl : ContinuousOn (fun x => dslope a 1 (l x)) (tsupport u) :=
    ht.comp hl.continuous.continuousOn (fun x _ => hlp x)
  obtain ⟨D, hD⟩ := huc.exists_bound_of_continuousOn (htl.mul hF.continuousOn)
  refine ⟨|D|, abs_nonneg _, fun x => ?_⟩
  have hf :
      coordDot (fun i => d1 l i x)
        (fun i => J x * rellichCurrent A (fun y j => a (l y) * V y j) u x i) = a (l x) * f x := by
    simp only [f, coordDot, rellichCurrent_scale, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hf]
  by_cases hx : x ∈ tsupport u
  · have he : a (l x) = (l x - 1) * dslope a 1 (l x) := by
      simpa only [smul_eq_mul, ha0, sub_zero] using (sub_smul_dslope a 1 (l x)).symm
    have hb : |dslope a 1 (l x) * f x| ≤ |D| :=
      (by simpa only [Real.norm_eq_abs, Pi.mul_apply] using hD x hx : |dslope a 1 (l x) * f x| ≤ D).trans
        (le_abs_self _)
    rw [he, mul_assoc, abs_mul, mul_comm |D|]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  · have hf0 : f x = 0 := by simp [f, coordDot, rellichCurrent_zero_off hx]
    rw [hf0, mul_zero, abs_zero]
    positivity

theorem integral_covRellich_scaled_above_eq_zero {g : MetricField n}
    {A : E n → Matrix (Fin n) (Fin n) ℝ} {V : E n → Fin n → ℝ} {u l : E n → ℝ} {a : ℝ → ℝ}
    (hg : ∀ x i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hdet : ∀ x, 0 < (g x).det) (hsym : ∀ x, (g x).transpose = g x)
    (hJ : ContDiff ℝ 1 (Jg g)) (hA : ∀ i j, ContDiff ℝ 1 (fun y => A y i j))
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i)) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (hl : ContDiff ℝ 1 l) (hlp : ∀ x, 0 < l x)
    (ha : ContinuousOn a (Ioi 0)) (ha₁ : DifferentiableAt ℝ a 1) (ha0 : a 1 = 0)
    (haL : ContDiff ℝ 1 (a ∘ l)) :
    (∫ x in {x | 1 < l x}, Jg g x *
      covDiv g (rellichCurrent A (fun y j => a (l y) * V y j) u) x) = 0 := by
  obtain ⟨D, hD, hf⟩ := normalFlux_scaled_bound ha ha₁ ha0 hl hlp hA hV hu huc hJ.continuous
  exact integral_covRellich_above_eq_zero hg hdet hsym hJ hA (fun i => haL.mul (hV i)) hu huc hl hD hf

end LocalCalderon.Thm21.Geom.Energy
