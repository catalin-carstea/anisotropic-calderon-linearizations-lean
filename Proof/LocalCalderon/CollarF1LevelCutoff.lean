module

public import Proof.LocalCalderon.CollarF1BoundaryFlux
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib

/-! Integrating a compactly supported current above the inner level by
smooth one-sided cutoff approximation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Filter
open scoped ContDiff Topology BigOperators
variable {n : ℕ}

def levelStep (l : E n → ℝ) (j : ℕ) (x : E n) : ℝ :=
  Real.smoothTransition (((j : ℝ) + 1) * (l x - 1))

theorem levelStep_contDiff {l : E n → ℝ} (hl : ContDiff ℝ 1 l) (j : ℕ) :
    ContDiff ℝ 1 (levelStep l j) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.mul (hl.sub (contDiff_const (c := (1 : ℝ)))))

theorem d1_levelStep_eq {l : E n → ℝ} {x : E n} (hl : DifferentiableAt ℝ l x)
    (j : ℕ) (i : Fin n) :
    d1 (levelStep l j) i x =
      (deriv Real.smoothTransition (((j : ℝ) + 1) * (l x - 1)) * ((j : ℝ) + 1)) * d1 l i x := by
  let K := (j : ℝ) + 1
  let a := fun y => K * (l y - 1)
  let s := Real.smoothTransition
  have hA := (hl.hasFDerivAt.sub_const 1).const_mul K
  have hs : DifferentiableAt ℝ s (a x) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) (a x)
  have H := hs.hasDerivAt.comp_hasFDerivAt x hA
  change fderiv ℝ (s ∘ a) x (axis i) = _
  rw [H.fderiv]
  change deriv s (a x) * (K * d1 l i x) = _
  ring

theorem d1_levelStep {l : E n → ℝ} {x : E n} (hl : DifferentiableAt ℝ l x) (j : ℕ) :
    ∃ c ≥ (0 : ℝ), ∀ i, d1 (levelStep l j) i x = c * d1 l i x :=
  ⟨_, mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity), d1_levelStep_eq hl j⟩

theorem levelStep_eventually {l : E n → ℝ} (x : E n) :
    (fun j => levelStep l j x) =ᶠ[atTop] fun _ =>
      {y | 1 < l y}.indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : 1 < l x
  · obtain ⟨J, hJ⟩ := exists_nat_ge (l x - 1)⁻¹
    filter_upwards [eventually_ge_atTop J] with j hj
    have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have ht : 1 ≤ ((j : ℝ) + 1) * (l x - 1) := by
      apply (div_le_iff₀ (sub_pos.mpr hx)).mp
      rw [one_div]
      linarith only [hJ, hJj]
    rw [levelStep, Real.smoothTransition.one_of_one_le ht]
    exact (indicator_of_mem (show x ∈ {y | 1 < l y} from hx) (fun _ => (1 : ℝ))).symm
  · apply Eventually.of_forall
    intro j
    have hnon : ((j : ℝ) + 1) * (l x - 1) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt hx))
    change levelStep l j x = {y | 1 < l y}.indicator (fun _ => (1 : ℝ)) x
    rw [levelStep, Real.smoothTransition.zero_of_nonpos hnon,
      indicator_of_notMem (show x ∉ {y | 1 < l y} from hx)]

theorem integral_levelStep_tendsto {l F : E n → ℝ} (hl : Continuous l) (hF : Integrable F) :
    Tendsto (fun j => ∫ x, levelStep l j x * F x) atTop (𝓝 (∫ x in {x | 1 < l x}, F x)) := by
  let U := {x | 1 < l x}
  have hU : MeasurableSet U := (isOpen_lt continuous_const hl).measurableSet
  rw [← integral_indicator hU]
  have hm (j : ℕ) : Continuous (levelStep l j) :=
    Real.smoothTransition.continuous.comp
      (continuous_const.mul (hl.sub (continuous_const (y := (1 : ℝ)))))
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
    (fun j => (hm j).aestronglyMeasurable.mul hF.aestronglyMeasurable) hF.norm ?_ ?_
  · intro j
    apply Eventually.of_forall
    intro x
    rw [levelStep, norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · apply Eventually.of_forall
    intro x
    apply Tendsto.congr' (f₁ := fun _ : ℕ => U.indicator F x) _ tendsto_const_nhds
    filter_upwards [levelStep_eventually (l := l) x] with j hj
    rw [hj]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {y | 1 < l y} from hx), one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ {y | 1 < l y} from hx), zero_mul]


theorem coordDiv_integrable {V : E n → Fin n → ℝ}
    (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i))
    (hK : ∀ i, HasCompactSupport (fun y => V y i)) : Integrable (coordDiv V) := by
  refine integrable_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact ((hV i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  · exact (hK i).fderiv_apply ℝ (axis i)

theorem integral_coordDiv_test {χ : E n → ℝ} {V : E n → Fin n → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i))
    (hK : ∀ i, HasCompactSupport (fun y => V y i)) :
    (∫ x, χ x * coordDiv V x) = -(∫ x, coordDot (fun i => d1 χ i x) (V x)) := by
  have hχV (i : Fin n) : ContDiff ℝ 1 (fun y => χ y * V y i) := hχ.mul (hV i)
  have hχK (i : Fin n) : HasCompactSupport (fun y => χ y * V y i) := (hK i).mul_left
  have hI : Integrable (coordDiv (fun y i => χ y * V y i)) := coordDiv_integrable hχV hχK
  have hterm : Integrable (fun x => coordDot (fun i => d1 χ i x) (V x)) := by
    refine integrable_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hV i).continuous
    · exact (hK i).mul_left
  have hpt (x : E n) : coordDiv (fun y i => χ y * V y i) x =
      coordDot (fun i => d1 χ i x) (V x) + χ x * coordDiv V x :=
    coordDiv_scale (hχ.differentiable one_ne_zero x) (fun i => (hV i).differentiable one_ne_zero x)
  have hfirst : Integrable (fun x => χ x * coordDiv V x) :=
    (hI.sub hterm).congr (Eventually.of_forall fun x => by
      change coordDiv (fun y i => χ y * V y i) x - coordDot (fun i => d1 χ i x) (V x) = _
      simp only [hpt, add_sub_cancel_left])
  have hzero := integral_coordDiv_zero hχV hχK
  rw [show (coordDiv (fun y i => χ y * V y i)) = _ from funext hpt,
    integral_add hterm hfirst] at hzero
  linarith

theorem integral_coordDiv_above_le_zero {l : E n → ℝ} {V : E n → Fin n → ℝ}
    (hl : ContDiff ℝ 1 l) (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i))
    (hK : ∀ i, HasCompactSupport (fun y => V y i))
    (hflux : ∀ x, 0 ≤ coordDot (fun i => d1 l i x) (V x)) :
    (∫ x in {x | 1 < l x}, coordDiv V x) ≤ 0 := by
  have hlim := integral_levelStep_tendsto hl.continuous (coordDiv_integrable hV hK)
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro j
  rw [integral_coordDiv_test (levelStep_contDiff hl j) hV hK, neg_nonpos]
  apply integral_nonneg
  intro x
  obtain ⟨c, hc, hd⟩ := d1_levelStep (hl.differentiable one_ne_zero x) j
  have hh : coordDot (fun i => d1 (levelStep l j) i x) (V x) =
      c * coordDot (fun i => d1 l i x) (V x) := by
    simp only [coordDot, hd, mul_assoc, Finset.mul_sum]
  change 0 ≤ coordDot (fun i => d1 (levelStep l j) i x) (V x)
  rw [hh]
  exact mul_nonneg hc (hflux x)

end LocalCalderon.Thm21.Geom.Energy
