module

public import Proof.LocalCalderon.CollarF1LevelCutoff
import Mathlib

/-! The boundary flux vanishes when the current's normal component
vanishes linearly at the inner level. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory Filter
open scoped ContDiff Topology BigOperators
variable {n : ℕ}

private theorem smoothStep_deriv_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  by_cases h₀ : t < 0
  · have h : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h₀] with z hz
      exact Real.smoothTransition.zero_of_nonpos hz.le
    rw [h.deriv_eq, deriv_const]
  · have h₁ : 1 < t := by
      by_contra! h
      exact ht ⟨le_of_not_gt h₀, h⟩
    have h : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h₁] with z hz
      exact Real.smoothTransition.one_of_one_le hz.le
    rw [h.deriv_eq, deriv_const]

private theorem smoothStep_deriv_bounded : ∃ B ≥ (0 : ℝ), ∀ t, |deriv Real.smoothTransition t| ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Icc (0 : ℝ) 1)
  refine ⟨|B|, abs_nonneg _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (by simpa only [Real.norm_eq_abs] using hB t ht : |deriv Real.smoothTransition t| ≤ B).trans
      (le_abs_self _)
  · rw [smoothStep_deriv_eq_zero ht, abs_zero]
    exact abs_nonneg _

theorem integral_level_flux_tendsto_zero {l : E n → ℝ} {V : E n → Fin n → ℝ} {D : ℝ}
    (hl : ContDiff ℝ 1 l) (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i))
    (hK : ∀ i, HasCompactSupport (fun y => V y i))
    (hD : 0 ≤ D) (hflux : ∀ x, |coordDot (fun i => d1 l i x) (V x)| ≤ D * |l x - 1|) :
    Tendsto (fun j => ∫ x, coordDot (fun i => d1 (levelStep l j) i x) (V x))
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := smoothStep_deriv_bounded
  let K := ⋃ i : Fin n, tsupport (fun y => V y i)
  have hKc : IsCompact K := isCompact_iUnion hK
  have hKm := hKc.measurableSet
  let flux := fun x => coordDot (fun i => d1 l i x) (V x)
  let f := fun j x => coordDot (fun i => d1 (levelStep l j) i x) (V x)
  have hsplit (j : ℕ) (x : E n) :
      f j x = deriv Real.smoothTransition (((j : ℝ) + 1) * (l x - 1)) * ((j : ℝ) + 1) * flux x := by
    simp only [f, flux, coordDot, d1_levelStep_eq (hl.differentiable one_ne_zero x),
      mul_assoc, Finset.mul_sum]
  have hbound : Integrable (K.indicator (fun _ => B * D)) :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hKc.measure_lt_top.ne)
  have hm (j : ℕ) : Continuous (f j) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (((levelStep_contDiff hl j).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hV i).continuous
  have hfin : Tendsto (fun j => ∫ x, f j x) atTop (𝓝 (∫ _ : E n, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j => (hm j).aestronglyMeasurable)
      hbound ?_ ?_
    · intro j
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        let N := (j : ℝ) + 1
        let t := N * (l x - 1)
        have hN : 0 < N := by dsimp [N]; positivity
        rw [hsplit]
        change ‖deriv Real.smoothTransition t * N * flux x‖ ≤ B * D
        by_cases ht : t ∈ Icc (0 : ℝ) 1
        · have ht' : N * |l x - 1| ≤ 1 := by
            rw [← abs_of_pos hN, ← abs_mul]
            exact (abs_of_nonneg ht.1).trans_le ht.2
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hN]
          calc
            _ ≤ B * N * |flux x| := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hb t) hN.le) (abs_nonneg _)
            _ ≤ B * N * (D * |l x - 1|) := mul_le_mul_of_nonneg_left (hflux x) (by positivity)
            _ = B * D * (N * |l x - 1|) := by ring
            _ ≤ B * D * 1 := mul_le_mul_of_nonneg_left ht' (mul_nonneg hB hD)
            _ = _ := mul_one _
        · rw [smoothStep_deriv_eq_zero ht, zero_mul, zero_mul, norm_zero]
          exact mul_nonneg hB hD
      · rw [indicator_of_notMem hx]
        have hzero (i : Fin n) : V x i = 0 := by
          have hi : x ∉ tsupport (fun y => V y i) := fun h => hx (mem_iUnion_of_mem i h)
          exact image_eq_zero_of_notMem_tsupport (f := fun y => V y i) hi
        simp [f, coordDot, hzero]
    · apply Eventually.of_forall
      intro x
      refine Tendsto.congr' (f₁ := fun _ : ℕ => (0 : ℝ)) ?_ tendsto_const_nhds
      by_cases hx : 1 < l x
      · obtain ⟨J, hJ⟩ := exists_nat_ge (l x - 1)⁻¹
        filter_upwards [eventually_ge_atTop J] with j hj
        have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have ht : 1 < ((j : ℝ) + 1) * (l x - 1) := by
          apply (div_lt_iff₀ (sub_pos.mpr hx)).mp
          rw [one_div]
          linarith only [hJ, hJj]
        rw [hsplit, smoothStep_deriv_eq_zero (fun h => ht.not_ge h.2), zero_mul, zero_mul]
      · apply Eventually.of_forall
        intro j
        change (0 : ℝ) = f j x
        rcases (le_of_not_gt hx).lt_or_eq with hlt | heq
        · have ht : ((j : ℝ) + 1) * (l x - 1) < 0 := by
            exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)
          rw [hsplit, smoothStep_deriv_eq_zero (fun h => ht.not_ge h.1), zero_mul, zero_mul]
        · have h0 := hflux x
          rw [heq, sub_self, abs_zero, mul_zero] at h0
          have he : flux x = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
          rw [hsplit, he, mul_zero]
  simpa only [integral_zero] using hfin

theorem integral_coordDiv_above_eq_zero {l : E n → ℝ} {V : E n → Fin n → ℝ} {D : ℝ}
    (hl : ContDiff ℝ 1 l) (hV : ∀ i, ContDiff ℝ 1 (fun y => V y i))
    (hK : ∀ i, HasCompactSupport (fun y => V y i))
    (hD : 0 ≤ D) (hflux : ∀ x, |coordDot (fun i => d1 l i x) (V x)| ≤ D * |l x - 1|) :
    (∫ x in {x | 1 < l x}, coordDiv V x) = 0 := by
  have hlim := integral_levelStep_tendsto hl.continuous (coordDiv_integrable hV hK)
  have hzero := (integral_level_flux_tendsto_zero hl hV hK hD hflux).neg
  apply tendsto_nhds_unique hlim
  simpa only [neg_zero, integral_coordDiv_test (levelStep_contDiff hl _) hV hK] using hzero

end LocalCalderon.Thm21.Geom.Energy
