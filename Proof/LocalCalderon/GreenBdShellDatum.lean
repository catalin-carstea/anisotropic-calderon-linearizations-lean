module

public import Proof.LocalCalderon.GreenBdCutoffCoefficients
import Proof.LocalCalderon.InteriorH2Jet
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Set TauCeti
open LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.Cross
open scoped ENNReal ContDiff

variable {n : ℕ}

/-- The datum left by a cutoff is supported in the transition region and its
(L^2) norm is controlled by the first jet there. -/
theorem cutoff_datum_l2 {V : Opens (E n)} {S : Set (E n)} (hS : IsCompact S) (hSV : S ⊆ V)
    {b : Fin n → E n → ℂ} {c : E n → ℂ}
    (hb : ∀ i, TestFn V (b i) ∧ tsupport (b i) ⊆ S) (hc : TestFn V c ∧ tsupport c ⊆ S) :
    ∃ C ≥ (0 : ℝ), ∀ {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ},
      MemLp u 2 (volume.restrict S) → MemLp Du 2 (volume.restrict S) →
      let e := fun x => (∑ i, (d1 (b i) i x * u x + b i x * Du x (axis i))) - c x * u x
      AdmD S e ∧ lpNorm e 2 volume ≤
        C * (lpNorm u 2 (volume.restrict S) + lpNorm Du 2 (volume.restrict S)) := by
  let Z := fun x => (∑ i, (‖d1 (b i) i x‖ + ‖b i x‖)) + ‖c x‖
  have hZ : Continuous Z := by
    exact (continuous_finsetSum _ fun i _ => ((continuous_d1 (hb i).1.1 i).norm).add
      (hb i).1.1.continuous.norm).add hc.1.1.continuous.norm
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn hZ.continuousOn
  let C := max D 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro u Du hu hDu e
  have he0 : ∀ x ∉ S, e x = 0 := by
    intro x hx
    have hb0 i := image_eq_zero_of_notMem_tsupport (fun h => hx ((hb i).2 h))
    have hd0 i := image_eq_zero_of_notMem_tsupport (fun h => hx ((hb i).2 (IH.tsupport_d1_subset i h)))
    have hc0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hc.2 h))
    simp [e, hb0, hd0, hc0]
  let μ := (volume : Measure (E n)).restrict S
  have hDaxis i : MemLp (fun x => Du x (axis i)) 2 μ :=
    hDu.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℂ (axis i))
  have hBm i : MemLp (b i) ⊤ μ :=
    ((hb i).1.1.continuous.memLp_of_hasCompactSupport (hb i).1.2.1).restrict S
  have hDm i : MemLp (d1 (b i) i) ⊤ μ :=
    ((continuous_d1 (hb i).1.1 i).memLp_of_hasCompactSupport
      ((hb i).1.2.1.fderiv_apply (𝕜 := ℝ) (axis i))).restrict S
  have hcm : MemLp c ⊤ μ := (hc.1.1.continuous.memLp_of_hasCompactSupport hc.1.2.1).restrict S
  have hm : MemLp e 2 μ := by
    have hh := (memLp_finsetSum' Finset.univ (fun i _ => ((hDm i).mul (r := 2) hu).add
      ((hBm i).mul (r := 2) (hDaxis i)))).sub (hcm.mul (r := 2) hu)
    refine hh.ae_eq (.of_forall fun y => ?_)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.mul_apply, e]
  have hI : S.indicator e = e := by
    funext y
    by_cases hy : y ∈ S
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, he0 y hy]
  have hMv : MemLp e 2 volume := by
    rw [← hI, memLp_indicator_iff_restrict hS.isClosed.measurableSet.nullMeasurableSet]
    exact hm
  have hnorm : lpNorm e 2 volume = lpNorm e 2 μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← eLpNorm_indicator_eq_eLpNorm_restrict
      hS.isClosed.measurableSet.nullMeasurableSet, hI]
  refine ⟨⟨hMv, he0⟩, ?_⟩
  rw [hnorm]
  have hs : MemLp (fun x => ‖u x‖ + ‖Du x‖) 2 μ := hu.norm.add hDu.norm
  have hpt : ∀ᵐ x ∂μ, ‖e x‖ ≤ C * ‖‖u x‖ + ‖Du x‖‖ := by
    filter_upwards [ae_restrict_mem hS.isClosed.measurableSet] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have haxis (i : Fin n) : ‖Du x (axis i)‖ ≤ ‖Du x‖ := by
      simpa [axis, PiLp.norm_single] using (Du x).le_opNorm (axis i)
    have hs i : ‖d1 (b i) i x * u x + b i x * Du x (axis i)‖ ≤
        (‖d1 (b i) i x‖ + ‖b i x‖) * (‖u x‖ + ‖Du x‖) := by
      apply (norm_add_le _ _).trans
      simp only [norm_mul]
      have hh := mul_le_mul_of_nonneg_left (haxis i) (norm_nonneg (b i x))
      nlinarith [mul_nonneg (norm_nonneg (d1 (b i) i x)) (norm_nonneg (Du x)),
        mul_nonneg (norm_nonneg (b i x)) (norm_nonneg (u x))]
    have hzc : Z x ≤ C := by
      exact (le_abs_self _).trans ((hD x hx).trans (le_max_left _ _))
    dsimp only [e]
    apply (norm_sub_le _ _).trans
    apply ((add_le_add (norm_sum_le _ _) (le_of_eq (norm_mul _ _))).trans ?_)
    apply (add_le_add (Finset.sum_le_sum fun i _ => hs i)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg (Du x)))
        (norm_nonneg (c x)))).trans
    rw [← Finset.sum_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right hzc (by positivity)
  have hsum := lpNorm_add_le hu.norm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (g := fun x => ‖Du x‖)
  rw [lpNorm_norm hu.aestronglyMeasurable, lpNorm_norm hDu.aestronglyMeasurable] at hsum
  exact (lpNorm_le_mul_lpNorm_of_ae_le_mul hm.aestronglyMeasurable hs hpt).trans
    (mul_le_mul_of_nonneg_left hsum (le_max_right _ _))

end LocalCalderon.Thm21.GB
