module

public import Proof.LocalCalderon.ENodeGlue
public import Proof.LocalCalderon.Thm21LeavesMag
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-- A single uniformly nonvanishing solution interpolates jets of order zero. -/
theorem Collar.jetFamily_zero_of_vBd (C : Collar n) {Cv : ℝ} (hCv : 0 < Cv)
    {v : E n → ℂ} (hv : C.VBd Cv v) :
    C.JetFamily 0 Cv (fun _ : Fin 1 => v) := by
  refine ⟨fun _ => ⟨hv.1, ?_⟩, ?_⟩
  · intro x hx j hj
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · rw [norm_iteratedFDeriv_zero]
      exact (hv.2 x hx).2.1
    · rw [norm_iteratedFDeriv_one]
      exact (hv.2 x hx).2.2
  · intro z hz c₀ c₁
    have hl := (hv.2 z hz).1
    have hpos : 0 < ‖v z‖ := (inv_pos.mpr hCv).trans_le hl
    have hv0 : v z ≠ 0 := norm_pos_iff.mp hpos
    refine ⟨fun _ => c₀ / v z, ?_, ?_, by omega⟩
    · simp only [Fin.sum_univ_one, norm_div]
      calc
        ‖c₀‖ / ‖v z‖ ≤ ‖c₀‖ / Cv⁻¹ :=
          div_le_div_of_nonneg_left (norm_nonneg _) (inv_pos.mpr hCv) hl
        _ = Cv * ‖c₀‖ := by rw [div_eq_mul_inv, inv_inv, mul_comm]
        _ ≤ Cv * (‖c₀‖ + ‖c₁‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hCv.le
    · simp [div_mul_cancel₀ _ hv0]

/-- The density times the case (iii) source is locally square integrable, with the
same exterior vanishing and pointwise size on the collar. -/
theorem Setting.bSize_caseIII (S : Setting n) {gd : MetricField n} {f : E n → ℂ}
    {CJ : ℝ} (hgd : SmoothElliptic S.C.Ω gd) (hf : L2Loc S.C.Ω f)
    (hfW : f =ᵐ[volume.restrict S.C.W] 0)
    (hJ : ∀ y ∈ S.C.Y, ‖Jg gd y‖ ≤ CJ)
    (hB : ∀ φ y, S.B φ y = (Jg gd y : ℂ) * f y * φ y) :
    S.BSize CJ f := by
  let c₀ : E n → ℂ := fun y => (Jg gd y : ℂ) * f y
  refine ⟨0, 0, c₀, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro φ _ y
    simpa [c₀] using hB φ y
  · intro i k K hK hKc
    simp
  · intro i K hK hKc
    simp
  · intro K hK hKc
    have hc : ContinuousOn (fun x => (Jg gd x : ℂ)) K :=
      Complex.continuous_ofReal.comp_continuousOn ((contDiffOn_Jg hgd).continuousOn.mono hK)
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hc
    have hfK := hf K hK hKc
    refine MemLp.of_le_mul (c := M) hfK
      ((hc.aestronglyMeasurable hKc.measurableSet).mul hfK.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with y hy
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg _))
  · intro i k
    exact Filter.EventuallyEq.rfl
  · intro i
    exact Filter.EventuallyEq.rfl
  · filter_upwards [hfW] with y hy
    simp [c₀, hy]
  · intro y hy
    simpa [c₀, norm_mul] using mul_le_mul_of_nonneg_right (hJ y hy) (norm_nonneg (f y))

end LocalCalderon.Thm21.Geom
