module

public import Proof.LocalCalderon.Thm21CrossFibre
import Proof.LocalCalderon.InhomCurry
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter Cross
open scoped InnerProductSpace ENNReal

theorem inner_fibre_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {u : X × Y → ℂ} (hu : MemLp u 2 (μ.prod ν)) (F : Lp (Lp ℂ 2 ν) 2 μ)
    (hF : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, F x y = u (x, y))
    {a : X → ℂ} (ha : AEStronglyMeasurable a μ) {C : ℝ}
    (haC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) (g : Lp ℂ 2 ν) :
    ⟪g, ∫ x, a x • F x ∂μ⟫_ℂ =
      ∫ y, star (g y) * (∫ x, u (x, y) * a x ∂μ) ∂ν := by
  have hFint := ((Lp.memLp F).integrable (by norm_num)).bdd_smul C ha haC
  change (innerSL ℂ g) (∫ x, (a • ⇑F) x ∂μ) = _
  rw [← (innerSL ℂ g).integral_comp_comm hFint]
  let b : X × Y → ℂ := fun p => star (a p.1) * g p.2
  have hstar : AEStronglyMeasurable (fun x => star (a x)) μ :=
    Complex.continuous_conj.comp_aestronglyMeasurable ha
  have ham : MemLp (fun x => star (a x)) 2 μ :=
    MemLp.of_bound hstar _ (haC.mono fun x hx => by simpa using hx)
  have hb : MemLp b 2 (μ.prod ν) := by
    apply (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    change eLpNorm (fun p : X × Y => star (a p.1) • g p.2) 2 (μ.prod ν) < ∞
    rw [TauCeti.eLpNorm_prod_smul hstar (Lp.memLp g).aestronglyMeasurable]
    exact ENNReal.mul_lt_top ham.eLpNorm_lt_top (Lp.memLp g).eLpNorm_lt_top
  have hi : Integrable (fun p : X × Y => star (g p.2) * (u p * a p.1)) (μ.prod ν) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hb.toLp b) (hu.toLp u)).congr ?_
    filter_upwards [hb.coeFn_toLp, hu.coeFn_toLp] with p hp hq
    rw [hp, hq, RCLike.inner_apply]
    simp [b, mul_assoc, mul_comm]
  calc
    (∫ x, (innerSL ℂ g) (a x • F x) ∂μ) =
        ∫ x, ∫ y, star (g y) * (u (x, y) * a x) ∂ν ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hF] with x hx
      simp only [innerSL_apply_apply, inner_smul_right, L2.inner_def]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hx] with y hy
      rw [RCLike.inner_apply, hy, starRingEnd_apply]
      ring
    _ = ∫ y, star (g y) * (∫ x, u (x, y) * a x ∂μ) ∂ν := by
      rw [← integral_prod _ hi, integral_prod_symm _ hi]
      simp_rw [integral_const_mul]

end LocalCalderon.Thm21.Inhom
