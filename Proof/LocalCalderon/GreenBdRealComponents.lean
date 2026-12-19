module

public import Proof.LocalCalderon.GreenWkpGain
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace TauCeti
open LocalCalderon.Thm21.GK0
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A real component of a complex solution of a normalized operator satisfies
the real scalar principal equation with the corresponding lower-order forcing. -/
theorem normalized_component_equation {L : Op n} {Ω : Opens (E n)}
    {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : ∀ x ∈ Ω, L.a x = cplx (m x))
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : HasWeakFDerivOn volume Ω u Du) (hDu : HasWeakFDerivOn volume Ω Du D2u)
    (hEq : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u x = 0)
    (s : ℂ →L[ℝ] ℝ) (w : Wkp (volume : Measure (E n)) Ω p 2)
    (hw : (Wkp.value 2 w : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun x => s (u x)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      ∑ i, ∑ j, m x i j * ⟪Wkp.iteratedGradient 1 w x (axis i), axis j⟫_ℝ =
        s (∑ i, L.b x i * Du x (axis i) + L.c x * u x) := by
  obtain ⟨-, hess⟩ := wkp_derivs_of_value s hu hDu w hw
  filter_upwards [hess, hEq, ae_restrict_mem Ω.isOpen.measurableSet] with x hx he hxΩ
  have hpde := pde_form (κ := fun _ => (1 : ℂ)) (f := fun _ => 0) (by simpa only [one_smul] using hm x hxΩ)
    one_ne_zero he
  simp only [Fv, inv_one, one_mul, sub_zero] at hpde
  rw [← hpde, hx, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_hessFn_apply, ← Complex.real_smul, map_smul, smul_eq_mul]

end LocalCalderon.Thm21.GB
