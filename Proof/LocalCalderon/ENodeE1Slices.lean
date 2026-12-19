module

public import Proof.LocalCalderon.ENodeDefs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.ENodeE1Slices

open MeasureTheory Filter

/-- Replace exceptional parameter slices by zero without changing the kernel almost everywhere. -/
theorem repairSlices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℂ) (Good : (α → ℂ) → Prop)
    (hzero : Good (fun _ => 0)) (hgood : ∀ᵐ y ∂ν, Good (fun x => f (x, y))) :
    ∃ g : α × β → ℂ, (∀ y, Good (fun x => g (x, y))) ∧
      g =ᵐ[μ.prod ν] f := by
  classical
  let g : α × β → ℂ := fun p => if Good (fun x => f (x, p.2)) then f p else 0
  refine ⟨g, ?_, ?_⟩
  · intro y
    by_cases h : Good (fun x => f (x, y))
    · simpa [g, h] using h
    · simpa [g, h] using hzero
  · filter_upwards [MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hgood] with p hp
    simp [g, hp]

/-- An integrable product kernel has an a.e.-equal representative with every first-variable
slice integrable. -/
theorem repairIntegrableSlices {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℂ) (hf : Integrable f (μ.prod ν)) :
    ∃ g : α × β → ℂ, (∀ y, Integrable (fun x => g (x, y)) μ) ∧
      g =ᵐ[μ.prod ν] f := by
  exact repairSlices μ ν f (fun h => Integrable h μ) (integrable_zero α ℂ μ) hf.prod_left_ae

end LocalCalderon.Thm21.ENodeE1Slices
