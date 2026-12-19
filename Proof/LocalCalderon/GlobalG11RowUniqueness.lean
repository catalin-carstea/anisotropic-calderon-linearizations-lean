module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory MeasurableSpace
open scoped ENNReal Topology

/-- Equality of a.e. integrable rows follows from a.e. equality of the integrals against
all characteristic functions; the null set may depend on the test. -/
theorem ae_eq_of_row_tests {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [CountablyGenerated Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {G H : X × Y → ℂ} (hGm : AEStronglyMeasurable G (μ.prod ν))
    (hHm : AEStronglyMeasurable H (μ.prod ν))
    (hGi : ∀ᵐ x ∂μ, Integrable (fun y => G (x, y)) ν)
    (hHi : ∀ᵐ x ∂μ, Integrable (fun y => H (x, y)) ν)
    (he : ∀ s : Set Y, MeasurableSet s →
      ∀ᵐ x ∂μ, ∫ y in s, G (x, y) ∂ν = ∫ y in s, H (x, y) ∂ν) :
    G =ᵐ[μ.prod ν] H := by
  classical
  let P (s : Finset ℕ) : Set Y := ⋂ j ∈ s, natGeneratingSequence Y j
  have hPm (s : Finset ℕ) : MeasurableSet (P s) :=
    MeasurableSet.biInter s.countable_toSet fun j _ => measurableSet_natGeneratingSequence (α := Y) j
  have hπ : IsPiSystem (range P) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    refine ⟨a ∪ b, ?_⟩
    ext y
    simp only [P, mem_iInter, mem_inter_iff, Finset.mem_union]
    exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), fun j hj => h j (Or.inr hj)⟩,
      fun h j hj => hj.elim (h.1 j) (h.2 j)⟩
  have hgen : generateFrom (range P) = ‹MeasurableSpace Y› := by
    refine le_antisymm (generateFrom_le fun s hs => ?_) ?_
    · obtain ⟨j, rfl⟩ := hs
      exact hPm j
    · rw [← generateFrom_natGeneratingSequence Y]
      refine generateFrom_mono fun s hs => ?_
      obtain ⟨j, rfl⟩ := hs
      exact ⟨{j}, by simp [P]⟩
  have hl : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, G (x, y) = H (x, y) := by
    have hb : ∀ᵐ x ∂μ, ∀ j, ∫ y in P j, G (x, y) ∂ν = ∫ y in P j, H (x, y) ∂ν :=
      ae_all_iff.2 (fun j => he _ (hPm j))
    filter_upwards [hGi, hHi, hb] with x h1 h2 h3
    have hu : ∫ y, G (x, y) ∂ν = ∫ y, H (x, y) ∂ν := by simpa [P] using h3 ∅
    have hall (s : Set Y) (hs : MeasurableSet s) :
        ∫ y in s, G (x, y) ∂ν = ∫ y in s, H (x, y) ∂ν := by
      induction s, hs using MeasurableSpace.induction_on_inter hgen.symm hπ with
      | empty => simp
      | basic s hs =>
        obtain ⟨j, rfl⟩ := hs
        exact h3 j
      | compl s hs ih => rw [setIntegral_compl hs h1, setIntegral_compl hs h2, hu, ih]
      | iUnion f hd hm ih =>
        rw [integral_iUnion hm hd h1.integrableOn, integral_iUnion hm hd h2.integrableOn]
        simp only [ih]
    exact h1.ae_eq_of_forall_setIntegral_eq _ _ h2 (fun s hs _ => hall s hs)
  have he₁ := Measure.ae_ae_of_ae_prod hGm.ae_eq_mk
  have he₂ := Measure.ae_ae_of_ae_prod hHm.ae_eq_mk
  have hm : MeasurableSet {z | hGm.mk G z = hHm.mk H z} :=
    hGm.stronglyMeasurable_mk.measurableSet_eq_fun hHm.stronglyMeasurable_mk
  have heq : hGm.mk G =ᵐ[μ.prod ν] hHm.mk H := by
    apply (Measure.ae_prod_iff_ae_ae hm).2
    filter_upwards [hl, he₁, he₂] with x e e1 e2
    filter_upwards [e, e1, e2] with y he he1 he2
    rw [← he1, ← he2, he]
  exact hGm.ae_eq_mk.trans (heq.trans hHm.ae_eq_mk.symm)

end LocalCalderon.Global.G11
