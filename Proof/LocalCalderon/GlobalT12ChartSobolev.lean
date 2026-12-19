module

public import Proof.LocalCalderon.GlobalT12TangentialSobolev
import Mathlib

/-! # T12: square-integrability of the weak Lie field and its full first jet near the face -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace Matrix
open scoped Topology ContDiff
open LocalCalderon.Global.Cap

variable {n : ℕ} [NeZero n]

theorem normalBox_inter_pos {r : ℝ} (hr : 0 < r) (U : Set (Zt n)) :
    normalBox (Ioo (-r) r) U ∩ {x | 0 < x 0} = normalBox (Ioo 0 r) U := by
  have hp (x : E n) : ((normalSplit n).symm x).1 = x 0 := rfl
  ext x
  constructor
  · rintro ⟨hx, hx₀⟩
    exact ⟨⟨by rwa [hp], hx.1.2⟩, hx.2⟩
  · intro hx
    exact ⟨⟨⟨(neg_lt_zero.mpr hr).trans hx.1.1, hx.1.2⟩, hx.2⟩, by
      change 0 < x 0
      simpa only [hp] using hx.1.1⟩

/-- The Euclidean regularity step of T12. The given weak first jet becomes square integrable
up to the face on the smaller chart. Orthogonality is used in the mixed row of the Lie
equation and the normal component already has a square-integrable first jet. -/
theorem memLp_lie_chart_jet
    {r : ℝ} (hr : 0 < r) {U : Set (Zt n)} (hU : IsOpen U)
    {A B : Set (E n)} (hA : IsOpen A) (hAΩ : A ⊆ normalBox (Ioo (-r) r) U)
    (hSB : normalBox (Ioo 0 r) U ⊆ B) (hB : IsCompact B)
    {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ normalBox (Ioo (-r) r) U) (hχA : EqOn χ 1 A)
    {G K : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) (hdet : ∀ x ∈ B, (G x).det ≠ 0)
    (hWeak : ∀ i a, TauCeti.HasWeakLineDerivOn volume
      ⟨normalBox (Ioo 0 r) U, isOpen_normalBox isOpen_Ioo hU⟩ (V a) (D i a) (axis i))
    (hBand : ∀ a, MemLp (V a) 2 (volume.restrict (normalBox (Ioo (r / 2) r) U)))
    (hD₀ : ∀ i, MemLp (D i 0) 2 (volume.restrict (normalBox (Ioo 0 r) U)))
    (hK : ∀ i j, MemLp (fun x => K x i j) 2 (volume.restrict (normalBox (Ioo 0 r) U)))
    (horth : ∀ᵐ x ∂volume.restrict (normalBox (Ioo 0 r) U), ∀ a ≠ 0,
      G x 0 a = 0 ∧ G x a 0 = 0)
    (horthD : ∀ᵐ x ∂volume.restrict (normalBox (Ioo 0 r) U), ∀ i ≠ 0, ∀ a,
      partialD a (fun y => G y 0 i) x = 0)
    (hSym : ∀ᵐ x ∂volume.restrict (normalBox (Ioo 0 r) U), ∀ i j, G x i j = G x j i)
    (hLie : ∀ᵐ x ∂volume.restrict (normalBox (Ioo 0 r) U), ∀ i j, K x i j = ∑ a,
      (V a x * partialD a (fun y => G y i j) x + G x a j * D i a x + G x i a * D j a x)) :
    (∀ a, MemLp (V a) 2 (volume.restrict (A ∩ {x | 0 < x 0}))) ∧
      ∀ i a, MemLp (D i a) 2 (volume.restrict (A ∩ {x | 0 < x 0})) := by
  have hV := memLp_values_of_vertical_lie hr hU hSB hB (fun i j => (hG i j).contDiffOn)
    hdet hWeak hBand hD₀ (hK 0) horth horthD hSym (hLie.mono fun _ hx => hx 0)
  have hsub : A ∩ {x | 0 < x 0} ⊆ normalBox (Ioo 0 r) U :=
    (normalBox_inter_pos hr U) ▸ inter_subset_inter_left _ hAΩ
  have heq := normalBox_inter_pos hr U
  have htang := memLp_tangentialDerivatives_of_lie (V := V) (D := D) (G := G) (K := K)
    (isOpen_normalBox isOpen_Ioo hU) hA hAΩ
    (by simpa only [heq] using hSB) hB hχ hχc hχΩ hχA hG hdet
    (fun i a => by
      convert hWeak i a using 2
      )
    (fun a => by simpa only [heq] using (hV a).1)
    (fun i => by simpa only [heq] using hD₀ i)
    (fun i j => by simpa only [heq] using hK i j)
    (by simpa only [heq] using (horth.mono fun _ hx i hi => (hx i hi).1))
    (by simpa only [heq] using horthD)
    (by simpa only [heq] using hSym)
    (by simpa only [heq] using hLie)
  refine ⟨fun a => (hV a).1.mono_measure (Measure.restrict_mono hsub le_rfl), fun i a => ?_⟩
  by_cases hi : i = 0
  · subst i
    exact (hV a).2.mono_measure (Measure.restrict_mono hsub le_rfl)
  · exact htang i hi a

end LocalCalderon.Global.T12
