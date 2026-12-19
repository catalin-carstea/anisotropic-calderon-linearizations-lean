module

public import Proof.LocalCalderon.GlobalT12NormalCoordinates
public import Proof.LocalCalderon.GlobalT12LieComponents
import Proof.LocalCalderon.CollarD1Tools
import Mathlib

/-! # T12: square integrability of the field and its normal derivative -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Matrix Set TopologicalSpace
open scoped Topology ContDiff
open LocalCalderon.Global.Cap
open LocalCalderon.Thm21.Geom.Construct

variable {n : ℕ} [NeZero n]

/-- Assemble a scalar first derivative from its values on the coordinate axes. -/
def scalarJet (d : Fin n → ℝ) : E n →L[ℝ] ℝ :=
  ∑ i, d i • (EuclideanSpace.proj i : E n →L[ℝ] ℝ)

omit [NeZero n] in
theorem scalarJet_apply (d : Fin n → ℝ) (v : E n) : scalarJet d v = ∑ i, v i * d i := by
  simp [scalarJet, mul_comm, _root_.sum_apply]

omit [NeZero n] in
@[simp] theorem scalarJet_axis (d : Fin n → ℝ) (i : Fin n) : scalarJet d (axis i) = d i := by
  classical
  simp [scalarJet_apply, axis]

theorem hasWeakFDerivOn_scalarJet {U : Opens (E n)} {u : E n → ℝ}
    {d : Fin n → E n → ℝ} (h : ∀ i, TauCeti.HasWeakLineDerivOn volume U u (d i) (axis i)) :
    TauCeti.HasWeakFDerivOn volume U u (fun x => scalarJet (fun i => d i x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro w
  have he : w = ∑ i, w i • (axis i : E n) := by
    ext i
    simp [axis, Pi.single_apply]
  have hw := TauCeti.HasWeakLineDerivOn.sum_direction Finset.univ (h 0).locallyIntegrableOn
    (fun i _ => (h i).smul_direction (w i))
  rw [← he] at hw
  simpa only [scalarJet_apply, Pi.smul_apply, smul_eq_mul] using hw

omit [NeZero n] in
theorem memLp_mul_on_subset_of_compact {S B : Set (E n)} (hSB : S ⊆ B) (hB : IsCompact B)
    {u a : E n → ℝ} (hu : MemLp u 2 (volume.restrict S)) (ha : ContinuousOn a B) :
    MemLp (fun x => a x * u x) 2 (volume.restrict S) := by
  obtain ⟨C, hC⟩ := hB.exists_bound_of_continuousOn ha
  have hm : AEStronglyMeasurable a (volume.restrict S) :=
    (ha.aestronglyMeasurable_of_isCompact hB hB.isClosed.measurableSet).mono_measure (Measure.restrict_mono hSB le_rfl)
  refine hu.of_le_mul (c := C) (hm.mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB (ae_restrict_mem hB.isClosed.measurableSet)] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

/-- The mixed Lie row and square-integrability of all derivatives of the height component
force square-integrability of the normal derivative of every component. -/
theorem memLp_normalDerivative_of_lie {S B : Set (E n)} (hSB : S ⊆ B) (hB : IsCompact B)
    {G K : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) B)
    (hdet : ∀ x ∈ B, (G x).det ≠ 0)
    (hD₀ : ∀ i, MemLp (D i 0) 2 (volume.restrict S))
    (hK : ∀ i, MemLp (fun x => K x 0 i) 2 (volume.restrict S))
    (horth : ∀ᵐ x ∂volume.restrict S, ∀ a ≠ 0, G x 0 a = 0 ∧ G x a 0 = 0)
    (horthD : ∀ᵐ x ∂volume.restrict S, ∀ i ≠ 0, ∀ a, partialD a (fun y => G y 0 i) x = 0)
    (hSym : ∀ᵐ x ∂volume.restrict S, ∀ i j, G x i j = G x j i)
    (hLie : ∀ᵐ x ∂volume.restrict S, ∀ i, K x 0 i = ∑ a,
      (V a x * partialD a (fun y => G y 0 i) x + G x a i * D 0 a x + G x 0 a * D i a x)) :
    ∀ a, MemLp (D 0 a) 2 (volume.restrict S) := by
  let R (i : Fin n) (x : E n) :=
    if i = 0 then G x 0 0 * D 0 0 x else K x 0 i - G x 0 0 * D i 0 x
  have hR (i : Fin n) : MemLp (R i) 2 (volume.restrict S) := by
    by_cases hi : i = 0
    · subst i
      simpa [R] using memLp_mul_on_subset_of_compact hSB hB (hD₀ 0) (hG 0 0).continuousOn
    · have hm := (hK i).sub
        (memLp_mul_on_subset_of_compact hSB hB (hD₀ i) (hG 0 0).continuousOn)
      convert hm using 1
      funext x
      simp [R, hi]
  intro a
  have hsum : MemLp (fun x => ∑ i, (G x)⁻¹ a i * R i x) 2 (volume.restrict S) :=
    memLp_finsetSum _ fun i _ => memLp_mul_on_subset_of_compact hSB hB (hR i)
      (contDiffOn_inv_entry hG hdet a i).continuousOn
  refine hsum.ae_eq ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB (ae_restrict_mem hB.isClosed.measurableSet), horth, horthD,
    hSym, hLie] with x hx hx₁ hx₂ hx₃ hx₄
  have h := normal_derivative_from_lie (hdet x hx) hx₁ hx₂ hx₄ hx₃
  exact (congrFun h a).symm

/-- Mixed Lie regularity and the vertical slice estimate give the values and their normal
derivatives in `L²` on the original positive collar. -/
theorem memLp_values_of_vertical_lie
    {r : ℝ} (hr : 0 < r) {U : Set (Zt n)} (hU : IsOpen U) {B : Set (E n)}
    (hSB : normalBox (Ioo 0 r) U ⊆ B) (hB : IsCompact B)
    {G K : E n → Matrix (Fin n) (Fin n) ℝ}
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) B)
    (hdet : ∀ x ∈ B, (G x).det ≠ 0)
    (hWeak : ∀ i a, TauCeti.HasWeakLineDerivOn volume
      ⟨normalBox (Ioo 0 r) U, isOpen_normalBox isOpen_Ioo hU⟩ (V a) (D i a) (axis i))
    (hBand : ∀ a, MemLp (V a) 2 (volume.restrict (normalBox (Ioo (r / 2) r) U)))
    (hD₀ : ∀ i, MemLp (D i 0) 2 (volume.restrict (normalBox (Ioo 0 r) U)))
    (hK : ∀ i, MemLp (fun x => K x 0 i) 2 (volume.restrict (normalBox (Ioo 0 r) U)))
    (horth : ∀ᵐ x ∂volume.restrict (normalBox (Ioo 0 r) U), ∀ a ≠ 0,
      G x 0 a = 0 ∧ G x a 0 = 0)
    (horthD : ∀ᵐ x ∂volume.restrict (normalBox (Ioo 0 r) U), ∀ i ≠ 0, ∀ a,
      partialD a (fun y => G y 0 i) x = 0)
    (hSym : ∀ᵐ x ∂volume.restrict (normalBox (Ioo 0 r) U), ∀ i j, G x i j = G x j i)
    (hLie : ∀ᵐ x ∂volume.restrict (normalBox (Ioo 0 r) U), ∀ i, K x 0 i = ∑ a,
      (V a x * partialD a (fun y => G y 0 i) x + G x a i * D 0 a x + G x 0 a * D i a x)) :
    ∀ a, MemLp (V a) 2 (volume.restrict (normalBox (Ioo 0 r) U)) ∧
      MemLp (D 0 a) 2 (volume.restrict (normalBox (Ioo 0 r) U)) := by
  have hmem := memLp_normalDerivative_of_lie hSB hB hG hdet hD₀ hK horth horthD hSym hLie
  intro a
  refine ⟨memLp_normalBox hr hU (hasWeakFDerivOn_scalarJet (fun i => hWeak i a)) ?_
    (hBand a), hmem a⟩
  simpa only [scalarJet_axis] using hmem a

end LocalCalderon.Global.T12
