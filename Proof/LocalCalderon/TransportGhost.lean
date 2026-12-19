module

public import Proof.LocalCalderon.Geometry
public import Proof.LocalCalderon.WeakGreenHalf
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib

/-! The face integration-by-parts identity `ByParts D i f v` on a relatively open subset
`D = O ∩ {y 0 ≥ 0}` of the half space is the same as an ordinary weak derivative on the open
set `O ∪ {y 0 < 0}` of the zero extension of `f` and `v` across the face. This turns locality and
the weak chain rule into statements about open sets. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

/-- Relatively open subsets of the model half space. -/
def RelOpen (D : Set (E n)) : Prop := ∃ O, IsOpen O ∧ D = O ∩ range (𝓡∂ n)

theorem mem_range_iff {y : E n} : y ∈ range (𝓡∂ n) ↔ 0 ≤ y 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]; rfl

theorem isOpen_lt_zero : IsOpen {y : E n | y 0 < 0} :=
  isOpen_lt (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous continuous_const

theorem isOpen_pos : IsOpen {y : E n | 0 < y 0} :=
  isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin n) : E n →L[ℝ] ℝ).continuous

theorem isClosed_range_J : IsClosed (range (𝓡∂ n)) := (𝓡∂ n).isClosed_range

theorem RelOpen.measurableSet {D : Set (E n)} (hD : RelOpen D) : MeasurableSet D := by
  obtain ⟨O, hO, rfl⟩ := hD
  exact hO.measurableSet.inter isClosed_range_J.measurableSet

/-- The open set `O ∪ {y 0 < 0}`. -/
def ghostOpen {O : Set (E n)} (hO : IsOpen O) : Opens (E n) :=
  ⟨O ∪ {y | y 0 < 0}, hO.union isOpen_lt_zero⟩

theorem mem_ghostOpen {O : Set (E n)} (hO : IsOpen O) {y : E n} :
    y ∈ (ghostOpen hO : Set (E n)) ↔ y ∈ O ∨ y 0 < 0 := Iff.rfl

theorem tsupport_subset_ghostOpen_iff {O : Set (E n)} (hO : IsOpen O) {φ : E n → ℝ} :
    tsupport φ ⊆ (ghostOpen hO : Set (E n)) ↔ tsupport φ ∩ range (𝓡∂ n) ⊆ O ∩ range (𝓡∂ n) := by
  constructor
  · intro h y hy
    refine ⟨?_, hy.2⟩
    rcases h hy.1 with h1 | h1
    · exact h1
    · exact absurd (mem_range_iff.mp hy.2) (not_le.mpr h1)
  · intro h y hy
    by_cases hyH : y ∈ range (𝓡∂ n)
    · exact Or.inl (h ⟨hy, hyH⟩).1
    · exact Or.inr (not_le.mp (fun h' => hyH (mem_range_iff.mpr h')))

section Ghost

variable {F : Type*} [NormedAddCommGroup F]

theorem integrableOn_ghost {O : Set (E n)} (hO : IsOpen O) {f : E n → F}
    (hf : LocalL2 (O ∩ range (𝓡∂ n)) f) {K : Set (E n)} (hK : IsCompact K)
    (hKs : K ⊆ (ghostOpen hO : Set (E n))) :
    IntegrableOn ((O ∩ range (𝓡∂ n)).indicator f) K := by
  have hTm : MeasurableSet (O ∩ range (𝓡∂ n)) :=
    hO.measurableSet.inter isClosed_range_J.measurableSet
  have hKH : IsCompact (K ∩ range (𝓡∂ n)) := hK.inter_right isClosed_range_J
  have hsub : K ∩ range (𝓡∂ n) ⊆ O ∩ range (𝓡∂ n) := fun y hy => by
    refine ⟨?_, hy.2⟩
    rcases hKs hy.1 with h1 | h1
    · exact h1
    · exact absurd (mem_range_iff.mp hy.2) (not_le.mpr h1)
  have h2 := hf _ hsub hKH
  haveI : IsFiniteMeasure (volume.restrict (K ∩ range (𝓡∂ n))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKH.measure_lt_top⟩
  have h3 : Integrable f (volume.restrict (K ∩ range (𝓡∂ n))) := h2.integrable (by norm_num)
  have h4 : IntegrableOn f (O ∩ range (𝓡∂ n)) (volume.restrict K) := by
    unfold IntegrableOn
    rw [Measure.restrict_restrict hTm]
    refine h3.mono_measure (Measure.restrict_mono ?_ le_rfl)
    intro y hy
    exact ⟨hy.2, hy.1.2⟩
  exact (integrable_indicator_iff hTm).2 h4

theorem locallyIntegrableOn_ghost {O : Set (E n)} (hO : IsOpen O) {f : E n → F}
    (hf : LocalL2 (O ∩ range (𝓡∂ n)) f) :
    LocallyIntegrableOn ((O ∩ range (𝓡∂ n)).indicator f) (ghostOpen hO : Set (E n)) :=
  (locallyIntegrableOn_iff (ghostOpen hO).isOpen.isLocallyClosed).2 fun _ hK hKc =>
    integrableOn_ghost hO hf hKc hK

variable [NormedSpace ℝ F]

theorem ghost_integral_eq {O : Set (E n)} (hO : IsOpen O) (a : E n → ℝ) (f : E n → F) :
    (∫ y, a y • (O ∩ range (𝓡∂ n)).indicator f y) = ∫ y in O ∩ range (𝓡∂ n), a y • f y := by
  have hTm : MeasurableSet (O ∩ range (𝓡∂ n)) :=
    hO.measurableSet.inter isClosed_range_J.measurableSet
  have : (fun y => a y • (O ∩ range (𝓡∂ n)).indicator f y) =
      (O ∩ range (𝓡∂ n)).indicator (fun y => a y • f y) := by
    funext y
    by_cases hy : y ∈ O ∩ range (𝓡∂ n) <;> simp [hy]
  rw [this, integral_indicator hTm]

variable [CompleteSpace F]

/-- The zero extension of `f`, `v` across the face has the weak derivative `v` on `O ∪ {y 0 < 0}`
when `ByParts` holds. -/
theorem hasWeakLineDerivOn_ghost {O : Set (E n)} (hO : IsOpen O) {i : Fin n} {f v : E n → F}
    (hf : LocalL2 (O ∩ range (𝓡∂ n)) f) (hv : LocalL2 (O ∩ range (𝓡∂ n)) v)
    (hb : ByParts (O ∩ range (𝓡∂ n)) i f v) :
    TauCeti.HasWeakLineDerivOn volume (ghostOpen hO) ((O ∩ range (𝓡∂ n)).indicator f)
      ((O ∩ range (𝓡∂ n)).indicator v) (axis i) := by
  rw [TauCeti.hasWeakLineDerivOn_iff (locallyIntegrableOn_ghost hO hf)
    (locallyIntegrableOn_ghost hO hv)]
  intro φ hφ hc hs
  have hs' := (tsupport_subset_ghostOpen_iff hO).1 hs
  have hφd : ∀ x, partialD i φ x = lineDeriv ℝ φ x (axis i) := fun x =>
    ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv.symm
  have := hb φ hφ hc hs'
  have e1 : (∫ y, lineDeriv ℝ φ y (axis i) • (O ∩ range (𝓡∂ n)).indicator f y) =
      ∫ y in O ∩ range (𝓡∂ n), partialD i φ y • f y := by
    rw [← ghost_integral_eq hO]
    simp only [hφd]
  rw [e1, ghost_integral_eq hO, this]

/-- Conversely a weak derivative of the zero extensions gives `ByParts`. -/
theorem byParts_of_hasWeakLineDerivOn_ghost {O : Set (E n)} (hO : IsOpen O) {i : Fin n}
    {f v : E n → F}
    (h : TauCeti.HasWeakLineDerivOn volume (ghostOpen hO) ((O ∩ range (𝓡∂ n)).indicator f)
      ((O ∩ range (𝓡∂ n)).indicator v) (axis i)) :
    ByParts (O ∩ range (𝓡∂ n)) i f v := by
  intro φ hφ hc hs
  have hs' := (tsupport_subset_ghostOpen_iff hO).2 hs
  have hφd : ∀ x, partialD i φ x = lineDeriv ℝ φ x (axis i) := fun x =>
    ((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv.symm
  have := h.integral_lineDeriv_smul_eq_neg_integral_smul ⟨φ, hφ, hc, hs'⟩
  simp only [TestFunction.coe_mk] at this
  rw [ghost_integral_eq hO, ghost_integral_eq hO] at this
  simpa only [hφd] using this

end Ghost

end LocalCalderon
