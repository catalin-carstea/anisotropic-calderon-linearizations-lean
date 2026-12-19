module

public import Proof.LocalCalderon.InteriorH2Ibp
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! Jets assembled from coordinate functions. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

/-- `z ↦ (proj i).smulRight z`. -/
def AcoLin (i : Fin n) : ℂ →ₗ[ℝ] (E n →L[ℝ] ℂ) where
  toFun z := (EuclideanSpace.proj i : E n →L[ℝ] ℝ).smulRight z
  map_add' a b := by ext h; simp [smul_add]
  map_smul' c z := by ext h; simp [mul_left_comm]

def Aco (i : Fin n) : ℂ →L[ℝ] (E n →L[ℝ] ℂ) := LinearMap.toContinuousLinearMap (AcoLin i)

theorem Aco_apply (i : Fin n) (z : ℂ) :
    Aco i z = (EuclideanSpace.proj i : E n →L[ℝ] ℝ).smulRight z := rfl

/-- The differential with coordinates `w`. -/
def DuOf (w : Fin n → E n → ℂ) (x : E n) : E n →L[ℝ] ℂ := ofCoords fun k => w k x

/-- The second differential with coordinates `g i a = ∂ₐ wᵢ`. -/
def D2Of (g : Fin n → Fin n → E n → ℂ) (x : E n) : E n →L[ℝ] E n →L[ℝ] ℂ :=
  ∑ i, (Aco i).comp (ofCoords fun a => g i a x)

theorem DuOf_eq (w : Fin n → E n → ℂ) (x : E n) : DuOf w x = ∑ i, Aco i (w i x) := by
  simp [DuOf, ofCoords, Aco_apply]

theorem D2Of_axis (g : Fin n → Fin n → E n → ℂ) (x : E n) (a b : Fin n) :
    D2Of g x (axis a) (axis b) = g b a x := by
  simp [D2Of, ofCoords_axis, Aco_apply, axis, Finset.sum_eq_single b]
  exact ofCoords_axis (fun a => g b a x) a

theorem DuOf_axis (w : Fin n → E n → ℂ) (x : E n) (a : Fin n) : DuOf w x (axis a) = w a x :=
  ofCoords_axis _ _

theorem weak_DuOf {V : TopologicalSpace.Opens (E n)} {w : Fin n → E n → ℂ}
    {g : Fin n → Fin n → E n → ℂ}
    (h : ∀ i, TauCeti.HasWeakFDerivOn volume V (w i) (fun x => ofCoords fun a => g i a x)) :
    TauCeti.HasWeakFDerivOn volume V (DuOf w) (D2Of g) := by
  have := TauCeti.HasWeakFDerivOn.sum (μ := volume) (Ω := V) (Finset.univ : Finset (Fin n))
    (w := fun i x => Aco i (w i x)) (W := fun i x => (Aco i).comp (ofCoords fun a => g i a x))
    (fun i _ => (h i).clm_comp (Aco i))
  convert this using 1
  · funext x
    exact DuOf_eq w x
  · rfl

theorem ibp_coord {V : TopologicalSpace.Opens (E n)} {u : E n → ℂ} {g : Fin n → E n → ℂ}
    (h : TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => g k x)) (i : Fin n)
    {θ : E n → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθV : tsupport θ ⊆ V) :
    ∫ x, u x * d1 θ i x = -∫ x, g i x * θ x := by
  have := ibp_weak (TauCeti.hasWeakFDerivOn_iff.1 h (axis i)) hθ hθc hθV
  simpa [d1, ofCoords_axis] using this

end LocalCalderon.Thm21.IH
