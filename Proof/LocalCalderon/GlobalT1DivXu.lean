module

public import Proof.LocalCalderon.GlobalT1DivChart
public import Proof.LocalCalderon.TransportMult
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! # T1, piece B2: the weak product rule for `Xu = ∑ₐ ∂ₐû Vᵃ` up to the face.

Chart level, over a relatively open `T ⊆ range (𝓡∂ n)`: `û` is smooth on `T`, `V a ∈ L²_loc(T)`
with weak derivatives `D i a`. Then `xu û V = ∑ₐ ∂ₐû Vᵃ` has weak derivatives `dxu û V D i`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.T1Div
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

/-- The `a`-th partial derivative of `û` within the half space. -/
abbrev psi (û : E n → ℝ) (a : Fin n) (y : E n) : ℝ := fderivWithin ℝ û (range (𝓡∂ n)) y (axis a)

/-- The `i`-th partial derivative of the `a`-th partial derivative of `û` within the half space. -/
abbrev psi2 (û : E n → ℝ) (i a : Fin n) (y : E n) : ℝ := psi (psi û a) i y

/-- `Xu` in a chart: `∑ₐ ∂ₐû Vᵃ`. -/
def xu (û : E n → ℝ) (V : Fin n → E n → ℝ) (y : E n) : ℝ := ∑ a, psi û a y * V a y

/-- The weak derivative of `Xu` in a chart. -/
def dxu (û : E n → ℝ) (V : Fin n → E n → ℝ) (D : Fin n → Fin n → E n → ℝ) (i : Fin n)
    (y : E n) : ℝ := ∑ a, (psi û a y * D i a y + psi2 û i a y * V a y)

theorem weakPartial_mul_real {T : Set (E n)} (hT : RelOpen T) {j : Fin n} {a : E n → ℝ}
    (ha : ContDiffOn ℝ ∞ a T) {f g : E n → ℝ} (hf : LocalL2 T f) (h : WeakPartial T j f g) :
    WeakPartial T j (fun y => a y * f y)
      (fun y => a y * g y + fderivWithin ℝ a (range (𝓡∂ n)) y (axis j) * f y) := by
  refine ⟨?_, ?_⟩
  · have h1 := LocalL2.smul_continuousOn (c := a) ha.continuousOn h.1
    have h2 := LocalL2.smul_continuousOn
      (c := fun y => fderivWithin ℝ a (range (𝓡∂ n)) y (axis j))
      (contDiffOn_dpart_real hT ha j).continuousOn hf
    simpa only [smul_eq_mul] using h1.add h2
  · have haI : ContDiffOn ℝ ∞ a (interior T) := ha.mono interior_subset
    have hc := h.2.contDiffOn_smul_of_ne_zero haI (by simp)
    refine (hc.congr_ae (Eventually.of_forall fun x => by simp [smul_eq_mul])).congr_ae_deriv ?_
    refine (ae_restrict_iff' isOpen_interior.measurableSet).mpr (Eventually.of_forall fun x hx => ?_)
    have hxT : T ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    have hnh : range (𝓡∂ n) ∈ 𝓝 x := Filter.mem_of_superset hxT hT.subset_range
    simp only [smul_eq_mul]
    rw [fderivWithin_of_mem_nhds hnh]

theorem weakPartial_finsetSum {T : Set (E n)} {j : Fin n} {ι : Type*} (s : Finset ι)
    {f g : ι → E n → ℝ} (h : ∀ i ∈ s, WeakPartial T j (f i) (g i)) :
    WeakPartial T j (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) :=
  ⟨LocalL2.sum s fun i hi => (h i hi).1, TauCeti.HasWeakLineDerivOn.sum s fun i hi => (h i hi).2⟩

/-- **B2.** `Xu` is `L²_loc` with weak derivatives `dxu`. -/
theorem xu_weakPartial {T : Set (E n)} (hT : RelOpen T) {û : E n → ℝ}
    (hû : ContDiffOn ℝ ∞ û T) {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hV : ∀ a, LocalL2 T (V a)) (hW : ∀ i a, WeakPartial T i (V a) (D i a)) :
    LocalL2 T (xu û V) ∧ ∀ i, WeakPartial T i (xu û V) (dxu û V D i) := by
  have hψ : ∀ a, ContDiffOn ℝ ∞ (psi û a) T := fun a => contDiffOn_dpart_real hT hû a
  have hψ2 : ∀ i a, ContDiffOn ℝ ∞ (psi2 û i a) T := fun i a => contDiffOn_dpart_real hT (hψ a) i
  refine ⟨?_, fun i => ?_⟩
  · refine LocalL2.sum _ fun a _ => ?_
    simpa only [smul_eq_mul] using LocalL2.smul_continuousOn (c := psi û a) (hψ a).continuousOn (hV a)
  · have := weakPartial_finsetSum (T := T) (j := i) Finset.univ fun a _ =>
      weakPartial_mul_real hT (hψ a) (hV a) (hW i a)
    exact this

end LocalCalderon.T1Div
