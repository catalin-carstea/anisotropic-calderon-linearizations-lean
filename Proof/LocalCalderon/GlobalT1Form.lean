module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalT1FormLocal
import Mathlib

/-! # B1 (assembly): the global form `D(Xu)`

For `X` with `WeakGaugeBy g Γ k X` and smooth `u`, the derivative `Xu` of `u` along `X` has a
global weak differential `Dw : Form n M` whose chart readings agree a.e. with the chart
formula `∑ₐ (D i a ∂ₐû + Vᵃ ∂ᵢ∂ₐû)`, where `D p` are the weak derivatives of the chart
components `Vᵃ` supplied by `WeakGaugeBy`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T1Form
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

/-- The body of `WeakGaugeBy` at the chart `p` for a given family `D` of derivatives. -/
def GaugeData (g : Metric n M) (Γ : Set M) (k : Tensor n M) (X : ∀ x : M, T x) (p : M)
    (D : Fin n → Fin n → E n → ℝ) : Prop :=
  let e := extChartAt J p
  let U := e.target
  let V := components X p
  (∀ a, LocalL2 U (V a)) ∧ (∀ i a, WeakPartial U i (V a) (D i a)) ∧
      ByParts U 0 (V 0) (D 0 0) ∧
      (∀ a, ByParts (interior U ∪ (U ∩ e.symm ⁻¹' Γ)) 0 (V a) (D 0 a)) ∧
      ∀ i j, ∀ᵐ y ∂volume.restrict (interior U),
        tensorCoeff k p i j y = ∑ a,
          (V a y * partialD a (fun z => coeff g p z i j) y +
           coeff g p y a j * D i a y + coeff g p y i a * D j a y)

theorem weakGaugeBy_iff_gaugeData (g : Metric n M) (Γ : Set M) (k : Tensor n M)
    (X : ∀ x : M, T x) : WeakGaugeBy g Γ k X ↔ ∀ p, ∃ D, GaugeData g Γ k X p D := Iff.rfl

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M]

/-- **B1** for a fixed family `D` of derivatives of the chart components. -/
theorem exists_form_Xu_of_D {g : Metric n M} {Γ : Set M} {k : Tensor n M} {X : ∀ x : M, T x}
    {D : ∀ p : M, Fin n → Fin n → E n → ℝ} (hD : ∀ p, GaugeData g Γ k X p (D p))
    {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) :
    ∃ Dw : Form n M,
      (∀ p i, (fun y => Dw ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
        (extChartAt J p).target]
          cFormC (u ∘ (extChartAt J p).symm) (components X p) (D p) i) ∧
      (∀ p, LocalL2 (extChartAt J p).target
          (fun y => ((Xu u X ((extChartAt J p).symm y) : ℝ) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt J p).target i
          (fun y => ((Xu u X ((extChartAt J p).symm y) : ℝ) : ℂ))
          (fun y => Dw ((extChartAt J p).symm y) (frame p y i))) := by
  obtain ⟨𝒜⟩ := exists_finAtlas (n := n) (M := M)
  let c : M → Fin n → E n → ℂ := fun p i =>
    cFormC (u ∘ (extChartAt J p).symm) (components X p) (D p) i
  have hc : ∀ p i, WeakPartial (extChartAt J p).target i
      ((fun x : M => ((Xu u X x : ℝ) : ℂ)) ∘ (extChartAt J p).symm) (c p i) := fun p i =>
    xu_weakPartial hu X p (hD p).1 (hD p).2.1 i
  refine ⟨glueForm 𝒜 c, fun p i => glueForm_ae 𝒜 _ c hc p i, fun p => ⟨?_, fun i => ?_⟩⟩
  · exact xu_L2 hu X p (hD p).1
  · have hae := glueForm_ae 𝒜 _ c hc p i
    refine ⟨?_, ?_⟩
    · intro K hKt hK
      exact ((hc p i).1 K hKt hK).ae_eq
        (hae.filter_mono (ae_mono (Measure.restrict_mono hKt le_rfl))).symm
    · refine ((hc p i).2).congr_ae_deriv ?_
      exact (hae.filter_mono (ae_mono (Measure.restrict_mono interior_subset le_rfl))).symm

/-- **B1.** The global form `D(Xu)`. -/
theorem exists_form_Xu {g : Metric n M} {Γ : Set M} {k : Tensor n M} {X : ∀ x : M, T x}
    (hX : WeakGaugeBy g Γ k X) {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) :
    ∃ (D : ∀ p : M, Fin n → Fin n → E n → ℝ) (Dw : Form n M),
      (∀ p, GaugeData g Γ k X p (D p)) ∧
      (∀ p i, (fun y => Dw ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
        (extChartAt J p).target]
          cFormC (u ∘ (extChartAt J p).symm) (components X p) (D p) i) ∧
      (∀ p, LocalL2 (extChartAt J p).target
          (fun y => ((Xu u X ((extChartAt J p).symm y) : ℝ) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt J p).target i
          (fun y => ((Xu u X ((extChartAt J p).symm y) : ℝ) : ℂ))
          (fun y => Dw ((extChartAt J p).symm y) (frame p y i))) := by
  choose D hD using hX
  obtain ⟨Dw, h1, h2⟩ := exists_form_Xu_of_D hD hu
  exact ⟨D, Dw, hD, h1, h2⟩

/-- **B1** for two functions with the same chart derivatives `D`. -/
theorem exists_form_Xu_pair {g : Metric n M} {Γ : Set M} {k : Tensor n M} {X : ∀ x : M, T x}
    (hX : WeakGaugeBy g Γ k X) {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) :
    ∃ (D : ∀ p : M, Fin n → Fin n → E n → ℝ) (Dw Dw' : Form n M),
      (∀ p, GaugeData g Γ k X p (D p)) ∧
      (∀ p i, (fun y => Dw ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
        (extChartAt J p).target]
          cFormC (u ∘ (extChartAt J p).symm) (components X p) (D p) i) ∧
      (∀ p i, (fun y => Dw' ((extChartAt J p).symm y) (frame p y i)) =ᵐ[volume.restrict
        (extChartAt J p).target]
          cFormC (v ∘ (extChartAt J p).symm) (components X p) (D p) i) ∧
      (∀ p, LocalL2 (extChartAt J p).target
          (fun y => ((Xu u X ((extChartAt J p).symm y) : ℝ) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt J p).target i
          (fun y => ((Xu u X ((extChartAt J p).symm y) : ℝ) : ℂ))
          (fun y => Dw ((extChartAt J p).symm y) (frame p y i))) ∧
      (∀ p, LocalL2 (extChartAt J p).target
          (fun y => ((Xu v X ((extChartAt J p).symm y) : ℝ) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt J p).target i
          (fun y => ((Xu v X ((extChartAt J p).symm y) : ℝ) : ℂ))
          (fun y => Dw' ((extChartAt J p).symm y) (frame p y i))) := by
  choose D hD using hX
  obtain ⟨Dw, h1, h2⟩ := exists_form_Xu_of_D hD hu
  obtain ⟨Dw', h1', h2'⟩ := exists_form_Xu_of_D hD hv
  exact ⟨D, Dw, Dw', hD, h1, h1', h2, h2'⟩

end LocalCalderon.Global.T1Form
