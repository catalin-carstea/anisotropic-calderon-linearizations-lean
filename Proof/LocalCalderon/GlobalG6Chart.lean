module

public import Proof.LocalCalderon.DirichletDefs
public import Proof.LocalCalderon.Volume
public import Proof.LocalCalderon.Frames
public import Proof.LocalCalderon.WeakGreenData
public import Proof.LocalCalderon.GaugeSufficiencyPoint
public import Proof.LocalCalderon.SmoothDensityLocal
import Mathlib

/-! # G6, chart reduction: the weak Dirichlet equation read in one boundary chart

For `WeakDirichlet g μ A q u Du F` and a complex test function `φ` on the model space that is
smooth, compactly supported, supported in the open half of the chart target, the weak
equation becomes an integral identity on the target against the chart coefficients. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G6
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

/-- The chart integrand of the weak equation. -/
def chartInt (g : Metric (m + 1) M) (A : Form (m + 1) M) (q u : M → ℂ) (Du : Form (m + 1) M)
    (p : M) (φ : E (m + 1) → ℂ) (y : E (m + 1)) : ℂ :=
  (Real.sqrt (coeff g p y).det : ℂ) *
    ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((coeff g p y)⁻¹ i j : ℝ) : ℂ) *
      (Du ((extChartAt J p).symm y) (frame p y i) +
        Complex.I * A ((extChartAt J p).symm y) (frame p y i) * u ((extChartAt J p).symm y)) *
      (fderiv ℝ φ y (axis j) -
        Complex.I * A ((extChartAt J p).symm y) (frame p y j) * φ y)) +
      q ((extChartAt J p).symm y) * u ((extChartAt J p).symm y) * φ y)

/-- **Chart weak equation.** -/
theorem chart_weakEq {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} {q u : M → ℂ} {Du : Form (m + 1) M} {F : M → ℂ}
    (h : ∀ v : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ v → EqOn v 0 ((J).boundary M) →
      greenPair g μ A q u Du v = ∫ x, F x * v x ∂μ)
    (p : M) {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ (extChartAt J p).target) (hpos : ∀ y ∈ tsupport φ, 0 < y 0) :
    ∫ y in (extChartAt J p).target, chartInt g A q u Du p φ y =
      ∫ y in (extChartAt J p).target,
        (Real.sqrt (coeff g p y).det : ℂ) * (F ((extChartAt J p).symm y) * φ y) := by
  set e := extChartAt J p with he
  have hv := SmoothDens.contMDiff_pull (M := M) p hφ hc hs
  have h1 := h _ hv (fun x hx => SmoothDens.pull_eq_zero_boundary (M := M) p hpos hx)
  rw [greenPair_eq_integral] at h1
  have hvan : ∀ x, x ∉ e.source → gI g A q u Du (SmoothDens.pull p φ) x = 0 := by
    intro x hx
    have hx' : x ∉ e.symm '' tsupport φ := fun ⟨y, hy, hyx⟩ => hx (hyx ▸ e.map_target (hs hy))
    have h0 := SmoothDens.pull_eq_zero p hx'
    have h0' := SmoothDens.dform_pull_eq_zero p hc hs hx'
    have h2 : ∀ w : TangentSpace J x,
        (show ℂ from mfderiv J 𝓘(ℝ, ℂ) (SmoothDens.pull p φ) x w) = 0 :=
      fun w => DFunLike.congr_fun h0' w
    unfold gI
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have h3 := h2 (basisAt x j)
    simp only [] at h3 ⊢
    erw [h3]
    simp
  have hvan2 : ∀ x, x ∉ e.source → F x * SmoothDens.pull p φ x = 0 := by
    intro x hx
    have hx' : x ∉ e.symm '' tsupport φ := fun ⟨y, hy, hyx⟩ => hx (hyx ▸ e.map_target (hs hy))
    rw [SmoothDens.pull_eq_zero p hx', mul_zero]
  rw [hμ.integral_chart p hvan, hμ.integral_chart p hvan2] at h1
  refine Eq.trans ?_ (h1.trans ?_)
  · refine setIntegral_congr_fun (measurableSet_extChartAt_target p) fun y hy => ?_
    rw [Complex.real_smul]
    unfold chartInt gI
    set x := e.symm y with hx
    have hxs : x ∈ e.source := e.map_target hy
    have hex : e x = y := e.right_inv hy
    let dvy : TangentSpace J x →L[ℝ] ℂ := mfderiv J 𝓘(ℝ, ℂ) (SmoothDens.pull p φ) x
    have key := gram_contraction_eq_coeff g p hy
      (Du x + (Complex.I * u x) • A x) (dvy - (Complex.I * (SmoothDens.pull p φ) x) • A x)
    have hdv : ∀ j, dvy (frame p y j) = fderiv ℝ φ y (axis j) := by
      intro j
      have := SmoothDens.dform_pull_fr (M := M) p hφ hxs j
      have hfr : (frame p (e x) j : E (m + 1)) = (frame p y j : E (m + 1)) := by rw [hex]
      rw [hex] at this
      have h4 : dvy (frame p y j) = dvy (fr p x j) := by
        show dvy (frame p y j) = dvy (frame p (e x) j)
        rw [hfr]
      rw [h4]
      exact this
    have hvx : SmoothDens.pull p φ x = φ y := by
      rw [SmoothDens.pull_apply_of_mem p φ hxs, hex]
    have hS : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((coeff g p y)⁻¹ i j : ℝ) : ℂ) *
        (Du x (frame p y i) + Complex.I * A x (frame p y i) * u x) *
        (fderiv ℝ φ y (axis j) - Complex.I * A x (frame p y j) * φ y)) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (Du x (basisAt x i) + Complex.I * A x (basisAt x i) * u x) *
        ((show ℂ from mfderiv J 𝓘(ℝ, ℂ) (SmoothDens.pull p φ) x (basisAt x j)) -
          Complex.I * A x (basisAt x j) * SmoothDens.pull p φ x) := by
      refine Eq.trans ?_ (Eq.trans key.symm ?_)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        show _ = _ * (Du x (frame p y i) + (Complex.I * u x) * A x (frame p y i)) *
          (dvy (frame p y j) - (Complex.I * (SmoothDens.pull p φ) x) * A x (frame p y j))
        rw [hdv j, hvx]
        ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        show _ * (Du x (basisAt x i) + (Complex.I * u x) * A x (basisAt x i)) *
          ((show ℂ from mfderiv J 𝓘(ℝ, ℂ) (SmoothDens.pull p φ) x (basisAt x j)) -
            (Complex.I * (SmoothDens.pull p φ) x) * A x (basisAt x j)) = _
        ring
    rw [hS, hvx]
  · refine setIntegral_congr_fun (measurableSet_extChartAt_target p) fun y hy => ?_
    rw [SmoothDens.pull_apply_of_mem p φ (e.map_target hy), e.right_inv hy, Complex.real_smul]

end LocalCalderon.G6
