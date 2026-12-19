module

public import Proof.LocalCalderon.GlobalT1Form
public import Proof.LocalCalderon.GlobalT1FormB4
public import Proof.LocalCalderon.GlobalT1DivXu
import Mathlib

/-! # T1 assembly, auxiliary chart lemmas -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T1Form
open Set MeasureTheory Filter Finset
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

theorem psi_eq (f : E n → ℝ) (a : Fin n) {y : E n} (hy : range J ∈ 𝓝 y) :
    T1Div.psi f a y = partialD a f y := by
  unfold T1Div.psi partialD
  rw [fderivWithin_of_mem_nhds hy]

theorem psi2_eq (f : E n → ℝ) (i a : Fin n) {y : E n} (hy : range J ∈ 𝓝 y) :
    T1Div.psi2 f i a y = partialD i (partialD a f) y := by
  unfold T1Div.psi2
  rw [psi_eq _ _ hy]
  unfold partialD
  congr 1
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_interior (s := range J)).mem_nhds (mem_interior_iff_mem_nhds.2 hy)]
    with z hz
  exact psi_eq f a (mem_interior_iff_mem_nhds.1 hz)

theorem cFormR_eq_dxu (p : M) (û : E n → ℝ) (V : Fin n → E n → ℝ)
    (D : Fin n → Fin n → E n → ℝ) (i : Fin n) {y : E n}
    (hy : y ∈ interior (extChartAt J p).target) :
    cFormR û V D i y = T1Div.dxu û V D i y := by
  have hr : range J ∈ 𝓝 y := mem_interior_iff_mem_nhds.1 (interior_target_subset p hy)
  unfold cFormR T1Div.dxu
  refine sum_congr rfl fun a _ => ?_
  rw [psi_eq _ _ hr, psi2_eq _ _ _ hr]
  ring

theorem localL2_congr_ae {D : Set (E n)} {F : Type*} [NormedAddCommGroup F] {f g : E n → F}
    (hf : LocalL2 D f) (h : f =ᵐ[volume.restrict D] g) : LocalL2 D g := by
  intro K hK hKc
  refine (hf K hK hKc).ae_eq ?_
  exact ae_restrict_of_ae_restrict_of_subset hK h

theorem restrict_target_eq (p : M) :
    volume.restrict (extChartAt J p).target =
      volume.restrict (interior (extChartAt J p).target) := by
  refine Measure.restrict_congr_set ?_
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · exact volume_target_diff_interior p
  · exact measure_mono_null (t := ∅) (fun y hy => absurd (interior_subset hy.1) hy.2) measure_empty

theorem ae_target_of_interior (p : M) {P : E n → Prop}
    (h : ∀ᵐ y ∂volume.restrict (interior (extChartAt J p).target), P y) :
    ∀ᵐ y ∂volume.restrict (extChartAt J p).target, P y := by
  rwa [restrict_target_eq]

theorem continuousOn_inv_coeff (g : Metric n M) (p : M) (i j : Fin n) :
    ContinuousOn (fun y => (coeff g p y)⁻¹ i j) (extChartAt J p).target := by
  have hA : ContinuousOn (fun y => coeff g p y) (extChartAt J p).target :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => (coeff_contDiffOn g p a b).continuousOn
  have h1 : ContinuousOn (fun y => (coeff g p y).det) (extChartAt J p).target :=
    (continuous_id.matrix_det).comp_continuousOn hA
  have h2 : ContinuousOn (fun y => (coeff g p y).adjugate i j) (extChartAt J p).target :=
    continuousOn_pi.1 (continuousOn_pi.1 ((continuous_id.matrix_adjugate).comp_continuousOn hA) i) j
  have h3 : ContinuousOn (fun y => ((coeff g p y).det)⁻¹ * (coeff g p y).adjugate i j)
      (extChartAt J p).target :=
    (h1.inv₀ fun y hy => (coeff_det_pos g p hy).ne').mul h2
  exact h3.congr fun y _ => inv_apply_eq _ _ _

/-- A continuous-on-the-target version of the chart derivative of `u`. -/
def duF (u : M → ℝ) (p : M) (j : Fin n) (y : E n) : ℝ :=
  fderivWithin ℝ (u ∘ (extChartAt J p).symm) (extChartAt J p).target y (axis j)

theorem continuousOn_duF {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (p : M) (j : Fin n) :
    ContinuousOn (duF u p j) (extChartAt J p).target := by
  have hd := contDiffOn_read hu p
  have := hd.continuousOn_fderivWithin (uniqueDiffOn_target (n := n) p) (by simp)
  exact this.clm_apply continuousOn_const

theorem duC_eq_duF {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (p : M) {y : E n}
    (hy : y ∈ interior (extChartAt J p).target) (j : Fin n) : duC u p y j = duF u p j y := by
  unfold duF
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hy)]
  exact (fderiv_read_axis hu p hy j).symm

/-- The chart coefficient of `K_{ij}` in the chart reading of `variation`. -/
def varCoef (g : Metric n M) (u v : M → ℝ) (p : M) (i j : Fin n) (y : E n) : ℝ :=
  1 / 2 * (coeff g p y)⁻¹ i j * (∑ a, ∑ b, (coeff g p y)⁻¹ a b * duF u p a y * duF v p b y) -
    (∑ l, (coeff g p y)⁻¹ i l * duF u p l y) * (∑ l, (coeff g p y)⁻¹ j l * duF v p l y)

theorem continuousOn_varCoef (g : Metric n M) {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) (p : M) (i j : Fin n) :
    ContinuousOn (varCoef g u v p i j) (extChartAt J p).target := by
  unfold varCoef
  have hc := continuousOn_inv_coeff g p
  have hu' := continuousOn_duF hu p
  have hv' := continuousOn_duF hv p
  refine (((continuousOn_const.mul (hc i j)).mul ?_)).sub ?_
  · exact continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ =>
      ((hc a b).mul (hu' a)).mul (hv' b)
  · exact (continuousOn_finsetSum _ fun l _ => (hc i l).mul (hu' l)).mul
      (continuousOn_finsetSum _ fun l _ => (hc j l).mul (hv' l))

theorem alg_var (C K : Matrix (Fin n) (Fin n) ℝ) (z w : Fin n → ℝ) (P : ℝ) :
    (1 / 2 * ∑ i, ∑ j, C i j * K i j) * P - ∑ i, ∑ j, z i * w j * K i j =
      ∑ i, ∑ j, (1 / 2 * C i j * P - z i * w j) * K i j := by
  have e1 : (1 / 2 * ∑ i, ∑ j, C i j * K i j) * P = ∑ i, ∑ j, (1 / 2 * C i j * P) * K i j := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [e1, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem variation_chart_eq (g : Metric n M) (k : Tensor n M) (hks : ∀ x a b, k x a b = k x b a)
    {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) (p : M)
    {y : E n} (hy : y ∈ interior (extChartAt J p).target) :
    variation g k u v ((extChartAt J p).symm y) =
      ∑ i, ∑ j, varCoef g u v p i j y * tensorCoeff k p i j y := by
  rw [variation_chart g k u v p (interior_subset hy) hks]
  simp only [duC_eq_duF hu p hy, duC_eq_duF hv p hy]
  exact alg_var ((coeff g p y)⁻¹) (Matrix.of fun i j => tensorCoeff k p i j y)
    (fun i => ∑ l, (coeff g p y)⁻¹ i l * duF u p l y)
    (fun i => ∑ l, (coeff g p y)⁻¹ i l * duF v p l y)
    (∑ a, ∑ b, (coeff g p y)⁻¹ a b * duF u p a y * duF v p b y)

theorem localL2_variation (g : Metric n M) {k : Tensor n M} (hk : SymmetricL2 k)
    {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) (p : M) :
    LocalL2 (extChartAt J p).target
      (fun y => variation g k u v ((extChartAt J p).symm y)) := by
  have h1 : LocalL2 (extChartAt J p).target
      (fun y => ∑ i, ∑ j, varCoef g u v p i j y * tensorCoeff k p i j y) :=
    LocalL2.sum _ fun i _ => LocalL2.sum _ fun j _ =>
      LocalL2.smul_continuousOn (continuousOn_varCoef g hu hv p i j) (hk.2 p i j)
  refine localL2_congr_ae h1 ?_
  exact ae_target_of_interior p (ae_restrict_of_forall_mem isOpen_interior.measurableSet
    fun y hy => (variation_chart_eq g k hk.1 hu hv p hy).symm)

theorem localL2_dPair (g : Metric n M) {Dw : Form n M} {v : M → ℝ}
    (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) (p : M)
    (hd : ∀ i, LocalL2 (extChartAt J p).target
      (fun y => Dw ((extChartAt J p).symm y) (frame p y i))) :
    LocalL2 (extChartAt J p).target (fun y => dPair g Dw v ((extChartAt J p).symm y)) := by
  have hc : ∀ i j, ContinuousOn (fun y => (((coeff g p y)⁻¹ i j : ℝ) : ℂ) *
      ((duF v p j y : ℝ) : ℂ)) (extChartAt J p).target := fun i j =>
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv_coeff g p i j)).mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_duF hv p j))
  have h1 : LocalL2 (extChartAt J p).target (fun y => ∑ i, ∑ j,
      (((coeff g p y)⁻¹ i j : ℝ) : ℂ) * ((duF v p j y : ℝ) : ℂ) *
        Dw ((extChartAt J p).symm y) (frame p y i)) :=
    LocalL2.sum _ fun i _ => LocalL2.sum _ fun j _ =>
      LocalL2.smul_continuousOn (hc i j) (hd i)
  refine localL2_congr_ae h1 ?_
  refine ae_target_of_interior p (ae_restrict_of_forall_mem isOpen_interior.measurableSet
    fun y hy => ?_)
  show _ = dPair g Dw v ((extChartAt J p).symm y)
  rw [dPair_chart g Dw v p (interior_subset hy)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [duC_eq_duF hv p hy]
  ring

end LocalCalderon.Global.T1Form
