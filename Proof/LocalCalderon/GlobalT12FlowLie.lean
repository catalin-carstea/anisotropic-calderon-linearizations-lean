module

public import Proof.LocalCalderon.GlobalT13LieChart
public import Proof.LocalCalderon.GlobalT13Sobolev
import Proof.LocalCalderon.GlobalWeakLieTransport
import TauCeti.MeasureTheory.Function.Jacobian
import Mathlib

/-! # T12: the Lie equation in the defining flow chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Filter MeasureTheory Set TopologicalSpace Matrix
open scoped ContDiff Topology
open LocalCalderon.Global.Cap

variable {n : ℕ} [NeZero n]

set_option backward.isDefEq.respectTransparency false

/-- Pull back covariant matrix coefficients by a smooth Euclidean map. -/
def pullChartMatrix (F : E n → E n) (G : E n → Matrix (Fin n) (Fin n) ℝ)
    (x : E n) (i j : Fin n) : ℝ :=
  chartBilinear (fun a b => G (F x) a b) (fderiv ℝ F x (axis i)) (fderiv ℝ F x (axis j))

theorem chartBilinear_pullChartMatrix (F : E n → E n) (G : E n → Matrix (Fin n) (Fin n) ℝ)
    (x u v : E n) :
    chartBilinear (fun a b => pullChartMatrix F G x a b) u v =
      chartBilinear (fun a b => G (F x) a b) (fderiv ℝ F x u) (fderiv ℝ F x v) := by
  let A := fderiv ℝ F x
  let B := chartBilinear (fun a b => G (F x) a b)
  exact chartBilinear_eq_of_axes (chartBilinear (fun a b => pullChartMatrix F G x a b))
    (ContinuousLinearMap.bilinearComp B A A) (fun i j => by rw [chartBilinear_axis]; rfl) u v

omit [NeZero n] in
theorem chartBilinear_contDiffOn {U : Set (E n)} {G : E n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => chartBilinear (fun a b => G x a b)) U := by
  unfold chartBilinear
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
  let C : E n →L[ℝ] E n →L[ℝ] ℝ :=
    (EuclideanSpace.proj a : E n →L[ℝ] ℝ).smulRight (EuclideanSpace.proj b)
  let l : ℝ →L[ℝ] (E n →L[ℝ] E n →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight C
  exact (ContinuousLinearMap.contDiff (F := E n →L[ℝ] E n →L[ℝ] ℝ) l).comp_contDiffOn (hG a b)

omit [NeZero n] in
theorem pullChartMatrix_contDiff {F : E n → E n} (hF : ContDiff ℝ ∞ F)
    {G : E n → Matrix (Fin n) (Fin n) ℝ} (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    (i j : Fin n) : ContDiff ℝ ∞ fun x => pullChartMatrix F G x i j := by
  have hG' : ContDiff ℝ ∞ (fun x => chartBilinear (fun a b => G x a b)) :=
    contDiffOn_univ.1 (chartBilinear_contDiffOn (fun a b => (hG a b).contDiffOn))
  have hA (i : Fin n) : ContDiff ℝ ∞ (fun y => fderiv ℝ F y (axis i)) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ((hG'.comp hF).clm_apply (hA i)).clm_apply (hA j)

theorem pullChartMatrix_localL2 {S T : Set (E n)} {F : E n → E n} (hF : ContDiff ℝ ∞ F)
    (hdet : ∀ y ∈ S, (fderiv ℝ F y).det ≠ 0) (hmap : MapsTo F S T)
    {K : E n → Matrix (Fin n) (Fin n) ℝ} (hK : ∀ i j, LocalL2 T (fun x => K x i j)) (i j : Fin n) :
    LocalL2 S (fun x => pullChartMatrix F K x i j) := by
  simp_rw [pullChartMatrix, chartBilinear_apply]
  refine LocalL2.sum _ fun a _ => LocalL2.sum _ fun b _ => ?_
  have hA (i a : Fin n) : Continuous (fun y => fderiv ℝ F y (axis i) a) :=
    (EuclideanSpace.proj a).continuous.comp ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h := LocalL2.smul_continuousOn (c := fun x => fderiv ℝ F x (axis i) a * fderiv ℝ F x (axis j) b)
    ((hA i a).mul (hA j b)).continuousOn (localL2_comp_real (hK a b) hF hdet hmap)
  simpa only [smul_eq_mul, mul_comm] using h

/-- The components of the pulled back field and the weak derivative given by the inverse
Jacobian product rule. -/
def pullChartField (F : E n → E n) (V : Fin n → E n → ℝ) (a : Fin n) (x : E n) : ℝ :=
  ∑ b, inverseJacobianEntry F a b x * V b (F x)

def pullChartFieldDeriv (F : E n → E n) (V : Fin n → E n → ℝ)
    (D : Fin n → Fin n → E n → ℝ) (i a : Fin n) (x : E n) : ℝ :=
  ∑ b, (inverseJacobianEntry F a b x * (∑ j, (fderiv ℝ F x (axis i) j) * D j b (F x)) +
    fderiv ℝ (inverseJacobianEntry F a b) x (axis i) * V b (F x))

theorem push_pullChartField {F : E n → E n} {x : E n} (hdet : (fderiv ℝ F x).det ≠ 0)
    (V : Fin n → E n → ℝ) :
    fderiv ℝ F x (WithLp.toLp 2 (fun a => pullChartField F V a x)) =
      WithLp.toLp 2 (fun a => V a (F x)) := by
  let L := fderiv ℝ F x
  have hunit := (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).2 (isUnit_iff_ne_zero.mpr hdet)
  have hbij := (Module.End.isUnit_iff _).mp hunit
  let A := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hA : (A : E n →L[ℝ] E n) = L := by ext u; rfl
  have hAinv : ContinuousLinearMap.inverse L = (A.symm : E n →L[ℝ] E n) := by
    rw [← hA]
    exact ContinuousLinearMap.inverse_equiv A
  have hcoord : (WithLp.toLp 2 (fun a => pullChartField F V a x) : E n) =
      A.symm (WithLp.toLp 2 (fun a => V a (F x))) := by
    ext a
    change (∑ b, inverseJacobianEntry F a b x * V b (F x)) =
      A.symm (WithLp.toLp 2 (fun a => V a (F x))) a
    simp only [inverseJacobianEntry, ← show L = fderiv ℝ F x from rfl, hAinv]
    let p : E n →L[ℝ] ℝ := EuclideanSpace.proj a
    change (∑ i, p (A.symm (axis i)) * V i (F x)) =
      p (A.symm (WithLp.toLp 2 (fun i => V i (F x))))
    simpa only [mul_comm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
      (clm_exp (p.comp (A.symm : E n →L[ℝ] E n))
        (WithLp.toLp 2 (fun a => V a (F x)))).symm
  rw [hcoord, ← show (A : E n →L[ℝ] E n) = fderiv ℝ F x from hA]
  exact A.apply_symm_apply _

/-- Transport the weak Lie equation through the flow coordinate map. The new weak derivative is
the one supplied by the product rule, rather than a pointwise derivative of the field. -/
theorem pullChartField_lie {U W : Opens (E n)} {F : E n → E n}
    (hF : ContDiff ℝ ∞ F) (hdet : ∀ x ∈ (U : Set (E n)), (fderiv ℝ F x).det ≠ 0)
    (hmap : MapsTo F U W) (hinj : InjOn F U)
    {G K : E n → Matrix (Fin n) (Fin n) ℝ} (hG : ∀ i j, ContDiff ℝ ∞ (fun x => G x i j))
    {V : Fin n → E n → ℝ} {D : Fin n → Fin n → E n → ℝ}
    (hV : ∀ a, LocalL2 (W : Set (E n)) (V a))
    (hD : ∀ i a, WeakPartial (W : Set (E n)) i (V a) (D i a))
    (hLie : ∀ᵐ x ∂volume.restrict (W : Set (E n)), ∀ i j, K x i j = ∑ a,
      (V a x * partialD a (fun y => G y i j) x + G x a j * D i a x + G x i a * D j a x)) :
    (∀ a, LocalL2 (U : Set (E n)) (pullChartField F V a)) ∧
    (∀ i a, WeakPartial (U : Set (E n)) i (pullChartField F V a) (pullChartFieldDeriv F V D i a)) ∧
    ∀ᵐ x ∂volume.restrict (U : Set (E n)), ∀ i j, pullChartMatrix F K x i j = ∑ a,
      (pullChartField F V a x * partialD a (fun y => pullChartMatrix F G y i j) x +
        pullChartMatrix F G x a j * pullChartFieldDeriv F V D i a x +
        pullChartMatrix F G x i a * pullChartFieldDeriv F V D j a x) := by
  have hInt : MapsTo F (interior (U : Set (E n))) (interior (W : Set (E n))) := by
    simpa only [U.isOpen.interior_eq, W.isOpen.interior_eq] using hmap
  obtain ⟨hw, hd⟩ := pullField_weakPartial_piece hF hdet hmap hInt hV hD
  let g : E n → E n →L[ℝ] E n →L[ℝ] ℝ := fun x => chartBilinear (fun a b => G x a b)
  let g' : E n → E n →L[ℝ] E n →L[ℝ] ℝ := fun x => chartBilinear (fun a b => pullChartMatrix F G x a b)
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.1 (chartBilinear_contDiffOn fun i j => (hG i j).contDiffOn)
  have hg' : ContDiff ℝ ∞ g' := contDiffOn_univ.1 (chartBilinear_contDiffOn fun i j =>
    (pullChartMatrix_contDiff hF hG i j).contDiffOn)
  have hWOp : (⟨interior (W : Set (E n)), isOpen_interior⟩ : Opens (E n)) = W := by
    ext x
    simp [W.isOpen.interior_eq]
  have hUOp : (⟨interior (U : Set (E n)), isOpen_interior⟩ : Opens (E n)) = U := by
    ext x
    simp [U.isOpen.interior_eq]
  have hdW i a : TauCeti.HasWeakLineDerivOn volume W (V a) (D i a) (axis i) := by
    have h := (hD i a).2
    rwa [hWOp] at h
  have hdU i a : TauCeti.HasWeakLineDerivOn volume U (pullChartField F V a)
      (pullChartFieldDeriv F V D i a) (axis i) := by
    have h := (hd i a).2
    rwa [hUOp] at h
  have hcov := weakChartLie_change_chart_ae hF.contDiffOn hdet hmap
    hg'.contDiffOn hg.contDiffOn (fun x _ u v => chartBilinear_pullChartMatrix F G x u v)
    hdU hdW (ae_restrict_of_forall_mem U.isOpen.measurableSet fun x hx =>
      push_pullChartField (hdet x hx) V)
  have hLieF := ae_restrict_comp_of_differentiableOn volume U.isOpen
    (hF.differentiable (by simp)).differentiableOn hinj hdet hmap hLie
  refine ⟨hw, hd, ?_⟩
  filter_upwards [hcov, hLieF] with x hx hL i j
  have hbilin : ∀ u v, chartBilinear (fun a b => K (F x) a b) u v =
      weakChartLie g (F x) (WithLp.toLp 2 (fun a => V a (F x)))
        (vectorJet (fun i a => D i a (F x))) u v := by
    apply chartBilinear_eq_of_axes
    intro i j
    rw [chartBilinear_axis, weakChartLie_axis (hg.differentiable (by simp) (F x))]
    simpa only [g, chartBilinear_axis, partialD] using hL i j
  rw [pullChartMatrix, hbilin, ← hx]
  rw [weakChartLie_axis (hg'.differentiable (by simp) x)]
  simp only [g', chartBilinear_axis, partialD]

end LocalCalderon.Global.T12
