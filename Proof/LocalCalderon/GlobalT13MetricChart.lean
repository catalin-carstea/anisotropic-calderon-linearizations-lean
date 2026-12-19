module

public import Proof.LocalCalderon.GlobalT13LieAlgebra
import Proof.LocalCalderon.H10Frame
import Mathlib

/-! # T13: first jet of the metric in an incident cap chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
local notation "En" => LocalCalderon.E n
local notation "J" => 𝓡∂ n

/-- Bilinear form in the Euclidean axes with the given entries. -/
def chartBilinear (c : Fin n → Fin n → ℝ) : En →L[ℝ] En →L[ℝ] ℝ :=
  ∑ a, ∑ b, c a b • (EuclideanSpace.proj a : En →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj b : En →L[ℝ] ℝ)

omit [NeZero n] in
theorem chartBilinear_apply (c : Fin n → Fin n → ℝ) (v w : En) :
    chartBilinear c v w = ∑ a, ∑ b, v a * w b * c a b := by
  simp only [chartBilinear, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change c a b * (v a * w b) = _
  ring

omit [NeZero n] in
@[simp] theorem chartBilinear_axis (c : Fin n → Fin n → ℝ) (i j : Fin n) :
    chartBilinear c (axis i) (axis j) = c i j := by
  classical
  rw [chartBilinear_apply]
  simp [axis]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

def chartMetric (g : Metric n M) (p : M) (y : En) : En →L[ℝ] En →L[ℝ] ℝ :=
  chartBilinear (coeff g p y)

omit [T2Space M] in
theorem chartMetric_contDiffOn (g : Metric n M) (p : M) :
    ContDiffOn ℝ ∞ (chartMetric g p) (extChartAt J p).target := by
  unfold chartMetric chartBilinear
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
  let C : En →L[ℝ] En →L[ℝ] ℝ :=
    (EuclideanSpace.proj a : En →L[ℝ] ℝ).smulRight (EuclideanSpace.proj b)
  let l : ℝ →L[ℝ] (En →L[ℝ] En →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight C
  exact (ContinuousLinearMap.contDiff (F := En →L[ℝ] En →L[ℝ] ℝ) l).comp_contDiffOn (coeff_contDiffOn g p a b)

omit [T2Space M] [IsManifold (𝓡∂ n) ∞ M] in
private theorem chartFrame_bilinear (k : Tensor n M) (p : M) (y v w) :
    chartBilinear (tensorCoeff k p · · y) v w =
      k ((extChartAt J p).symm y)
        (mfderivWithin 𝓘(ℝ, En) J (extChartAt J p).symm (range J) y v)
        (mfderivWithin 𝓘(ℝ, En) J (extChartAt J p).symm (range J) y w) := by
  let L : En →L[ℝ] En := mfderivWithin 𝓘(ℝ, En) J (extChartAt J p).symm (range J) y
  let form : En →L[ℝ] En →L[ℝ] ℝ := k ((extChartAt J p).symm y)
  calc
    chartBilinear (tensorCoeff k p · · y) v w = ∑ a, ∑ b, v a * w b * form (L (axis a)) (L (axis b)) :=
      chartBilinear_apply _ _ _
    _ = form (L v) (L w) := (bilin_expand (ContinuousLinearMap.bilinearComp form L L) v w).symm

/-- A tensor agreeing under the cap embedding obeys the same law on chart coefficients. -/
theorem chartBilinear_cap {Γ : Set M} (c : Cap n Γ) {k k' : Tensor n M}
    (hk : ∀ x (v w : TangentSpace J x), k' (c.emb x) (mfderiv J J c.emb x v)
      (mfderiv J J c.emb x w) = k x v w)
    (p q : M) {y : En} (hy : y ∈ chartRepDom (n := n) c.emb q p) (v w : En) :
    let F := chartRep (n := n) c.emb q p
    let A := fderivWithin ℝ F (range J) y
    chartBilinear (tensorCoeff k p · · y) v w =
      chartBilinear (tensorCoeff k' q · · (F y)) (A v) (A w) := by
  dsimp only
  rw [chartFrame_bilinear, chartFrame_bilinear]
  have hv := frame_op c.smooth q p hy v
  have hw := frame_op c.smooth q p hy w
  generalize hp : (extChartAt J q).symm (chartRep (n := n) c.emb q p y) = z
  have hz : z = c.emb ((extChartAt J p).symm y) :=
    hp.symm.trans (symm_chartRep hy)
  change _ = k' z _ _
  calc
    _ = k' (c.emb ((extChartAt J p).symm y)) _ _ := (hk _ _ _).symm
    _ = _ := (congrArg₂
        (fun v w : En => k' (c.emb ((extChartAt J p).symm y)) v w) hv hw).trans
          (tensor_congr_point k' hz.symm _ _)

theorem chartMetric_cap {Γ : Set M} (c : Cap n Γ) {g g' : Metric n M} (hg : CapMetric c g g')
    (p q : M) {y : En} (hy : y ∈ chartRepDom (n := n) c.emb q p) (v w : En) :
    let F := chartRep (n := n) c.emb q p
    let A := fderivWithin ℝ F (range J) y
    chartMetric g p y v w = chartMetric g' q (F y) (A v) (A w) :=
  chartBilinear_cap c (k := g.inner) (k' := g'.inner) hg p q hy v w


omit [T2Space M] in
/-- The axis entries of the metric derivative in the open chart are the partial derivatives
used by the weak Lie derivative. -/
theorem chartMetric_fderiv_axis (g : Metric n M) (p : M) {y : En}
    (hy : y ∈ interior (extChartAt J p).target) (a i j : Fin n) :
    fderiv ℝ (chartMetric g p) y (axis a) (axis i) (axis j) =
      partialD a (fun z => coeff g p z i j) y := by
  have hs : (extChartAt J p).target ∈ 𝓝 y :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
  have hc := ((chartMetric_contDiffOn g p) y (interior_subset hy)).contDiffAt hs
  have h := hc.differentiableAt (by simp)
  have hf := (h.hasFDerivAt.clm_apply (hasFDerivAt_const (axis i) y)).clm_apply
    (hasFDerivAt_const (axis j) y)
  have he : (fun z => chartMetric g p z (axis i) (axis j)) =
      fun z => coeff g p z i j := funext fun z => chartBilinear_axis _ _ _
  rw [he] at hf
  rw [partialD, hf.fderiv]
  simp

/-- Differentiate the pointwise cap metric identity on an open chart piece. -/
theorem chartMetric_cap_fderiv {Γ : Set M} (c : Cap n Γ)
    {g g' : Metric n M} (hg : CapMetric c g g') (p q : M)
    {S : Set En} (hS : IsOpen S) (hdom : S ⊆ chartRepDom (n := n) c.emb q p)
    {F : En → En} (hF : ContDiff ℝ ∞ F)
    (hEq : EqOn F (chartRep (n := n) c.emb q p) S)
    (hder : ∀ y ∈ S, fderiv ℝ F y =
      fderivWithin ℝ (chartRep (n := n) c.emb q p) (range J) y)
    (hmap : MapsTo F S (interior (extChartAt J q).target))
    {y : En} (hy : y ∈ S) (w u v : En) :
    let A := fderiv ℝ F y
    let H := fderiv ℝ (fderiv ℝ F) y
    fderiv ℝ (chartMetric g p) y w u v =
      fderiv ℝ (chartMetric g' q) (F y) (A w) (A u) (A v) +
        chartMetric g' q (F y) (H w u) (A v) +
        chartMetric g' q (F y) (A u) (H w v) := by
  let e := extChartAt J p
  let e' := extChartAt J q
  have hys : e.target ∈ 𝓝 y :=
    Filter.mem_of_superset (hS.mem_nhds hy) (fun z hz => (hdom hz).1)
  have hyq : e'.target ∈ 𝓝 (F y) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds (hmap hy)) interior_subset
  have hc := ((chartMetric_contDiffOn g p) y (hdom hy).1).contDiffAt hys
  have hG := hc.differentiableAt (by simp)
  have hc' := ((chartMetric_contDiffOn g' q) (F y) (interior_subset (hmap hy))).contDiffAt hyq
  have hG' := hc'.differentiableAt (by simp)
  have hA := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have hF' := hF.differentiable (by simp) y
  have hd₁ := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).clm_apply
    (hasFDerivAt_const v y)
  have hd₂ := ((hG'.hasFDerivAt.comp y hF'.hasFDerivAt).clm_apply
    (hA.hasFDerivAt.clm_apply (hasFDerivAt_const u y))).clm_apply
      (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v y))
  have he : (fun z => chartMetric g p z u v) =ᶠ[𝓝 y]
      fun z => chartMetric g' q (F z) (fderiv ℝ F z u) (fderiv ℝ F z v) := by
    filter_upwards [hS.mem_nhds hy] with z hz
    rw [hder z hz, hEq hz]
    exact chartMetric_cap c hg p q (hdom hz) u v
  have h := congrArg (fun L => L w) (hd₁.unique (hd₂.congr_of_eventuallyEq he))
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.zero_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, map_zero, zero_add] at h
  exact h.trans (by ring)

end LocalCalderon.Global.Cap
