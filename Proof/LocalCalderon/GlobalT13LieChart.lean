module

public import Proof.LocalCalderon.GlobalT13VectorJet
import Mathlib
import TauCeti.MeasureTheory.Function.Jacobian

/-! # T13: the weak Lie equation in a pulled-back chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
local notation "En" => LocalCalderon.E n
local notation "J" => 𝓡∂ n

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The bilinear form represented by the coordinate expression of the Lie derivative. -/
def chartLieJet (g : Metric n M) (p : M) (y : En) (X : En) (D : En →L[ℝ] En) :
    En →L[ℝ] En →L[ℝ] ℝ :=
  fderiv ℝ (chartMetric g p) y X +
    ContinuousLinearMap.bilinearComp (chartMetric g p y) D (ContinuousLinearMap.id ℝ En) +
    ContinuousLinearMap.bilinearComp (chartMetric g p y) (ContinuousLinearMap.id ℝ En) D

omit [T2Space M] in
@[simp] theorem chartLieJet_apply (g : Metric n M) (p : M) (y X : En)
    (D : En →L[ℝ] En) (u v : En) :
    chartLieJet g p y X D u v =
      fderiv ℝ (chartMetric g p) y X u v +
        chartMetric g p y (D u) v + chartMetric g p y u (D v) := rfl

omit [T2Space M] in
theorem chartLieJet_axis (g : Metric n M) (p : M) {y : En}
    (hy : y ∈ interior (extChartAt J p).target) (X : Fin n → ℝ)
    (D : Fin n → Fin n → ℝ) (i j : Fin n) :
    chartLieJet g p y (WithLp.toLp 2 X) (vectorJet D) (axis i) (axis j) =
      ∑ a, (X a * partialD a (fun z => coeff g p z i j) y +
        coeff g p y a j * D i a + coeff g p y i a * D j a) := by
  let G := chartMetric g p y
  rw [chartLieJet_apply]
  have h₀ := clm_exp (((ContinuousLinearMap.apply ℝ ℝ (axis j)).comp
    (ContinuousLinearMap.apply ℝ (En →L[ℝ] ℝ) (axis i))).comp
      (fderiv ℝ (chartMetric g p) y)) (WithLp.toLp 2 X)
  change fderiv ℝ (chartMetric g p) y (WithLp.toLp 2 X) (axis i) (axis j) =
    ∑ a, X a * fderiv ℝ (chartMetric g p) y (axis a) (axis i) (axis j) at h₀
  have h₁ := clm_exp (G.flip (axis j)) (vectorJet D (axis i))
  have h₂ := clm_exp (G (axis i)) (vectorJet D (axis j))
  simp only [ContinuousLinearMap.flip_apply, vectorJet_axis] at h₁ h₂
  change _ + G (vectorJet D (axis i)) (axis j) + G (axis i) (vectorJet D (axis j)) = _
  rw [h₀, h₁, h₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [chartMetric_fderiv_axis g p hy]
  dsimp only [G, chartMetric]
  rw [chartBilinear_axis (coeff g p y) a j, chartBilinear_axis (coeff g p y) i a]
  ring

theorem chartBilinear_eq_of_axes (K L : En →L[ℝ] En →L[ℝ] ℝ)
    (h : ∀ i j, K (axis i) (axis j) = L (axis i) (axis j)) (u v : En) :
    K u v = L u v := by
  rw [bilin_expand, bilin_expand L]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg ((u i * v j) * ·) (h i j)

local notation "T" => TangentSpace J

/-- If the weak Lie equation holds in the enlarged chart, its pullback holds almost
everywhere in the original chart piece with the actual weak derivatives. -/
theorem pullField_lie_chart_piece {Γ : Set M} (c : Cap n Γ)
    {g g' : Metric n M} (hg : CapMetric c g g') {k k' : Tensor n M} (hk : CapTensor c k k')
    (X : ∀ x : M, T x) (p q : M) {S : Set En}
    (hdom : S ⊆ chartRepDom (n := n) c.emb q p) {F : En → En}
    (hF : ContDiff ℝ ∞ F) (hEq : EqOn F (chartRep (n := n) c.emb q p) S)
    (hder : ∀ y ∈ S, fderiv ℝ F y =
      fderivWithin ℝ (chartRep (n := n) c.emb q p) (range J) y)
    (hdet : ∀ y ∈ S, (fderiv ℝ F y).det ≠ 0)
    (hmap : MapsTo F (interior S) (interior (extChartAt J q).target))
    {D D' : Fin n → Fin n → En → ℝ}
    (hD : ∀ i a, WeakPartial S i (components (pullVectorField c X) p a) (D i a))
    (hD' : ∀ i a, WeakPartial (extChartAt J q).target i (components X q a) (D' i a))
    (hLie : ∀ i j, ∀ᵐ y ∂volume.restrict (interior (extChartAt J q).target),
      tensorCoeff k' q i j y = ∑ a,
        (components X q a y * partialD a (fun z => coeff g' q z i j) y +
          coeff g' q y a j * D' i a y + coeff g' q y i a * D' j a y))
    (i j : Fin n) :
    (∀ᵐ y ∂(volume.restrict (interior S)), tensorCoeff k p i j y = ∑ a,
      (components (pullVectorField c X) p a y * partialD a (fun z => coeff g p z i j) y +
        coeff g p y a j * D i a y + coeff g p y i a * D j a y)) := by
  let U : Opens En := ⟨interior S, isOpen_interior⟩
  let V : Opens En := ⟨interior (extChartAt J q).target, isOpen_interior⟩
  let W := components (pullVectorField c X) p
  let W' := components X q
  have hpush (y : En) (hy : y ∈ (U : Set En)) :
      fderiv ℝ F y (WithLp.toLp 2 (fun a => W a y)) =
        WithLp.toLp 2 (fun a => W' a (F y)) := by
    have hyS := interior_subset hy
    rw [hder y hyS, hEq hyS]
    exact pullField_chart_push c X p q (hdom hyS)
  have hFInj : InjOn F S := by
    intro y hy z hz he
    rw [hEq hy, hEq hz] at he
    have hx := c.left_inv.injective ((symm_chartRep (hdom hy)).symm.trans
      ((congrArg (extChartAt J q).symm he).trans (symm_chartRep (hdom hz))))
    have hp := congrArg (extChartAt J p) hx
    rwa [(extChartAt J p).right_inv (hdom hy).1, (extChartAt J p).right_inv (hdom hz).1] at hp
  have hLie' :
      ∀ᵐ y ∂(volume.restrict (V : Set En)), ∀ i j, tensorCoeff k' q i j y = ∑ a,
        (W' a y * partialD a (fun z => coeff g' q z i j) y +
          coeff g' q y a j * D' i a y + coeff g' q y i a * D' j a y) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hLie i)
  have hLieF := ae_restrict_comp_of_differentiableOn volume U.isOpen
    ((hF.differentiable (by simp)).differentiableOn) (hFInj.mono interior_subset)
    (fun y hy => hdet y (interior_subset hy)) hmap hLie'
  have hweak a := vectorJet_cap_ae (U := U) (V := V) hF
    (fun y hy => hdet y (interior_subset hy)) hmap (fun i a => (hD i a).2)
    (fun i a => (hD' i a).2) hpush a
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet, hLieF, hweak i, hweak j] with y hy hL hi hj
  have hy' : y ∈ interior (extChartAt J p).target :=
    interior_mono (fun z hz => (hdom hz).1) hy
  have hyS := interior_subset hy
  let A := fderiv ℝ F y
  let H := fderiv ℝ (fderiv ℝ F) y
  let Y : En := WithLp.toLp 2 (fun a => W a y)
  let Y' : En := WithLp.toLp 2 (fun a => W' a (F y))
  let Q := vectorJet (fun j a => D j a y)
  let Q' := vectorJet (fun j a => D' j a (F y))
  have hCoeff (u v : En) := chartMetric_cap c hg p q (hdom hyS) u v
  have hMetric (u v : En) : chartMetric g p y u v = chartMetric g' q (F y) (A u) (A v) := by
    simpa only [A, hder y hyS, hEq hyS] using hCoeff u v
  have hDiff := chartMetric_cap_fderiv c hg p q U.isOpen (interior_subset.trans hdom)
    hF (hEq.mono interior_subset) (fun y hy => hder y (interior_subset hy)) hmap hy
    Y (axis i) (axis j)
  have hSym (u v : En) : H u v = H v u :=
    (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have hNat := lie_pullback_at A H (chartMetric g p y) (chartMetric g' q (F y))
    (fderiv ℝ (chartMetric g p) y) (fderiv ℝ (chartMetric g' q) (F y))
    Q Q' Y (axis i) (axis j) hMetric hDiff hi hj hSym
  have hL' (u v : En) : chartBilinear (tensorCoeff k' q · · (F y)) u v =
      chartLieJet g' q (F y) Y' Q' u v := by
    refine chartBilinear_eq_of_axes _ _ (fun i j => ?_) u v
    rw [chartBilinear_axis, chartLieJet_axis g' q (hmap hy)]
    exact hL i j
  calc
    tensorCoeff k p i j y = chartBilinear (tensorCoeff k p · · y) (axis i) (axis j) :=
      (chartBilinear_axis (fun a b => tensorCoeff k p a b y) i j).symm
    _ = chartBilinear (tensorCoeff k' q · · (F y)) (A (axis i)) (A (axis j)) := by
      simpa only [A, hder y hyS, hEq hyS] using chartBilinear_cap c hk.1 p q (hdom hyS) (axis i) (axis j)
    _ = chartLieJet g' q (F y) Y' Q' (A (axis i)) (A (axis j)) := hL' _ _
    _ = chartLieJet g p y Y Q (axis i) (axis j) := by
      have hY : A Y = Y' := hpush y hy
      rw [chartLieJet_apply, chartLieJet_apply, ← hY]
      exact hNat.symm
    _ = _ := chartLieJet_axis g p hy' _ _ _ _

end LocalCalderon.Global.Cap
