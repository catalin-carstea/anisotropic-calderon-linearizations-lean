module

public import Proof.LocalCalderon.GlobalT13Chart
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! # T13: weak first derivatives in pulled-back coordinates -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
local notation "En" => LocalCalderon.E n

/-- Entry of the inverse differential from the (b)-th target axis to the (a)-th source axis. -/
def inverseJacobianEntry (F : En → En) (a b : Fin n) (y : En) : ℝ :=
  (ContinuousLinearMap.inverse (fderiv ℝ F y) (axis b)) a

omit [NeZero n] in
private theorem inverseJacobianEntry_contDiffOn {F : En → En} (hF : ContDiff ℝ ∞ F)
    (a b : Fin n) :
    ContDiffOn ℝ ∞ (inverseJacobianEntry F a b) {y | (fderiv ℝ F y).det ≠ 0} := by
  intro y hy
  have hu := (LinearMap.isUnit_iff_isUnit_det (fderiv ℝ F y).toLinearMap).2
    (isUnit_iff_ne_zero.mpr hy)
  have hv := (Module.End.isUnit_iff _).mp hu
  let equiv := ContinuousLinearEquiv.ofBijective (fderiv ℝ F y)
    (LinearMap.ker_eq_bot.mpr hv.1) (LinearMap.range_eq_top.mpr hv.2)
  have hinv := ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse (n := ∞)
    (show (fderiv ℝ F y).IsInvertible from ⟨equiv, rfl⟩)
  have hcomp : ContDiffAt ℝ ∞ (fun z => ContinuousLinearMap.inverse (fderiv ℝ F z)) y :=
    hinv.comp y (hF.fderiv_right (m := ∞) (by simp)).contDiffAt
  have haxis : ContDiffAt ℝ ∞ (fun z => ContinuousLinearMap.inverse (fderiv ℝ F z) (axis b)) y :=
    hcomp.clm_apply contDiffAt_const
  exact ((EuclideanSpace.proj a : En →L[ℝ] ℝ).contDiff.comp_contDiffAt y haxis).contDiffWithinAt

/-- The weak first jet after composing with the chart change and multiplying by its inverse
differential. -/
theorem pullField_weakPartial_piece {S T : Set En} {F : En → En}
    (hF : ContDiff ℝ ∞ F) (hdet : ∀ y ∈ S, (fderiv ℝ F y).det ≠ 0)
    (hmap : MapsTo F S T) (hinterior : MapsTo F (interior S) (interior T))
    {V : Fin n → En → ℝ} {D : Fin n → Fin n → En → ℝ}
    (hV : ∀ a, LocalL2 T (V a)) (hD : ∀ i a, WeakPartial T i (V a) (D i a)) :
    let B := inverseJacobianEntry F
    let W := fun a y => ∑ b, B a b y * V b (F y)
    let DW := fun i a y => ∑ b,
      (B a b y * (∑ j, (fderiv ℝ F y (axis i) j) * D j b (F y)) +
        fderiv ℝ (B a b) y (axis i) * V b (F y))
    (∀ a, LocalL2 S (W a)) ∧ ∀ i a, WeakPartial S i (W a) (DW i a) := by
  dsimp only
  let B := inverseJacobianEntry F
  let U : Opens En := ⟨interior S, isOpen_interior⟩
  let O : Set En := {y | (fderiv ℝ F y).det ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun (ContinuousLinearMap.continuous_det.comp
    (hF.continuous_fderiv (by simp))) continuous_const
  have hB (a b : Fin n) : ContDiffOn ℝ ∞ (B a b) O := inverseJacobianEntry_contDiffOn hF a b
  have hB₁ (a b : Fin n) := (hB a b).continuousOn.mono hdet
  have hBd (a b i : Fin n) :
      ContinuousOn (fun y => fderiv ℝ (B a b) y (axis i)) S :=
    (((hB a b).fderiv_of_isOpen (m := ∞) hO (by simp)).clm_apply contDiffOn_const).continuousOn.mono hdet
  have hV' (a : Fin n) := localL2_comp_real (hV a) hF hdet hmap
  have hD' (i a : Fin n) := localL2_comp_real (hD i a).1 hF hdet hmap
  refine ⟨fun a => LocalL2.sum _ (fun b _ => LocalL2.smul_continuousOn (hB₁ a b) (hV' b)),
    fun i a => ⟨?_, ?_⟩⟩
  · refine LocalL2.sum _ fun b _ => LocalL2.add ?_ ?_
    · refine LocalL2.smul_continuousOn (hB₁ a b) (LocalL2.sum _ fun j _ => ?_)
      have hc : Continuous (fun y => fderiv ℝ F y (axis i) j) :=
        (EuclideanSpace.proj j : En →L[ℝ] ℝ).continuous.comp
          ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
      exact LocalL2.smul_continuousOn hc.continuousOn (hD' j b)
    · exact LocalL2.smul_continuousOn (hBd a b i) (hV' b)
  · have hchain (b : Fin n) := hasWeakLineDerivOn_comp_axes_real (U := U)
      (fun j => (hD j b).2) hF (fun y hy => hdet y (interior_subset hy)) hinterior i
    exact TauCeti.HasWeakLineDerivOn.sum Finset.univ fun b _ =>
      (hchain b).contDiffOn_smul ((hB a b).mono (interior_subset.trans hdet))


section CapChart
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace J

/-- The Euclidean weak jet of the actual pulled-back field in an incident cap chart. -/
theorem pullField_weak_chart_piece {Γ : Set M} (c : Cap n Γ)
    (X : ∀ x : M, T x) (p q : M) {S : Set En} (hS : RelOpen S)
    (hdom : S ⊆ chartRepDom (n := n) c.emb q p) {F : En → En}
    (hF : ContDiff ℝ ∞ F) (hEq : EqOn F (chartRep (n := n) c.emb q p) S)
    (hder : ∀ y ∈ S, fderiv ℝ F y =
      fderivWithin ℝ (chartRep (n := n) c.emb q p) (range J) y)
    (hdet : ∀ y ∈ S, (fderiv ℝ F y).det ≠ 0)
    (hinterior : MapsTo F (interior S) (interior (extChartAt J q).target))
    (D : Fin n → Fin n → En → ℝ)
    (hV : ∀ a, LocalL2 (extChartAt J q).target (components X q a))
    (hD : ∀ i a, WeakPartial (extChartAt J q).target i (components X q a) (D i a)) :
    let B := inverseJacobianEntry F
    let DW := fun i a y => ∑ b,
      (B a b y * (∑ j, (fderiv ℝ F y (axis i) j) * D j b (F y)) +
        fderiv ℝ (B a b) y (axis i) * components X q b (F y))
    (∀ a, LocalL2 S (components (pullVectorField c X) p a)) ∧
      ∀ i a, WeakPartial S i (components (pullVectorField c X) p a) (DW i a) := by
  dsimp only
  let B := inverseJacobianEntry F
  let W := fun a y => ∑ b, B a b y * components X q b (F y)
  have hmap : MapsTo F S (extChartAt J q).target := fun y hy => by
    rw [hEq hy]
    exact mapsTo_chartRep c.emb q p (hdom hy)
  have hval (a : Fin n) : EqOn (W a) (components (pullVectorField c X) p a) S := by
    intro y hy
    dsimp [W, B, inverseJacobianEntry]
    rw [hEq hy, hder y hy]
    exact (pullField_chart_value c X p q (hdom hy) a).symm
  obtain ⟨hW, hDW⟩ := pullField_weakPartial_piece hF hdet hmap hinterior hV hD
  exact ⟨fun a => localL2_congr (hW a) (hval a),
    fun i a => weakPartial_congr hS (hval a) (fun _ _ => rfl) (hDW i a)⟩

end CapChart

end LocalCalderon.Global.Cap
