module

public import Proof.LocalCalderon.GlobalT13VectorJet
public import Proof.LocalCalderon.Geometry
import Proof.LocalCalderon.GlobalPatchG3Weak
import Proof.LocalCalderon.GlobalT13LieAlgebra
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

@[expose] public section
noncomputable section

namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

open Cap (vectorJet vectorJet_apply vectorJet_axis clm_exp)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 1000 in
/-- The composed vector's weak derivative has both the Jacobian derivative and the derivative
of the original field. Equate this product rule with the weak chain rule in the other chart. -/
theorem weak_vectorJet_change_chart_ae {U V : Opens (E n)} {F : E n → E n} (hF : ContDiffOn ℝ ∞ F U)
    (hdet : ∀ y ∈ (U : Set (E n)), (fderiv ℝ F y).det ≠ 0) (hmap : MapsTo F U V)
    {X X' : Fin n → E n → ℝ} {D D' : Fin n → Fin n → E n → ℝ}
    (hD : ∀ i a, TauCeti.HasWeakLineDerivOn volume U (X a) (D i a) (axis i))
    (hD' : ∀ i a, TauCeti.HasWeakLineDerivOn volume V (X' a) (D' i a) (axis i))
    (hX : ∀ᵐ y ∂volume.restrict (U : Set (E n)),
      fderiv ℝ F y (WithLp.toLp 2 (fun a => X a y)) = WithLp.toLp 2 (fun a => X' a (F y)))
    (i : Fin n) :
    (∀ᵐ y ∂(volume.restrict (U : Set (E n))),
      vectorJet (fun j a => D' j a (F y)) (fderiv ℝ F y (axis i)) =
        fderiv ℝ F y (vectorJet (fun j a => D j a y) (axis i)) +
          fderiv ℝ (fderiv ℝ F) y (axis i) (WithLp.toLp 2 (fun a => X a y))) := by
  let A := fderiv ℝ F
  let C := fun a b y => A y (axis b) a
  have hchain (a : Fin n) : TauCeti.HasWeakLineDerivOn volume U
      (fun y => X' a (F y)) (fun y => ∑ j, A y (axis i) j * D' j a (F y)) (axis i) := by
    have hz (j : Fin n) := (hD' j a).clm_comp Complex.ofRealCLM
    have h := (GP.hasWeakLineDerivOn_comp_axes_on hz hF hdet hmap i).clm_comp Complex.reCLM
    simpa [A, Complex.re_sum, Complex.real_smul, Complex.mul_re] using h
  have hcoef (a b : Fin n) : ContDiffOn ℝ ∞ (C a b) U :=
    (EuclideanSpace.proj a : E n →L[ℝ] ℝ).contDiff.comp_contDiffOn
      ((hF.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).clm_apply contDiffOn_const)
  have hprod (a : Fin n) : TauCeti.HasWeakLineDerivOn volume U
      (fun y => ∑ b, C a b y * X b y)
      (fun y => ∑ b, (C a b y * D i b y + fderiv ℝ (C a b) y (axis i) * X b y))
      (axis i) := by
    exact TauCeti.HasWeakLineDerivOn.sum Finset.univ fun b _ => (hD i b).contDiffOn_smul (hcoef a b)
  have hvalue (a : Fin n) :
      (fun y => ∑ b, C a b y * X b y) =ᵐ[volume.restrict (U : Set (E n))] fun y => X' a (F y) := by
    filter_upwards [hX] with y hy
    have h := clm_exp ((EuclideanSpace.proj a : E n →L[ℝ] ℝ).comp (A y))
      (WithLp.toLp 2 (fun b => X b y))
    change A y (WithLp.toLp 2 (fun b => X b y)) a = ∑ b, X b y * C a b y at h
    rw [hy] at h
    simpa only [mul_comm] using h.symm
  have huniq (a : Fin n) : ∀ᵐ y ∂volume.restrict (U : Set (E n)),
      (∑ j, (A y (axis i) j) * D' j a (F y)) =
        ∑ b, (C a b y * D i b y + fderiv ℝ (C a b) y (axis i) * X b y) :=
    (hchain a).ae_eq ((hprod a).congr_ae (hvalue a))
  filter_upwards [ae_all_iff.mpr huniq, ae_restrict_mem U.isOpen.measurableSet] with y hy hyU
  apply WithLp.ofLp_injective
  funext a
  change vectorJet (fun j a => D' j a (F y)) (A y (axis i)) a =
    A y (vectorJet (fun j a => D j a y) (axis i)) a +
      fderiv ℝ A y (axis i) (WithLp.toLp 2 (fun a => X a y)) a
  rw [vectorJet_apply, hy a]
  have h1 := clm_exp ((EuclideanSpace.proj a : E n →L[ℝ] ℝ).comp (A y))
    (vectorJet (fun j a => D j a y) (axis i))
  have h2 := clm_exp ((EuclideanSpace.proj a : E n →L[ℝ] ℝ).comp (fderiv ℝ A y (axis i)))
    (WithLp.toLp 2 (fun a => X a y))
  change A y (vectorJet (fun j a => D j a y) (axis i)) a =
    ∑ b, vectorJet (fun j a => D j a y) (axis i) b * C a b y at h1
  change fderiv ℝ A y (axis i) (WithLp.toLp 2 (fun a => X a y)) a =
    ∑ b, X b y * fderiv ℝ A y (axis i) (axis b) a at h2
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hA := ((hF.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).contDiffAt
      (U.isOpen.mem_nhds hyU)).differentiableAt (by simp)
  have hd := ((EuclideanSpace.proj a : E n →L[ℝ] ℝ).hasFDerivAt.comp y
    (hA.hasFDerivAt.clm_apply (hasFDerivAt_const (axis b) y))).fderiv
  have he : fderiv ℝ (C a b) y (axis i) = fderiv ℝ A y (axis i) (axis b) a :=
    (congrArg (fun L : E n →L[ℝ] ℝ => L (axis i)) hd).trans (by simp [A])
  rw [vectorJet_axis, he]
  ring

omit [NeZero n] in
/-- Differentiation of the metric transformation in open Euclidean charts. -/
theorem metric_change_chart_fderiv
    {U V : Opens (E n)} {F : E n → E n}
    (hF : ContDiffOn ℝ ∞ F U) (hmap : MapsTo F U V)
    {g g' : E n → E n →L[ℝ] E n →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (hg' : ContDiffOn ℝ ∞ g' V)
    (hmetric : ∀ y ∈ (U : Set (E n)), ∀ u v,
      g y u v = g' (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    {y : E n} (hy : y ∈ U) (w u v : E n) :
    let A := fderiv ℝ F y
    let H := fderiv ℝ (fderiv ℝ F) y
    fderiv ℝ g y w u v =
      fderiv ℝ g' (F y) (A w) (A u) (A v) +
        g' (F y) (H w u) (A v) +
        g' (F y) (A u) (H w v) := by
  have hG := (hg.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hG' := (hg'.contDiffAt (V.isOpen.mem_nhds (hmap hy))).differentiableAt (by simp)
  have hA := ((hF.fderiv_of_isOpen (m := ∞) U.isOpen (by simp)).contDiffAt
    (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hF' := (hF.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hd₁ := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const u y)).clm_apply
    (hasFDerivAt_const v y)
  have hd₂ := ((hG'.hasFDerivAt.comp y hF'.hasFDerivAt).clm_apply
    (hA.hasFDerivAt.clm_apply (hasFDerivAt_const u y))).clm_apply
      (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v y))
  have he : (fun z => g z u v) =ᶠ[𝓝 y]
      fun z => g' (F z) (fderiv ℝ F z u) (fderiv ℝ F z v) := by
    filter_upwards [U.isOpen.mem_nhds hy] with z hz
    exact hmetric z hz u v
  have h := congrArg (fun L => L w) (hd₁.unique (hd₂.congr_of_eventuallyEq he))
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, _root_.zero_apply,
    ContinuousLinearMap.flip_apply, Function.comp_apply, map_zero, zero_add] at h
  exact h.trans (by ring)

/-- Weak Lie expression from a vector and its weak derivative read in Euclidean coordinates. -/
def weakChartLie (g : E n → E n →L[ℝ] E n →L[ℝ] ℝ) (y Y : E n)
    (Q : E n →L[ℝ] E n) : E n →L[ℝ] E n →L[ℝ] ℝ :=
  fderiv ℝ g y Y +
    ContinuousLinearMap.bilinearComp (g y) Q (ContinuousLinearMap.id ℝ (E n)) +
    ContinuousLinearMap.bilinearComp (g y) (ContinuousLinearMap.id ℝ (E n)) Q

set_option backward.isDefEq.respectTransparency false in
/-- Axis readings of the Euclidean weak Lie expression. -/
theorem weakChartLie_axis {g : E n → E n →L[ℝ] E n →L[ℝ] ℝ} {y : E n}
    (hg : DifferentiableAt ℝ g y) (X : Fin n → ℝ) (D : Fin n → Fin n → ℝ) (i j : Fin n) :
    weakChartLie g y (WithLp.toLp 2 X) (vectorJet D) (axis i) (axis j) =
      ∑ a, (X a * fderiv ℝ (fun z => g z (axis i) (axis j)) y (axis a) +
        g y (axis a) (axis j) * D i a + g y (axis i) (axis a) * D j a) := by
  let G := g y
  have h₀ := clm_exp (((ContinuousLinearMap.apply ℝ ℝ (axis j)).comp
    (ContinuousLinearMap.apply ℝ (E n →L[ℝ] ℝ) (axis i))).comp
      (fderiv ℝ g y)) (WithLp.toLp 2 X)
  change fderiv ℝ g y (WithLp.toLp 2 X) (axis i) (axis j) =
    ∑ a, X a * fderiv ℝ g y (axis a) (axis i) (axis j) at h₀
  have h₁ := clm_exp (G.flip (axis j)) (vectorJet D (axis i))
  have h₂ := clm_exp (G (axis i)) (vectorJet D (axis j))
  simp only [ContinuousLinearMap.flip_apply, vectorJet_axis] at h₁ h₂
  change fderiv ℝ g y (WithLp.toLp 2 X) (axis i) (axis j) + G (vectorJet D (axis i)) (axis j) + G (axis i) (vectorJet D (axis j)) = _
  rw [h₀, h₁, h₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := ((hg.hasFDerivAt.clm_apply (hasFDerivAt_const (axis i) y)).clm_apply
    (hasFDerivAt_const (axis j) y)).fderiv
  have he : fderiv ℝ (fun z => g z (axis i) (axis j)) y (axis a) =
      fderiv ℝ g y (axis a) (axis i) (axis j) := by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] using
      congrArg (fun L : E n →L[ℝ] ℝ => L (axis a)) h
  rw [he]
  simp only [G]
  ring

/-- Weak naturality of the Lie expression on a pair of open Euclidean charts.
The vector fields are allowed to agree through the chart change only almost everywhere. -/
theorem weakChartLie_change_chart_ae
    {U V : Opens (E n)} {F : E n → E n}
    (hF : ContDiffOn ℝ ∞ F U)
    (hdet : ∀ y ∈ (U : Set (E n)), (fderiv ℝ F y).det ≠ 0) (hmap : MapsTo F U V)
    {g g' : E n → E n →L[ℝ] E n →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ ∞ g U) (hg' : ContDiffOn ℝ ∞ g' V)
    (hmetric : ∀ y ∈ (U : Set (E n)), ∀ u v,
      g y u v = g' (F y) (fderiv ℝ F y u) (fderiv ℝ F y v))
    {X X' : Fin n → E n → ℝ} {D D' : Fin n → Fin n → E n → ℝ}
    (hD : ∀ i a, TauCeti.HasWeakLineDerivOn volume U (X a) (D i a) (axis i))
    (hD' : ∀ i a, TauCeti.HasWeakLineDerivOn volume V (X' a) (D' i a) (axis i))
    (hX : ∀ᵐ y ∂volume.restrict (U : Set (E n)),
      fderiv ℝ F y (WithLp.toLp 2 (fun a => X a y)) = WithLp.toLp 2 (fun a => X' a (F y))) :
    ∀ᵐ y ∂volume.restrict (U : Set (E n)), ∀ u v,
      weakChartLie g y (WithLp.toLp 2 (fun a => X a y)) (vectorJet (fun i a => D i a y)) u v =
      weakChartLie g' (F y) (WithLp.toLp 2 (fun a => X' a (F y))) (vectorJet (fun i a => D' i a (F y)))
        (fderiv ℝ F y u) (fderiv ℝ F y v) := by
  have hj := ae_all_iff.2 (weak_vectorJet_change_chart_ae hF hdet hmap hD hD' hX)
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet, hX, hj] with y hy hXy hjy
  let A := fderiv ℝ F y
  let H := fderiv ℝ (fderiv ℝ F) y
  let Y : E n := WithLp.toLp 2 (fun a => X a y)
  let Y' : E n := WithLp.toLp 2 (fun a => X' a (F y))
  let Q := vectorJet (fun i a => D i a y)
  let Q' := vectorJet (fun i a => D' i a (F y))
  have hjet (u : E n) : Q' (A u) = A (Q u) + H u Y := by
    have he : Q'.comp A = A.comp Q + (ContinuousLinearMap.apply ℝ (E n) Y).comp H := by
      apply ContinuousLinearMap.ext
      intro u
      have haxis : ∀ i : Fin n, (Q'.comp A) (axis i) =
          (A.comp Q + (ContinuousLinearMap.apply ℝ (E n) Y).comp H) (axis i) := hjy
      rw [show u = ∑ i, u i • axis i from by ext i; simp [axis, Pi.single_apply], map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [map_smul, haxis i]
    exact DFunLike.congr_fun he u
  have hsym : ∀ u v, H u v = H v u :=
    ((hF.contDiffAt (U.isOpen.mem_nhds hy)).isSymmSndFDerivAt (by simp)).eq
  intro u v
  have h := Cap.lie_pullback_at A H (g y) (g' (F y)) (fderiv ℝ g y) (fderiv ℝ g' (F y))
    Q Q' Y u v (hmetric y hy) (metric_change_chart_fderiv hF hmap hg hg' hmetric hy Y u v)
      (hjet u) (hjet v) hsym
  change _ = weakChartLie g' (F y) Y' Q' (A u) (A v)
  have hY : A Y = Y' := hXy
  rw [← hY]
  exact h

end LocalCalderon.Global
