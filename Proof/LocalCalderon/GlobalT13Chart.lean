module

public import Proof.LocalCalderon.GlobalCapTensorL2
public import Proof.LocalCalderon.GlobalCapExt
public import Proof.LocalCalderon.TransportChain
import Mathlib
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

/-! # T13: local coordinates of the cap pullback -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace J

/-- Pull a vector field back by the inverse of the pointwise differential of the cap embedding. -/
def pullVectorField {Γ : Set M} (c : Cap n Γ) (X : ∀ x : M, T x) (x : M) : T x :=
  dinvAt c x (X (c.emb x))

theorem push_pullField {Γ : Set M} (c : Cap n Γ) (X : ∀ x : M, T x) (x : M) :
    mfderiv J J c.emb x (pullVectorField c X x) = X (c.emb x) := by
  have hinj := mfderiv_emb_injective c x
  have hs : Function.Surjective (mfderiv J J c.emb x) :=
    LinearMap.surjective_of_injective
      (f := (mfderiv J J c.emb x : LocalCalderon.E n →L[ℝ] LocalCalderon.E n).toLinearMap) hinj
  obtain ⟨v, hv⟩ := hs (X (c.emb x))
  have he : (X (c.emb x) : LocalCalderon.E n) = mfderiv J J c.emb x v := hv.symm
  have hp : (pullVectorField c X x : LocalCalderon.E n) = v :=
    (congrArg (dinvAt c x) he).trans (dinvAt_apply c x v)
  exact (congrArg (mfderiv J J c.emb x) hp).trans hv

/-- Local smooth extension of the actual cap chart change, with its derivative and interior
mapping property. The chart image of a point on the seam can lie in the enlarged interior. -/
theorem exists_pullField_chart {Γ : Set M} (c : Cap n Γ) (p : M)
    {y₀ : LocalCalderon.E n} (hy₀ : y₀ ∈ (extChartAt J p).target) :
    let q := c.emb ((extChartAt J p).symm y₀)
    ∃ (F : LocalCalderon.E n → LocalCalderon.E n) (r : ℝ), 0 < r ∧ ContDiff ℝ ∞ F ∧
      let B := ball y₀ r ∩ range J
      B ⊆ chartRepDom (n := n) c.emb q p ∧
      EqOn F (chartRep (n := n) c.emb q p) B ∧
      (∀ y ∈ B, fderiv ℝ F y = fderivWithin ℝ (chartRep (n := n) c.emb q p) (range J) y) ∧
      (∀ y ∈ B, (fderiv ℝ F y).det ≠ 0) ∧
      MapsTo F (interior B) (interior (extChartAt J q).target) := by
  let e := extChartAt J p
  let q := c.emb (e.symm y₀)
  let e' := extChartAt J q
  let S := chartRepDom (n := n) c.emb q p
  let τ := chartRep (n := n) c.emb q p
  have hS := chartRepDom_relOpen (n := n) c.smooth.continuous q p
  have hyS : y₀ ∈ S := ⟨hy₀, mem_extChartAt_source q⟩
  obtain ⟨O, hO, hSO⟩ := hS
  change S = O ∩ range J at hSO
  have hτ := contDiffOn_chartRep (n := n) c.smooth q p
  change ContDiffOn ℝ ∞ τ S at hτ
  rw [hSO] at hτ
  obtain ⟨F, r, hr, hrO, hF, hFτ⟩ :=
    exists_contDiff_extension_halfSpace hτ (hO.mem_nhds (hSO ▸ hyS).1)
  let B := ball y₀ r ∩ range J
  have hBS : B ⊆ S := hSO ▸ inter_subset_inter_left _ hrO
  have hd (y : LocalCalderon.E n) (hy : y ∈ B) :
      fderiv ℝ F y = fderivWithin ℝ τ (range J) y := by
    have hef : F =ᶠ[𝓝[range J] y] τ := by
      filter_upwards [inter_mem_nhdsWithin (range J) (isOpen_ball.mem_nhds hy.1)] with z hz
      exact hFτ ⟨hz.2, hz.1⟩
    rw [← (hF.differentiable (by simp) y).fderivWithin ((J).uniqueDiffOn y hy.2)]
    exact hef.fderivWithin_eq (hFτ hy)
  have hdet (y : LocalCalderon.E n) (hy : y ∈ B) : (fderiv ℝ F y).det ≠ 0 := by
    rw [hd y hy]
    have h := (isUnit_chartRep_deriv c q p (hBS hy)).map
      ContinuousLinearMap.toLinearMapRingHom
    rw [LinearMap.isUnit_iff_isUnit_det] at h
    exact isUnit_iff_ne_zero.mp h
  refine ⟨F, r, hr, hF, hBS, hFτ, hd, hdet, fun y hy => ?_⟩
  have hyB := interior_subset hy
  have hypos : 0 < y 0 := by
    change y ∈ interior (ball y₀ r ∩ range J) at hy
    rw [interior_inter_range isOpen_ball] at hy
    exact hy.2
  have hsrc := e.map_target (hBS hyB).1
  have hyI : e.symm y ∈ (J).interior M := by
    apply (isInteriorPoint_iff_chart p hsrc).2
    change 0 < e (e.symm y) 0
    rwa [e.right_inv (hBS hyB).1]
  have hyI' : c.emb (e.symm y) ∈ (J).interior M := by
    have h := mem_image_of_mem c.emb hyI
    rw [c.range_interior] at h
    exact h.1
  rw [hFτ hyB]
  change e' (c.emb (e.symm y)) ∈ interior e'.target
  obtain ⟨V, hV, hTV⟩ := chartTarget_relOpen (n := n) q
  rw [hTV, interior_inter_range hV]
  exact ⟨(hTV ▸ e'.map_source (hBS hyB).2).1,
    (isInteriorPoint_iff_chart q (hBS hyB).2).1 hyI'⟩

/-- The differential in the original chart sends the pulled-back field components to the
components in the enlarged chart. -/
theorem pullField_chart_push {Γ : Set M} (c : Cap n Γ) (X : ∀ x : M, T x)
    (p q : M) {y : LocalCalderon.E n} (hy : y ∈ chartRepDom (n := n) c.emb q p) :
    let F := chartRep (n := n) c.emb q p
    let A := fderivWithin ℝ F (range J) y
    A (WithLp.toLp 2 (fun a => components (pullVectorField c X) p a y)) =
      WithLp.toLp 2 (fun a => components X q a (F y)) := by
  let e := extChartAt J p
  let e' := extChartAt J q
  let z := chartRep (n := n) c.emb q p y
  let A := fderivWithin ℝ (chartRep (n := n) c.emb q p) (range J) y
  let V : LocalCalderon.E n := mfderiv J 𝓘(ℝ, LocalCalderon.E n) e (e.symm y)
    (pullVectorField c X (e.symm y))
  let W : LocalCalderon.E n := mfderiv J 𝓘(ℝ, LocalCalderon.E n) e' (e'.symm z) (X (e'.symm z))
  have hV : (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J e.symm (range J) y V :
      LocalCalderon.E n) = pullVectorField c X (e.symm y) :=
    congrArg (fun L => L (pullVectorField c X (e.symm y)))
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := J) (x := p) hy.1)
  have hW : (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J e'.symm (range J) z W :
      LocalCalderon.E n) = X (e'.symm z) :=
    congrArg (fun L => L (X (e'.symm z)))
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := J) (x := q)
        (mapsTo_chartRep c.emb q p hy))
  have hpoint : e'.symm z = c.emb (e.symm y) := symm_chartRep hy
  have hA : A V = W := by
    have h := frame_op c.smooth q p hy V
    change _ = (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J e'.symm (range J) z (A V) :
      LocalCalderon.E n) at h
    have hpush : (mfderiv J J c.emb (e.symm y)
        (mfderivWithin 𝓘(ℝ, LocalCalderon.E n) J e.symm (range J) y V) :
        LocalCalderon.E n) = X (c.emb (e.symm y)) :=
      (congrArg (mfderiv J J c.emb (e.symm y)) hV).trans (push_pullField c X (e.symm y))
    have hX : (X (e'.symm z) : LocalCalderon.E n) = X (c.emb (e.symm y)) :=
      congrArg (fun x => (X x : LocalCalderon.E n)) hpoint
    apply (isInvertible_mfderivWithin_extChartAt_symm (I := J) (x := q)
      (mapsTo_chartRep c.emb q p hy)).injective
    exact h.symm.trans (hpush.trans (hX.symm.trans hW.symm))
  exact hA

/-- In any incident chart pair the pullback components are obtained by applying the inverse
Jacobian to the composed components. -/
theorem pullField_chart_value {Γ : Set M} (c : Cap n Γ) (X : ∀ x : M, T x)
    (p q : M) {y : LocalCalderon.E n} (hy : y ∈ chartRepDom (n := n) c.emb q p)
    (a : Fin n) :
    components (pullVectorField c X) p a y =
      ∑ b, (ContinuousLinearMap.inverse
        (fderivWithin ℝ (chartRep (n := n) c.emb q p) (range J) y) (axis b)) a *
        components X q b (chartRep (n := n) c.emb q p y) := by
  let F := chartRep (n := n) c.emb q p
  let A := fderivWithin ℝ F (range J) y
  let B := ContinuousLinearMap.inverse A
  let V : LocalCalderon.E n := WithLp.toLp 2 (fun b => components (pullVectorField c X) p b y)
  let W : LocalCalderon.E n := WithLp.toLp 2 (fun b => components X q b (F y))
  have hA : A V = W := pullField_chart_push c X p q hy
  have hBA : B (A V) = V := by
    have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_chartRep_deriv c q p hy)
    let equiv := ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    exact (ContinuousLinearMap.IsInvertible.inverse_apply_eq ⟨equiv, rfl⟩).2 rfl
  change V a = ∑ b, B (axis b) a * W b
  rw [hA] at hBA
  rw [← hBA]
  simpa [mul_comm] using clm_exp ((EuclideanSpace.proj a :
    LocalCalderon.E n →L[ℝ] ℝ).comp B) W

end LocalCalderon.Global.Cap

namespace LocalCalderon
open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Topology
variable {n : ℕ} [NeZero n]

/-- Real-valued weak chain rule in the same axes as the complex transport rule. -/
theorem hasWeakLineDerivOn_comp_axes_real
    {V U : Opens (E n)} {f : E n → ℝ} {Df : Fin n → E n → ℝ}
    (hDf : ∀ k, TauCeti.HasWeakLineDerivOn volume V f (Df k) (axis k)) {F : E n → E n}
    (hF : ContDiff ℝ ∞ F) (hdet : ∀ y ∈ (U : Set (E n)), (fderiv ℝ F y).det ≠ 0)
    (hmap : MapsTo F U V) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume U (fun y => f (F y))
      (fun y => ∑ k, (fderiv ℝ F y (axis i) k) * Df k (F y)) (axis i) := by
  have hcomplex k := (hDf k).clm_comp Complex.ofRealCLM
  have h := (hasWeakLineDerivOn_comp_axes hcomplex hF hdet hmap i).clm_comp Complex.reCLM
  simpa [Complex.smul_re, smul_eq_mul] using h

omit [NeZero n] in
/-- Real-valued `LocalL2` is preserved by a smooth nonsingular coordinate change. -/
theorem localL2_comp_real {T S : Set (E n)} {f : E n → ℝ} (hf : LocalL2 T f) {F : E n → E n}
    (hF : ContDiff ℝ ∞ F) (hdet : ∀ y ∈ S, (fderiv ℝ F y).det ≠ 0)
    (hmap : MapsTo F S T) : LocalL2 S (fun y => f (F y)) := by
  intro K hKS hK
  have hFK := hK.image hF.continuous
  exact (hf _ (hmap.mono_left hKS).image_subset hFK).comp_restrict_of_isCompact
    isOpen_univ (hF.contDiffOn.of_le (by simp)) (fun y hy => hdet y (hKS hy)) hK (subset_univ _)

end LocalCalderon
