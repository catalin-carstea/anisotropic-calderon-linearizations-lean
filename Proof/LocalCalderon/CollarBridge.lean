module
public import Proof.LocalCalderon.CollarDefs
import Mathlib
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.OpensModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.ModelSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic

/-! # Bridges between the coordinate vocabulary and Tau Ceti (collar-dist, §1 of the collar design) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace BG
open Bornology
section Coercive
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω}

private theorem trivializationAt_symm_vectorSpace (x y : F) (v : F) :
    (trivializationAt F (TangentSpace 𝓘(ℝ, F) : F → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, F) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, F)) (by simp)

-- Adapted from environment/TauCeti-v2/TauCeti/Geometry/Manifold/Riemannian/Coercive.lean (Tau Ceti 38eb8b2)
def coerciveRiemannianMetric (g : F → F →L[ℝ] F →L[ℝ] ℝ) (hg : ContDiff ℝ n g)
    (symm : ∀ x v w, g x v w = g x w v) (coercive : ∀ x, ∃ C > (0:ℝ), ∀ v, C * ‖v‖ ^ 2 ≤ g x v v) :
    ContMDiffRiemannianMetric 𝓘(ℝ, F) n F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) where
  inner x :=
    let e := tangentSpaceCastModel 𝓘(ℝ, F) x
    e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (g x)
  symm x v w := by
    simpa [ContinuousLinearEquiv.arrowCongr_apply] using symm x _ _
  pos x v hv := by
    obtain ⟨C, hC, h⟩ := coercive x
    have h1 : 0 < ‖tangentSpaceCastModel 𝓘(ℝ, F) x v‖ := by
      simpa using hv
    have := h (tangentSpaceCastModel 𝓘(ℝ, F) x v)
    simp only [ContinuousLinearEquiv.arrowCongr_apply]
    simpa using lt_of_lt_of_le (by positivity) this
  isVonNBounded x := by
    obtain ⟨C, hC, h⟩ := coercive x
    let e := tangentSpaceCastModel 𝓘(ℝ, F) x
    refine ((NormedSpace.isVonNBounded_ball ℝ F √(1 / C)).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    replace hv : g x (e v) (e v) < 1 := by
      simpa [ContinuousLinearEquiv.arrowCongr_apply, e] using hv
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hC]
    linarith [h (e v), sq ‖e v‖]
  contMDiff := by
    intro x
    rw [contMDiffAt_section_iff]
    convert hg.contMDiff.contMDiffAt (x := x) using 1
    ext y v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      trivializationAt_symm_vectorSpace, ContinuousLinearEquiv.arrowCongr_apply]

@[simp]
theorem coerciveRiemannianMetric_inner (g : F → F →L[ℝ] F →L[ℝ] ℝ) (hg : ContDiff ℝ n g)
    (symm : ∀ x v w, g x v w = g x w v) (coercive : ∀ x, ∃ C > (0:ℝ), ∀ v, C * ‖v‖ ^ 2 ≤ g x v v) (x : F)
    (v w : TangentSpace 𝓘(ℝ, F) x) :
    (coerciveRiemannianMetric g hg symm coercive).inner x v w =
      g x (tangentSpaceCastModel 𝓘(ℝ, F) x v) (tangentSpaceCastModel 𝓘(ℝ, F) x w) :=
  (rfl)
end Coercive

/-- quadratic form of a matrix on `E n` -/
def qf (M : Matrix (Fin n) (Fin n) ℝ) (v : E n) : ℝ := ∑ i, ∑ j, M i j * v i * v j

theorem qf_eq_dot (M : Matrix (Fin n) (Fin n) ℝ) (v : E n) :
    qf M v = (fun i => v i) ⬝ᵥ (M.mulVec fun i => v i) := by
  simp only [qf, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qf_pos {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) {v : E n} (hv : v ≠ 0) :
    0 < qf M v := by
  rw [qf_eq_dot]
  have := (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 (x := fun i => v i) (by
    intro h; apply hv; ext i; exact congrFun h i)
  simpa using this

theorem qf_smul (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (v : E n) :
    qf M (c • v) = c ^ 2 * qf M v := by
  simp only [qf, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qf_continuous (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (qf M) := by
  unfold qf
  have hi : ∀ i, Continuous fun v : E n => v i := fun i => (EuclideanSpace.proj i).continuous
  fun_prop

theorem qf_coercive {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ C > (0 : ℝ), ∀ v : E n, C * ‖v‖ ^ 2 ≤ qf M v := by
  by_cases hS : (Metric.sphere (0 : E n) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E n) 1).exists_isMinOn hS (qf_continuous M).continuousOn
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hupos : 0 < qf M u := qf_pos hM (by intro h; simp [h] at hu1)
    refine ⟨qf M u, hupos, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [qf]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hmem : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : E n) 1 := by
        simp [norm_smul, hn.ne']
      have := hmin hmem
      have h2 : qf M v = ‖v‖ ^ 2 * qf M (‖v‖⁻¹ • v) := by
        rw [qf_smul]; field_simp
      rw [h2]; nlinarith [sq_nonneg ‖v‖, mul_le_mul_of_nonneg_left (show qf M u ≤ qf M (‖v‖⁻¹ • v) from this) (sq_nonneg ‖v‖)]
  · refine ⟨1, one_pos, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [qf]
    · exfalso; apply hS
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      simp [norm_smul, (norm_pos_iff.mpr hv).ne']

/-- Bilinear form from a matrix as a continuous bilinear map. -/
def bil (M : Matrix (Fin n) (Fin n) ℝ) : E n →L[ℝ] E n →L[ℝ] ℝ :=
  ∑ i, ∑ j, M i j • ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj j : E n →L[ℝ] ℝ))

theorem bil_apply (M : Matrix (Fin n) (Fin n) ℝ) (v w : E n) :
    bil M v w = ∑ i, ∑ j, M i j * v i * w j := by
  simp [bil, mul_assoc]

theorem contDiff_bil {m : ℕ∞ω} {f : E n → Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i j, ContDiff ℝ m (fun x => f x i j)) : ContDiff ℝ m (fun x => bil (f x)) := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  simp only [bil_apply]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact ((hf i j).mul contDiff_const).mul contDiff_const



section Christoffel
open TauCeti.Manifold

/-- the CLM field of a `GMetric`. -/
def gcl (G : GMetric n) : E n → E n →L[ℝ] E n →L[ℝ] ℝ := fun x => BG.bil (G.g x)

theorem contDiff_gcl (G : GMetric n) : ContDiff ℝ ∞ (gcl G) := BG.contDiff_bil G.smooth

theorem fderiv_gcl_apply (G : GMetric n) (x a b c : E n) :
    fderiv ℝ (gcl G) x a b c =
      ∑ j, ∑ l, b j * c l * fderiv ℝ (fun z => G.g z j l) x a := by
  have hd : DifferentiableAt ℝ (gcl G) x := ((contDiff_gcl G).differentiable (by simp)) x
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hd b c a]
  have : (fun y => gcl G y b c) = fun y => ∑ j, ∑ l, G.g y j l * b j * c l := by
    funext y; simp [gcl, BG.bil_apply]
  rw [this]
  have hdi : ∀ j l, DifferentiableAt ℝ (fun z => G.g z j l) x := fun j l =>
    (((G.smooth j l).differentiable (by simp)) x)
  rw [fderiv_fun_sum (fun j _ => by fun_prop)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_sum (fun l _ => by exact ((hdi j l).mul_const _).mul_const _)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fderiv_mul_const ((hdi j l).mul_const _), fderiv_mul_const (hdi j l)]
  simp; ring

end Christoffel


section Christoffel2
open TauCeti.Manifold

theorem apply_eq_sum_axis' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E n →L[ℝ] F) (a : E n) : L a = ∑ i, a i • L (axis i) := by
  have : a = ∑ i, a i • (axis i : E n) := by
    ext j
    simp [axis, Pi.single_apply]
  conv_lhs => rw [this]
  simp [map_sum]

theorem apply_eq_sum_axis (L : E n →L[ℝ] ℝ) (a : E n) : L a = ∑ i, a i * L (axis i) := by
  simpa using apply_eq_sum_axis' L a

theorem chr_apply (g : MetricField n) (x u v : E n) (k : Fin n) :
    chr g x u v k = ∑ i, ∑ j, christoffel g x k i j * u i * v j := by
  simp [chr, axis, Pi.single_apply]

theorem gIn_chr (G : GMetric n) (x u v w : E n) :
    gIn G.g x (chr G.g x u v) w =
      2⁻¹ * (fderiv ℝ (gcl G) x u v w + fderiv ℝ (gcl G) x v u w - fderiv ℝ (gcl G) x w u v) := by
  have hunit : IsUnit (G.g x).det := (G.posDef x).det_pos.ne'.isUnit
  have hgg : ∀ b l, ∑ a, G.g x a b * (G.g x)⁻¹ a l = if b = l then 1 else 0 := by
    intro b l
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ hunit) b) l
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    have hs : ∀ a, G.g x a b = G.g x b a := fun a => by
      have := congrFun (congrFun (G.symm x) b) a
      simpa using this
    simp only [hs]; exact h
  simp only [gIn, gInner, chr_apply, fderiv_gcl_apply]
  set dd : Fin n → Fin n → Fin n → ℝ := fun i j l => d1 (fun z => G.g z j l) i x with hdd
  have hfd : ∀ (a : E n) j l, fderiv ℝ (fun z => G.g z j l) x a = ∑ i, a i * dd i j l := by
    intro a j l
    exact apply_eq_sum_axis (fderiv ℝ (fun z => G.g z j l) x) a
  simp only [hfd]
  set gi := (G.g x)⁻¹ with hgi
  have hch : ∀ k i j, christoffel G.g x k i j =
      2⁻¹ * ∑ l, gi k l * (dd i j l + dd j i l - dd l i j) := by
    intro k i j; simp [christoffel, hdd, hgi]
  set S : Fin n → ℝ := fun l => ∑ i, ∑ j, (dd i j l + dd j i l - dd l i j) * u i * v j with hS
  have h1 : ∀ a, ∑ i, ∑ j, christoffel G.g x a i j * u i * v j = 2⁻¹ * ∑ l, gi a l * S l := by
    intro a
    simp only [hch, hS, Finset.mul_sum, Finset.sum_mul]
    have e1 : ∀ i, ∑ j, ∑ l, 2⁻¹ * (gi a l * (dd i j l + dd j i l - dd l i j)) * u i * v j =
        ∑ l, ∑ j, 2⁻¹ * (gi a l * (dd i j l + dd j i l - dd l i j)) * u i * v j :=
      fun i => Finset.sum_comm
    simp only [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hL : ∑ a, ∑ b, (G.g x a b * ∑ i, ∑ j, christoffel G.g x a i j * u i * v j) * w b =
      2⁻¹ * ∑ b, S b * w b := by
    simp only [h1]
    have : ∀ a b, (G.g x a b * (2⁻¹ * ∑ l, gi a l * S l)) * w b =
        2⁻¹ * ∑ l, (G.g x a b * gi a l) * (S l * w b) := by
      intro a b
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    simp only [this, ← Finset.mul_sum]
    congr 1
    calc ∑ a, ∑ b, ∑ l, G.g x a b * gi a l * (S l * w b)
        = ∑ b, ∑ a, ∑ l, G.g x a b * gi a l * (S l * w b) := Finset.sum_comm
      _ = ∑ b, ∑ l, ∑ a, G.g x a b * gi a l * (S l * w b) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ b, S b * w b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [← Finset.sum_mul, hgg]
          simp
  rw [hL]
  congr 1
  have hA : ∑ x, ∑ x1, v x * w x1 * ∑ x2, u x2 * dd x2 x x1 =
      ∑ b, ∑ i, ∑ j, dd i j b * u i * v j * w b := by
    simp only [Finset.mul_sum]
    calc ∑ x, ∑ x1, ∑ x2, v x * w x1 * (u x2 * dd x2 x x1)
        = ∑ x1, ∑ x, ∑ x2, v x * w x1 * (u x2 * dd x2 x x1) := Finset.sum_comm
      _ = ∑ x1, ∑ x2, ∑ x, v x * w x1 * (u x2 * dd x2 x x1) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
  have hB : ∑ x, ∑ x1, u x * w x1 * ∑ x2, v x2 * dd x2 x x1 =
      ∑ b, ∑ i, ∑ j, dd j i b * u i * v j * w b := by
    simp only [Finset.mul_sum]
    calc ∑ x, ∑ x1, ∑ x2, u x * w x1 * (v x2 * dd x2 x x1)
        = ∑ x1, ∑ x, ∑ x2, u x * w x1 * (v x2 * dd x2 x x1) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
  have hC : ∑ x, ∑ x1, u x * v x1 * ∑ x2, w x2 * dd x2 x x1 =
      ∑ b, ∑ i, ∑ j, dd b i j * u i * v j * w b := by
    simp only [Finset.mul_sum]
    calc ∑ x, ∑ x1, ∑ x2, u x * v x1 * (w x2 * dd x2 x x1)
        = ∑ x, ∑ x2, ∑ x1, u x * v x1 * (w x2 * dd x2 x x1) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x2, ∑ x, ∑ x1, u x * v x1 * (w x2 * dd x2 x x1) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
  rw [hA, hB, hC]
  simp only [hS, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

theorem gcl_apply (G : GMetric n) (x v w : E n) : gcl G x v w = gIn G.g x v w := by
  rw [gcl, BG.bil_apply]; rfl

theorem gcl_symm (G : GMetric n) (x v w : E n) : gcl G x v w = gcl G x w v := by
  simp only [gcl_apply, gIn, gInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun (G.symm x) i) j
  simp only [Matrix.transpose_apply] at this
  rw [← this]; ring

theorem gcl_self_pos (G : GMetric n) (x : E n) {v : E n} (hv : v ≠ 0) : 0 < gcl G x v v := by
  rw [gcl_apply]
  have := BG.qf_pos (G.posDef x) hv
  simpa [gIn, gInner, BG.qf, mul_assoc] using this

theorem gcl_nondeg (G : GMetric n) (x : E n) : (gcl G x).toBilinForm.Nondegenerate := by
  have h : ∀ v : E n, (∀ w, gcl G x v w = 0) → v = 0 := by
    intro v hv
    by_contra hne
    have := gcl_self_pos G x hne
    rw [hv v] at this; exact lt_irrefl _ this
  refine ⟨fun v hv => h v fun w => hv w, fun v hv => h v fun w => ?_⟩
  rw [gcl_symm]; exact hv w

theorem christoffelSecondKind_gcl (G : GMetric n) (x u v : E n) :
    christoffelSecondKind (gcl G) x u v = chr G.g x u v := by
  have hP : ∀ w, gcl G x (christoffelSecondKind (gcl G) x u v) w = gcl G x (chr G.g x u v) w := by
    intro w
    rw [apply_christoffelSecondKind (gcl_nondeg G x), christoffelFirstKind_apply, gcl_apply,
      gIn_chr]
    ring
  by_contra hne
  have h0 : christoffelSecondKind (gcl G) x u v - chr G.g x u v ≠ 0 := sub_ne_zero.mpr hne
  have := gcl_self_pos G x h0
  have e : gcl G x (christoffelSecondKind (gcl G) x u v - chr G.g x u v)
      (christoffelSecondKind (gcl G) x u v - chr G.g x u v) = 0 := by
    simp only [map_sub, sub_apply, hP, sub_self]
  rw [e] at this; exact lt_irrefl _ this

end Christoffel2

section Hessian
open TauCeti.Manifold

theorem fderiv_fderiv_apply_axes {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (u v : E n) :
    fderiv ℝ (fderiv ℝ f) x u v = ∑ i, ∑ j, u i * v j * d2 f i j x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fderiv ℝ f) x u v = ∑ i, u i * fderiv ℝ (fderiv ℝ f) x (axis i) v := by
    rw [apply_eq_sum_axis' (fderiv ℝ (fderiv ℝ f) x) u]
    simp
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_eq_sum_axis (fderiv ℝ (fderiv ℝ f) x (axis i)) v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : fderiv ℝ (fderiv ℝ f) x (axis i) (axis j) = d2 f i j x := by
    rw [d2, TauCeti.fderiv_clm_apply_const_apply hd]
  rw [this]; ring

end Hessian

end BG
open BG


/-- Bridge B-a: the coordinate metric is a Tau Ceti smooth Riemannian metric on the model
space (unique by extensionality, so `Classical.choose` below is canonical). -/
theorem GMetric.exists_riem (G : GMetric n) :
    ∃ μ : ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n)
        (fun x : E n => TangentSpace 𝓘(ℝ, E n) x),
      ∀ x v w : E n, μ.inner x v w = gIn G.g x v w := by
  have hsymm : ∀ x (v w : E n), BG.bil (G.g x) v w = BG.bil (G.g x) w v := by
    intro x v w
    simp only [BG.bil_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun (G.symm x) i) j
    simp only [Matrix.transpose_apply] at this
    rw [← this]; ring
  have hcoer : ∀ x, ∃ C > (0 : ℝ), ∀ v : E n, C * ‖v‖ ^ 2 ≤ BG.bil (G.g x) v v := by
    intro x
    obtain ⟨C, hC, h⟩ := BG.qf_coercive (G.posDef x)
    refine ⟨C, hC, fun v => ?_⟩
    simpa [BG.bil_apply, BG.qf] using h v
  refine ⟨BG.coerciveRiemannianMetric (fun x => BG.bil (G.g x))
    (BG.contDiff_bil G.smooth) hsymm hcoer, fun x v w => ?_⟩
  exact (BG.coerciveRiemannianMetric_inner _ _ hsymm hcoer x v w).trans
    (by rw [BG.bil_apply]; rfl)


/-- The Tau Ceti metric of `G`. -/
def GMetric.riem (G : GMetric n) :
    ContMDiffRiemannianMetric 𝓘(ℝ, E n) ∞ (E n) (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) :=
  Classical.choose G.exists_riem

theorem GMetric.riem_inner (G : GMetric n) (x v w : E n) :
    G.riem.inner x v w = gIn G.g x v w := Classical.choose_spec G.exists_riem x v w

/-- Bridge B-b: the Tau Ceti Hessian of `f ∘ ofWithMetric` on `WithMetric G.riem` is the
coordinate covariant Hessian (`covHess`, Christoffel symbols of `G.g`).  Route: Tau Ceti
`LeviCivita/VectorSpace` (`∇_u V = DV(u) + Γ(u,V)` with `christoffelSecondKind`) plus
`WithMetric.hessian_comp_ofWithMetric`, and identification of `christoffelSecondKind` with
`christoffel`. -/
theorem GMetric.hessian_eq (G : GMetric n) {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x)
    (v w : E n) :
    (letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n)
        (fun x : TauCeti.WithMetric G.riem => TangentSpace 𝓘(ℝ, E n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      TauCeti.Manifold.hessian 𝓘(ℝ, E n) (f ∘ TauCeti.WithMetric.ofWithMetric)
        (TauCeti.WithMetric.toWithMetric G.riem x) v w) =
      covHess G.g f x (fun i => v i) (fun i => w i) := by
  have h1 := TauCeti.WithMetric.hessian_comp_ofWithMetric (g := G.riem) (n := ∞) (I := 𝓘(ℝ, E n))
    (by simp) (u := f) (x := x) (hf.contMDiffAt) v w
  rw [TauCeti.WithMetric.mfderiv_toWithMetric] at h1
  letI : RiemannianBundle (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) := ⟨G.riem.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n) (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hg : ∀ y (a b : TangentSpace 𝓘(ℝ, E n) y), inner ℝ a b =
      gcl G y (tangentSpaceCastModel 𝓘(ℝ, E n) y a) (tangentSpaceCastModel 𝓘(ℝ, E n) y b) := by
    intro y a b
    rw [gcl_apply, ← G.riem_inner]; rfl
  have h2 := TauCeti.Manifold.hessian_model_space_eq_fderiv_sub_christoffelSecondKind (F := E n)
    hg hf v w
  rw [christoffelSecondKind_gcl, fderiv_fderiv_apply_axes hf] at h2
  have h3 : TauCeti.Manifold.hessian 𝓘(ℝ, E n) (f ∘ TauCeti.WithMetric.ofWithMetric)
      { ofWithMetric := x } v w = _ := h1.trans h2
  rw [h3]
  rw [apply_eq_sum_axis (fderiv ℝ f x) (chr G.g x v w)]
  simp only [covHess, chr_apply]
  have : ∀ k, d1 f k x = fderiv ℝ f x (axis k) := fun k => rfl
  simp only [this, Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

section Geodesic
open TauCeti TauCeti.Manifold CovariantDerivative

theorem isGeodesicCurveOn_model_iff (G : GMetric n) {γ : ℝ → E n} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    (letI : RiemannianBundle (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) := ⟨G.riem.toRiemannianMetric⟩
     letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n) (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) :=
       IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
     IsGeodesicCurveOn 𝓘(ℝ, E n) γ s) ↔
    ContDiffOn ℝ 2 γ s ∧ ∀ r ∈ s,
      derivWithin (derivWithin γ s) s r + chr G.g (γ r) (derivWithin γ s r) (derivWithin γ s r) = 0 := by
  letI : RiemannianBundle (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) := ⟨G.riem.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n) (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [isGeodesicCurveOn_iff_chart hs, contMDiffOn_iff_contDiffOn]
  have hg : ∀ y (a b : TangentSpace 𝓘(ℝ, E n) y), inner ℝ a b =
      gcl G y (tangentSpaceCastModel 𝓘(ℝ, E n) y a) (tangentSpaceCastModel 𝓘(ℝ, E n) y b) := by
    intro y a b
    rw [gcl_apply, ← G.riem_inner]; rfl
  have hΓ : ∀ (x v u : E n), christoffelMap (Module.finBasis ℝ (E n))
      ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).isCovariantDerivativeOn
        (s := (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x).baseSet)) x v u =
      chr G.g x u v := by
    intro x v u
    rw [christoffelMap_model_space]
    have := leviCivitaConnection_model_space_eq_fderiv_add_christoffelSecondKind (g := gcl G) hg
      (V := fun y => (v : TangentSpace 𝓘(ℝ, E n) y)) (x := x) (differentiableAt_const v) u
    rw [christoffelSecondKind_gcl] at this
    have h0 : fderiv ℝ (fun _ : E n => v) x u = 0 := by simp
    rw [h0, zero_add] at this
    exact this
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp, hΓ]

theorem isGeodesicCurveOn_withMetric_iff (G : GMetric n) {c : ℝ → E n} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hc : ContDiffOn ℝ 2 c s) :
    (letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n)
        (fun x : TauCeti.WithMetric G.riem => TangentSpace 𝓘(ℝ, E n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      IsGeodesicCurveOn 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem ∘ c) s) ↔
    ContDiffOn ℝ 2 c s ∧ ∀ r ∈ s,
      derivWithin (derivWithin c s) s r + chr G.g (c r) (derivWithin c s r) (derivWithin c s r) = 0 := by
  rw [← isGeodesicCurveOn_model_iff G hs]
  letI : RiemannianBundle (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) := ⟨G.riem.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n) (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n)
        (fun x : TauCeti.WithMetric G.riem => TangentSpace 𝓘(ℝ, E n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, E n) 𝓘(ℝ, E n)
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric G.riem → E n) := by
    refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, ?_, ?_⟩
    · intro y
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · intro y a b
      exact (TauCeti.WithMetric.inner_def y a b).symm
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E n) 2 (TauCeti.WithMetric.toWithMetric G.riem ∘ c) s :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp_contMDiffOn (contMDiffOn_iff_contDiffOn.2 hc)
  have := hiso.isGeodesicCurveOn_comp_iff hγ
  exact this.symm

theorem derivWithin_two_eq {c : ℝ → E n} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hc : ∀ t ∈ s, ContDiffAt ℝ 2 c t) {r : ℝ} (hr : r ∈ s) :
    derivWithin c s r = deriv c r ∧
      derivWithin (derivWithin c s) s r = deriv (deriv c) r := by
  have h1 : ∀ t ∈ s, derivWithin c s t = deriv c t := fun t ht =>
    ((hc t ht).differentiableAt (by norm_num)).derivWithin (hs t ht)
  refine ⟨h1 r hr, ?_⟩
  rw [derivWithin_congr h1 (h1 r hr)]
  have : DifferentiableAt ℝ (deriv c) r := by
    have := (hc r hr).fderiv_right (m := 1) (by norm_num)
    exact (this.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  exact this.derivWithin (hs r hr)

/-- Bridge B-e (geodesics, forward): a coordinate geodesic on `[0,1]` is a Tau Ceti geodesic on
`[0,1]` of `WithMetric G.riem`. -/
theorem GMetric.isGeod_to (G : GMetric n) {c : ℝ → E n} (hc : IsGeod G.g c) :
    (letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n)
        (fun x : TauCeti.WithMetric G.riem => TangentSpace 𝓘(ℝ, E n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      IsGeodesicCurveOn 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem ∘ c) (Icc 0 1)) := by
  have hcd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t := fun t ht => (hc t ht).1
  have hcon : ContDiffOn ℝ 2 c (Icc 0 1) := fun t ht => (hcd t ht).contDiffWithinAt
  rw [isGeodesicCurveOn_withMetric_iff G uniqueDiffOn_Icc_zero_one hcon]
  refine ⟨hcon, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := derivWithin_two_eq uniqueDiffOn_Icc_zero_one hcd hr
  rw [h1, h2]; exact (hc r hr).2

/-- Bridge B-e (geodesics, backward): a Tau Ceti geodesic on an open interval containing
`[0,1]` is a coordinate geodesic on `[0,1]` (the open interval gives `C²` at the endpoints). -/
theorem GMetric.isGeod_of (G : GMetric n) {c : ℝ → E n} {a b : ℝ} (ha : a < 0) (hb : 1 < b) :
    (letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n)
        (fun x : TauCeti.WithMetric G.riem => TangentSpace 𝓘(ℝ, E n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp);
      IsGeodesicCurveOn 𝓘(ℝ, E n) (TauCeti.WithMetric.toWithMetric G.riem ∘ c) (Ioo a b)) →
    IsGeod G.g c := by
  intro h
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 1 (E n)
        (fun x : TauCeti.WithMetric G.riem => TangentSpace 𝓘(ℝ, E n) x) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcon : ContDiffOn ℝ 2 c (Ioo a b) := by
    have := TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn h.contMDiffOn
    exact contMDiffOn_iff_contDiffOn.1 this
  have hcd : ∀ t ∈ Ioo a b, ContDiffAt ℝ 2 c t := fun t ht =>
    hcon.contDiffAt (isOpen_Ioo.mem_nhds ht)
  have h' := (isGeodesicCurveOn_withMetric_iff G (uniqueDiffOn_Ioo a b) hcon).1 h
  intro t ht
  have htm : t ∈ Ioo a b := ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
  refine ⟨hcd t htm, ?_⟩
  obtain ⟨h1, h2⟩ := derivWithin_two_eq (uniqueDiffOn_Ioo a b) hcd htm
  have := h'.2 t htm
  rwa [h1, h2] at this

end Geodesic

section Prod

theorem derivWithin_derivWithin_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {γ : ℝ → F} (hγ : ContDiffAt ℝ 2 γ 0) (hf : ContDiffAt ℝ 2 f (γ 0)) :
    derivWithin (derivWithin (fun e => f (γ e)) (Icc 0 1)) (Icc 0 1) 0 =
      fderiv ℝ (fderiv ℝ f) (γ 0) (deriv γ 0) (deriv γ 0) +
        fderiv ℝ f (γ 0) (deriv (deriv γ) 0) := by
  have hev1 : ∀ᶠ e in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 γ e := hγ.eventually (by simp)
  have hev2 : ∀ᶠ y in 𝓝 (γ 0), ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hev2' : ∀ᶠ e in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (γ e) :=
    hγ.continuousAt.tendsto.eventually hev2
  set ψ : ℝ → ℝ := fun e => fderiv ℝ f (γ e) (deriv γ e) with hψ
  have h1 : ∀ᶠ e in 𝓝 (0 : ℝ), derivWithin (fun e => f (γ e)) (Icc 0 1) e = ψ e ∨ e ∉ Icc (0:ℝ) 1 := by
    filter_upwards [hev1, hev2'] with e he1 he2
    by_cases hmem : e ∈ Icc (0:ℝ) 1
    · left
      have hdf : DifferentiableAt ℝ f (γ e) := he2.differentiableAt (by norm_num)
      have hdg : DifferentiableAt ℝ γ e := he1.differentiableAt (by norm_num)
      have : DifferentiableAt ℝ (fun e => f (γ e)) e := hdf.comp e hdg
      rw [this.derivWithin (uniqueDiffOn_Icc_zero_one e hmem)]
      rw [show (fun e => f (γ e)) = f ∘ γ from rfl]
      exact fderiv_comp_deriv e hdf hdg
    · right; exact hmem
  have h2 : (derivWithin (fun e => f (γ e)) (Icc 0 1)) =ᶠ[𝓝[Icc 0 1] 0] ψ := by
    have : ∀ᶠ e in 𝓝[Icc 0 1] (0:ℝ), derivWithin (fun e => f (γ e)) (Icc 0 1) e = ψ e ∨ e ∉ Icc (0:ℝ) 1 :=
      nhdsWithin_le_nhds h1
    filter_upwards [this, self_mem_nhdsWithin] with e he hmem
    exact he.resolve_right (not_not.2 hmem)
  have h0 : derivWithin (fun e => f (γ e)) (Icc 0 1) 0 = ψ 0 := by
    have := h2.eq_of_nhdsWithin (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    exact this
  rw [h2.derivWithin_eq h0]
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (γ 0) := hf.fderiv_right (m := 1) (by norm_num)
  have hdγ : ContDiffAt ℝ 1 (deriv γ) 0 := by
    have := hγ.fderiv_right (m := 1) (by norm_num)
    exact this.clm_apply contDiffAt_const
  have hγ1 : DifferentiableAt ℝ γ 0 := hγ.differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun e => fderiv ℝ f (γ e)) ((fderiv ℝ (fderiv ℝ f) (γ 0)).comp
      (fderiv ℝ γ 0)) 0 := by
    have h := ((hfd.differentiableAt (by norm_num)).hasFDerivAt).comp (0:ℝ) hγ1.hasFDerivAt
    exact h
  have hB : HasFDerivAt (deriv γ) (fderiv ℝ (deriv γ) 0) 0 :=
    (hdγ.differentiableAt (by norm_num)).hasFDerivAt
  have hψd : HasFDerivAt ψ _ 0 := hA.clm_apply hB
  rw [(hψd.differentiableAt.hasDerivAt).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)]
  show fderiv ℝ ψ 0 1 = _
  rw [hψd.fderiv]
  have e1 : fderiv ℝ γ 0 1 = deriv γ 0 := rfl
  have e2 : fderiv ℝ (deriv γ) 0 1 = deriv (deriv γ) 0 := rfl
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, e1, e2]
  ring

/-- `prodHess` needs no Tau Ceti bridge: it is the second derivative of `f` along a pair of
geodesics through the two endpoints (block-diagonal product Christoffel symbols).  This is how
`index_bound` meets Tau Ceti's second variation of length, which is applied on the single
manifold `WithMetric h` with both endpoints moving along geodesics. -/
theorem prodHess_eq_deriv2 (g₁ g₂ : MetricField n) {f : P n → ℝ} {p : P n}
    (hf : ContDiffAt ℝ 2 f p) {α β : ℝ → E n} (hα : IsGeod g₁ α) (hβ : IsGeod g₂ β)
    (hα0 : α 0 = p.1) (hβ0 : β 0 = p.2) (U V : E n) (hU : deriv α 0 = U) (hV : deriv β 0 = V) :
    derivWithin (derivWithin (fun e => f (α e, β e)) (Icc 0 1)) (Icc 0 1) 0 =
      prodHess g₁ g₂ f p U V := by
  have hα0' := hα 0 ⟨le_rfl, zero_le_one⟩
  have hβ0' := hβ 0 ⟨le_rfl, zero_le_one⟩
  have hγ : ContDiffAt ℝ 2 (fun e => (α e, β e)) 0 := hα0'.1.prodMk hβ0'.1
  have hf' : ContDiffAt ℝ 2 f ((fun e => (α e, β e)) 0) := by
    simp only [hα0, hβ0]; exact hf
  rw [derivWithin_derivWithin_comp hγ hf']
  have hdα : ∀ᶠ e in 𝓝 (0:ℝ), DifferentiableAt ℝ α e :=
    (hα0'.1.eventually (by simp)).mono fun e he => he.differentiableAt (by norm_num)
  have hdβ : ∀ᶠ e in 𝓝 (0:ℝ), DifferentiableAt ℝ β e :=
    (hβ0'.1.eventually (by simp)).mono fun e he => he.differentiableAt (by norm_num)
  have hder : ∀ e, DifferentiableAt ℝ α e → DifferentiableAt ℝ β e →
      deriv (fun e => (α e, β e)) e = (deriv α e, deriv β e) := fun e h1 h2 =>
    (h1.hasDerivAt.prodMk h2.hasDerivAt).deriv
  have hd1 : deriv (fun e => (α e, β e)) =ᶠ[𝓝 0] fun e => (deriv α e, deriv β e) := by
    filter_upwards [hdα, hdβ] with e h1 h2 using hder e h1 h2
  have hdα2 : DifferentiableAt ℝ (deriv α) 0 := by
    have := hα0'.1.fderiv_right (m := 1) (by norm_num)
    exact (this.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hdβ2 : DifferentiableAt ℝ (deriv β) 0 := by
    have := hβ0'.1.fderiv_right (m := 1) (by norm_num)
    exact (this.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have e1 : deriv (fun e => (α e, β e)) 0 = (U, V) := by
    rw [hder 0 hdα.self_of_nhds hdβ.self_of_nhds, hU, hV]
  have e2 : deriv (deriv fun e => (α e, β e)) 0 =
      (deriv (deriv α) 0, deriv (deriv β) 0) := by
    rw [hd1.deriv_eq]
    exact (hdα2.hasDerivAt.prodMk hdβ2.hasDerivAt).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e3 : fderiv ℝ (fun q => fderiv ℝ f q (U, V)) p (U, V) = fderiv ℝ (fderiv ℝ f) p (U, V) (U, V) :=
    TauCeti.fderiv_clm_apply_const_apply hfd (U, V) (U, V)
  have e4 : deriv (deriv α) 0 = -chr g₁ p.1 U U := by
    have := hα0'.2; rw [hα0, hU] at this; exact eq_neg_of_add_eq_zero_left this
  have e5 : deriv (deriv β) 0 = -chr g₂ p.2 V V := by
    have := hβ0'.2; rw [hβ0, hV] at this; exact eq_neg_of_add_eq_zero_left this
  simp only [hα0, hβ0, e1, e2, e4, e5, prodHess, e3, Prod.mk.eta]
  rw [← Prod.neg_mk, map_neg]
  ring

end Prod


namespace BG

section Sec
open TauCeti TauCeti.Manifold CovariantDerivative

theorem contDiff_ginv (G : GMetric n) (i j : Fin n) : ContDiff ℝ ∞ (fun x => (G.g x)⁻¹ i j) := by
  have hdet : ContDiff ℝ ∞ (fun x => (G.g x).det) := ContDiff.matrix_det G.smooth
  have hadj : ContDiff ℝ ∞ (fun x => (G.g x).adjugate i j) :=
    ContDiff.matrix_adjugate G.smooth i j
  have hne : ∀ x, (G.g x).det ≠ 0 := fun x => (G.posDef x).det_pos.ne'
  have : (fun x => (G.g x)⁻¹ i j) = fun x => ((G.g x).det)⁻¹ * (G.g x).adjugate i j := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [this]
  exact (hdet.inv hne).mul hadj

theorem contDiff_d1_g (G : GMetric n) (i j l : Fin n) :
    ContDiff ℝ ∞ (fun x => d1 (fun z => G.g z j l) i x) := by
  have := (G.smooth j l).fderiv_right (m := ∞) (by simp)
  exact this.clm_apply contDiff_const

theorem contDiff_christoffel (G : GMetric n) (k i j : Fin n) :
    ContDiff ℝ ∞ (fun x => christoffel G.g x k i j) := by
  unfold christoffel
  refine contDiff_const.mul (ContDiff.sum fun l _ => ?_)
  exact (contDiff_ginv G k l).mul (((contDiff_d1_g G i j l).add (contDiff_d1_g G j i l)).sub
    (contDiff_d1_g G l i j))

end Sec

section Sec3
open TauCeti

theorem differentiable_christoffel (G : GMetric n) (l j k : Fin n) :
    Differentiable ℝ (fun y => christoffel G.g y l j k) :=
  (contDiff_christoffel G l j k).differentiable (by simp)

theorem differentiable_chr (G : GMetric n) (c w : E n) :
    Differentiable ℝ (fun y => chr G.g y c w) := by
  unfold chr
  refine Differentiable.fun_sum fun k _ => ?_
  refine Differentiable.smul_const ?_ _
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    ((differentiable_christoffel G k i j).mul_const _).mul_const _

theorem fderiv_chr_apply (G : GMetric n) (x a c w : E n) (l : Fin n) :
    (fderiv ℝ (fun y => chr G.g y c w) x a) l =
      ∑ i, ∑ j, ∑ k, a i * d1 (fun z => christoffel G.g z l j k) i x * c j * w k := by
  have h1 : (fderiv ℝ (fun y => chr G.g y c w) x a) l =
      fderiv ℝ (fun y => chr G.g y c w l) x a := by
    have := ((EuclideanSpace.proj l : E n →L[ℝ] ℝ).hasFDerivAt.comp x
      (differentiable_chr G c w x).hasFDerivAt).fderiv
    exact (congrArg (fun L => L a) this).symm
  rw [h1]
  have h2 : (fun y => chr G.g y c w l) =
      fun y => ∑ j, ∑ k, christoffel G.g y l j k * c j * w k := by
    funext y; exact chr_apply G.g y c w l
  rw [h2]
  have hd : ∀ j k, DifferentiableAt ℝ (fun y => christoffel G.g y l j k * c j * w k) x :=
    fun j k => ((differentiable_christoffel G l j k).mul_const _).mul_const _ |>.differentiableAt
  rw [fderiv_fun_sum (fun j _ => DifferentiableAt.fun_sum fun k _ => hd j k)]
  simp only [sum_apply]
  have hk : ∀ j k, fderiv ℝ (fun y => christoffel G.g y l j k * c j * w k) x a =
      (∑ i, a i * d1 (fun z => christoffel G.g z l j k) i x) * c j * w k := by
    intro j k
    rw [fderiv_mul_const (((differentiable_christoffel G l j k).mul_const _) x),
      fderiv_mul_const (differentiable_christoffel G l j k x)]
    simp only [_root_.smul_apply, smul_eq_mul]
    rw [apply_eq_sum_axis (fderiv ℝ (fun y => christoffel G.g y l j k) x) a]
    simp only [d1]
    ring
  have hj : ∀ j, fderiv ℝ (fun y => ∑ k, christoffel G.g y l j k * c j * w k) x a =
      ∑ k, (∑ i, a i * d1 (fun z => christoffel G.g z l j k) i x) * c j * w k := by
    intro j
    rw [fderiv_fun_sum (fun k _ => hd j k)]
    simp only [sum_apply, hk]
  simp only [hj, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm

end Sec3

open TauCeti TauCeti.Manifold Bundle in
theorem christoffelMap_model_space' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ F)
    {cov : (Π x : F, TangentSpace 𝓘(ℝ, F) x) →
      (Π x : F, TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x)} {x₀ x : F}
    (hcov : IsCovariantDerivativeOn F cov
      (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).baseSet) (v u : F) :
    christoffelMap b hcov x v u = cov (fun _ ↦ v) x u := by
  let e := trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀
  let C : Π y : F, TangentSpace 𝓘(ℝ, F) y := fun _ ↦ v
  have hx : x ∈ e.baseSet := by simp [e, TangentBundle.trivializationAt_baseSet]
  have hv : MDiffAt (T% C) x :=
    mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const v)
  have hc := covariantDerivative_eq_add_christoffelForm b hcov hx hv
  rw [frameCovariantDerivative_const_model_space b x₀ x v, zero_add] at hc
  rw [christoffelMap_apply b hcov, trivializationAt_model_space_symmL,
    trivializationAt_model_space_symmL,
    Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
  change _ = cov C x u
  rw [hc]
  simp [e, C]

section Sec2
open TauCeti TauCeti.Manifold CovariantDerivative


theorem sum3_rot (F : Fin n → Fin n → Fin n → ℝ) :
    ∑ m, ∑ j, ∑ k, F m j k = ∑ j, ∑ k, ∑ m, F m j k :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm)

theorem sum4_a (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    ∑ j, ∑ m, ∑ i, ∑ k, F j m i k = ∑ i, ∑ j, ∑ k, ∑ m, F j m i k :=
  (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_comm))

theorem riem_apply (g : MetricField n) (x X Y Z : E n) (l : Fin n) :
    riem g x X Y Z l = ∑ i, ∑ j, ∑ k,
    (d1 (fun z => christoffel g z l j k) i x - d1 (fun z => christoffel g z l i k) j x +
      ∑ m, (christoffel g x l i m * christoffel g x m j k -
        christoffel g x l j m * christoffel g x m i k)) * X i * Y j * Z k := by
  simp [riem, axis, Pi.single_apply]

theorem curv_model (G : GMetric n) (x a c w : E n) :
    (letI : RiemannianBundle (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) := ⟨G.riem.toRiemannianMetric⟩
     letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 2 (E n) (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) :=
       IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
     (leviCivitaConnection 𝓘(ℝ, E n) (E n)).curvatureTensor x a c w) = riem G.g x a c w := by
  letI : RiemannianBundle (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) := ⟨G.riem.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E n) 2 (E n) (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h := (leviCivitaConnection 𝓘(ℝ, E n) (E n)).curvatureTensor_symm_trivializationAt
    (Module.finBasis ℝ (E n)) x (x := x) (by simp) a c w
  have hsymm : ∀ (x₀ y u : E n), (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x₀).symm y u = u := by
    intro x₀ y u
    have hy : y ∈ (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x₀).baseSet := by simp
    rw [← Trivialization.symmL_apply (R := ℝ) _ hy, trivializationAt_model_space_symmL]
  have hgg : ∀ y (a b : TangentSpace 𝓘(ℝ, E n) y), inner ℝ a b =
      gcl G y (tangentSpaceCastModel 𝓘(ℝ, E n) y a) (tangentSpaceCastModel 𝓘(ℝ, E n) y b) := by
    intro y a b
    rw [gcl_apply, ← G.riem_inner]; rfl
  have hΓ : ∀ (x₀ y v u : E n), christoffelMap (Module.finBasis ℝ (E n))
      ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).isCovariantDerivativeOn
        (s := (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x₀).baseSet)) y v u =
      chr G.g y u v := by
    intro x₀ y v u
    have h1 : christoffelMap (Module.finBasis ℝ (E n))
      ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).isCovariantDerivativeOn
        (s := (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x₀).baseSet)) y v u =
      chr G.g y u v := by
      rw [christoffelMap_model_space']
      have := leviCivitaConnection_model_space_eq_fderiv_add_christoffelSecondKind (g := gcl G) hgg
        (V := fun z => (v : TangentSpace 𝓘(ℝ, E n) z)) (x := y) (differentiableAt_const v) u
      rw [christoffelSecondKind_gcl] at this
      have h0 : fderiv ℝ (fun _ : E n => v) y u = 0 := by simp
      rw [h0, zero_add] at this
      exact this
    exact h1
  simp only [hsymm, hΓ] at h
  have hΓd : DifferentiableAt ℝ (christoffelMap (Module.finBasis ℝ (E n))
      ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).isCovariantDerivativeOn
        (s := (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x).baseSet))) x := by
    let e := trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x
    have hcm := (leviCivitaConnection 𝓘(ℝ, E n) (E n)).contMDiffOn_bundleChristoffelMap
      (Module.finBasis ℝ (E n)) e e
    have hx : x ∈ e.baseSet := by simp [e]
    have := (hcm.contMDiffAt ((e.open_baseSet.inter e.open_baseSet).mem_nhds ⟨hx, hx⟩)).mdifferentiableAt (by simp)
    rw [christoffelMap_eq_bundleChristoffelMap]
    exact mdifferentiableAt_iff_differentiableAt.1 this
  have hD : ∀ a' c' w' : E n, mvfderiv 𝓘(ℝ, E n) (christoffelMap (Module.finBasis ℝ (E n))
      ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).isCovariantDerivativeOn
        (s := (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x).baseSet))) x a' w' c' =
      fderiv ℝ (fun y => chr G.g y c' w') x a' := by
    intro a' c' w'
    have hm := mvfderiv_eq_fderiv_apply (𝕜 := ℝ) (christoffelMap (Module.finBasis ℝ (E n))
      ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).isCovariantDerivativeOn
        (s := (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x).baseSet))) x a'
    rw [hm, ← TauCeti.fderiv_clm_apply_const_apply₂ hΓd w' c' a']
    have hfe : (fun y => ((christoffelMap (Module.finBasis ℝ (E n))
      ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).isCovariantDerivativeOn
        (s := (trivializationAt (E n) (TangentSpace 𝓘(ℝ, E n)) x).baseSet)) y) w') c') =
        fun y => chr G.g y c' w' := funext fun y => hΓ x y w' c'
    rw [hfe]
  rw [hD, hD] at h
  rw [h]
  refine PiLp.ext fun l => ?_
  simp only [PiLp.add_apply, PiLp.sub_apply, fderiv_chr_apply, chr_apply, riem_apply]
  simp only [add_mul, sub_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  have e1 : ∑ i, ∑ j, ∑ k, a i * d1 (fun z => christoffel G.g z l j k) i x * c j * w k =
      ∑ i, ∑ j, ∑ k, d1 (fun z => christoffel G.g z l j k) i x * a i * c j * w k :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ i, ∑ j, ∑ k, c i * d1 (fun z => christoffel G.g z l j k) i x * a j * w k =
      ∑ i, ∑ j, ∑ k, d1 (fun z => christoffel G.g z l i k) j x * a i * c j * w k :=
    (Finset.sum_comm).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring)
  have e3 : ∑ i, ∑ j, ∑ k, ∑ m, christoffel G.g x l i j * a i *
        (christoffel G.g x j k m * c k * w m) =
      ∑ i, ∑ j, ∑ k, ∑ m, christoffel G.g x l i m * christoffel G.g x m j k * a i * c j * w k :=
    Finset.sum_congr rfl fun i _ => (sum3_rot _).trans (Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring)
  have e4 : ∑ i, ∑ j, ∑ k, ∑ m, christoffel G.g x l i j * c i *
        (christoffel G.g x j k m * a k * w m) =
      ∑ i, ∑ j, ∑ k, ∑ m, christoffel G.g x l j m * christoffel G.g x m i k * a i * c j * w k :=
    (sum4_a _).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring)
  linarith [e1, e2, e3, e4]

end Sec2

section Curv
open Bundle FiberBundle Manifold VectorField CovariantDerivative TauCeti
open scoped ContDiff Manifold

-- Adapted from environment/TauCeti-v2/TauCeti/Geometry/Manifold/Riemannian/Isometry/Curvature.lean (Tau Ceti 38eb8b2)
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E' (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
variable {f : M → N}
/-- **Naturality of the curvature operator under local Riemannian isometries.** For smooth
vector fields `X`, `Y`, `Z` on `N`, the curvature operator of `M` applied to their pullbacks along
`f` is the pullback of the curvature operator of `N`:
`df_x (R(f^* X, f^* Y) (f^* Z) x) = R(X, Y) Z (f x)`. -/
theorem mfderiv_curvatureOperator_mpullback (hf : IsLocalRiemannianIsometry I J f)
    {X Y Z : Π y : N, TangentSpace J y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mfderiv I J f x ((leviCivitaConnection I M).curvatureOperator
        (mpullback I J f X) (mpullback I J f Y) (mpullback I J f Z) x) =
      (leviCivitaConnection J N).curvatureOperator X Y Z (f x) := by
  have hZd : MDiff (T% Z) := hZ.mdifferentiable (by simp)
  -- The inner covariant derivatives `∇_Y Z` and `∇_X Z` are pullbacks of smooth fields.
  have hpull : ∀ {W : Π y : N, TangentSpace J y},
      (fun y ↦ leviCivitaConnection I M (mpullback I J f Z) y (mpullback I J f W y)) =
        mpullback I J f (fun y ↦ leviCivitaConnection J N Z y (W y)) := fun {W} ↦
    funext fun y ↦ hf.leviCivitaConnection_mpullback_apply_mpullback (hZd (f y))
  have hsmooth : ∀ {W : Π y : N, TangentSpace J y}, CMDiff ∞ (T% W) →
      MDiff (T% (fun y ↦ leviCivitaConnection J N Z y (W y))) := fun hW ↦
    -- `simpa` turns `C^∞` into `C^(∞ + 1)`, the regularity `contMDiff_apply` asks of `Z`.
    ((leviCivitaConnection J N).contMDiff_apply hW (by simpa using hZ)).mdifferentiable
      (by simp)
  -- The Lie bracket of pullbacks is the pullback of the Lie bracket.
  have hbracket : mlieBracket I (mpullback I J f X) (mpullback I J f Y) x =
      mpullback I J f (mlieBracket J X Y) x := by
    let _ : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    let _ : IsManifold J (minSmoothness ℝ 2) N := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    exact (mpullback_mlieBracket (hX.mdifferentiable (by simp) (f x))
      (hY.mdifferentiable (by simp) (f x)) hf.contMDiff.contMDiffAt (by simp)).symm
  rw [curvatureOperator_apply, curvatureOperator_apply, hpull, hpull, hbracket, map_sub, map_sub,
    hf.mfderiv_leviCivitaConnection_mpullback (hsmooth hY (f x)),
    hf.mfderiv_leviCivitaConnection_mpullback (hsmooth hX (f x)),
    hf.mfderiv_leviCivitaConnection_mpullback (hZd (f x)),
    hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]


variable [T2Space M] [T2Space N]

/-- **Naturality of the Riemann curvature tensor under local Riemannian isometries:**
`df_x (R(u, v) w) = R(df_x u, df_x v) (df_x w)`. -/
theorem mfderiv_curvatureTensor (hf : IsLocalRiemannianIsometry I J f) (x : M)
    (u v w : TangentSpace I x) :
    mfderiv I J f x ((leviCivitaConnection I M).curvatureTensor x u v w) =
      (leviCivitaConnection J N).curvatureTensor (f x) (mfderiv I J f x u)
        (mfderiv I J f x v) (mfderiv I J f x w) := by
  -- Extend the images of `u`, `v`, `w` to smooth vector fields on `N` and pull them back.
  obtain ⟨X, hX, hXu, hXf⟩ := hf.exists_contMDiff_mpullback_apply_eq u
  obtain ⟨Y, hY, hYv, hYf⟩ := hf.exists_contMDiff_mpullback_apply_eq v
  obtain ⟨Z, hZ, hZw, hZf⟩ := hf.exists_contMDiff_mpullback_apply_eq w
  rw [← hXf, ← hYf, ← hZf, curvatureTensor_apply _ _ hX hY hZ, ← hXu, ← hYv, ← hZw,
    curvatureTensor_apply _ _ (hf.contMDiff_mpullback hX) (hf.contMDiff_mpullback hY)
      (hf.contMDiff_mpullback hZ)]
  exact mfderiv_curvatureOperator_mpullback hf hX hY hZ x

/-- A local Riemannian isometry preserves the curvature tensor paired with the metric:
`⟪R(df_x u, df_x v) (df_x w), df_x z⟫ = ⟪R(u, v) w, z⟫`. -/
theorem inner_curvatureTensor_mfderiv (hf : IsLocalRiemannianIsometry I J f) (x : M)
    (u v w z : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection J N).curvatureTensor (f x) (mfderiv I J f x u)
        (mfderiv I J f x v) (mfderiv I J f x w)) (mfderiv I J f x z) =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor x u v w) z := by
  rw [← mfderiv_curvatureTensor hf, hf.inner_mfderiv]

/-- A local Riemannian isometry preserves sectional curvature: the plane spanned by `df_x u` and
`df_x v` has the same sectional curvature as the plane spanned by `u` and `v`. -/
theorem sectionalCurvature_mfderiv (hf : IsLocalRiemannianIsometry I J f) (x : M)
    (u v : TangentSpace I x) :
    (leviCivitaConnection J N).sectionalCurvature (isMetricCompatible_leviCivitaConnection J)
        (f x) (mfderiv I J f x u) (mfderiv I J f x v) =
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I)
        x u v := by
  rw [sectionalCurvature_apply, sectionalCurvature_apply, Matrix.real_det_gram_fin_two,
    Matrix.real_det_gram_fin_two, inner_curvatureTensor_mfderiv hf, hf.inner_mfderiv,
    hf.inner_mfderiv, hf.inner_mfderiv]

end Curv

end BG

section SecFinal
open TauCeti TauCeti.Manifold CovariantDerivative

/-- Bridge B-d (sectional curvature): for independent `X, Y`, the Tau Ceti sectional curvature
of the Levi-Civita connection of `WithMetric G.riem` is the coordinate `sec`.  Route: B-b's
identification of the connection with `D + Γ`, then the coordinate curvature formula. -/
theorem GMetric.sec_eq (G : GMetric n) (x X Y : E n) (hXY : LinearIndependent ℝ ![X, Y]) :
    (leviCivitaConnection 𝓘(ℝ, E n) (TauCeti.WithMetric G.riem)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E n))
        (TauCeti.WithMetric.toWithMetric G.riem x) X Y =
      sec G.g x X Y := by
  letI : RiemannianBundle (fun x : E n => TangentSpace 𝓘(ℝ, E n) x) := ⟨G.riem.toRiemannianMetric⟩
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, E n) 𝓘(ℝ, E n)
      (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric G.riem → E n) := by
    refine ⟨TauCeti.WithMetric.contMDiff_ofWithMetric, ?_, ?_⟩
    · intro y
      rw [TauCeti.WithMetric.mfderiv_ofWithMetric]
      exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
    · intro y a b
      exact (TauCeti.WithMetric.inner_def y a b).symm
  have h2 : ∀ u v : TangentSpace 𝓘(ℝ, E n) x,
      (leviCivitaConnection 𝓘(ℝ, E n) (E n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E n)) x u v =
      (leviCivitaConnection 𝓘(ℝ, E n) (TauCeti.WithMetric G.riem)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E n))
        (TauCeti.WithMetric.toWithMetric G.riem x) u v := by
    intro u v
    have := sectionalCurvature_mfderiv hiso (TauCeti.WithMetric.toWithMetric G.riem x) u v
    have e1 := TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := G.riem)
      (TauCeti.WithMetric.toWithMetric G.riem x) u
    have e2 := TauCeti.WithMetric.mfderiv_ofWithMetric_apply (g := G.riem)
      (TauCeti.WithMetric.toWithMetric G.riem x) v
    rw [e1, e2] at this
    exact this
  rw [← h2 X Y]
  have hsc : ∀ u v : TangentSpace 𝓘(ℝ, E n) x,
      (leviCivitaConnection 𝓘(ℝ, E n) (E n)).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E n)) x u v =
      inner ℝ ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).curvatureTensor x u v v) u /
        (Matrix.gram ℝ ![u, v]).det := fun u v => by
    rw [CovariantDerivative.sectionalCurvature_apply]
  have hin : ∀ (y : E n) (a b : TangentSpace 𝓘(ℝ, E n) y),
      @inner ℝ (TangentSpace 𝓘(ℝ, E n) y) _ a b = gIn G.g y (a : E n) (b : E n) :=
    fun y a b => G.riem_inner y a b
  have key : ∀ u v : TangentSpace 𝓘(ℝ, E n) x,
      inner ℝ ((leviCivitaConnection 𝓘(ℝ, E n) (E n)).curvatureTensor x u v v) u /
        (Matrix.gram ℝ ![u, v]).det = sec G.g x u v := by
    intro u v
    rw [Matrix.real_det_gram_fin_two, curv_model G x u v v]
    erw [hin, hin, hin, hin]
    rfl
  exact (hsc X Y).trans (key X Y)

end SecFinal

end LocalCalderon.Thm21.Geom
