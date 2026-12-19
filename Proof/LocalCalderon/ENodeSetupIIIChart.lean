module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.CollarDefs
import Proof.LocalCalderon.CollarD4XTrace
import Proof.LocalCalderon.CollarD1CoreAsm1
import Mathlib
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Matrix Set TopologicalSpace
open scoped ContDiff
variable {n : ℕ}

private theorem toEuclideanLin_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    ((Matrix.toEuclideanLin A) x).ofLp = A *ᵥ x.ofLp := rfl

/-- A common real linear change of coordinates makes the central metric Euclidean and
sends the positive normal covector to a positive multiple of a prescribed coordinate. -/
theorem caseIII_linear_chart (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (d : E n →L[ℝ] ℝ) (hd : d ≠ 0) (k : Fin n) :
    ∃ (e : E n ≃L[ℝ] E n) (a : ℝ), 0 < a ∧
      (∀ x, d (e x) = a * x k) ∧
      ∀ x y, (e x).ofLp ⬝ᵥ (G *ᵥ (e y).ofLp) = inner ℝ x y := by
  obtain ⟨S, hS, hSS⟩ := D4X.sqrt_inv_exists G hG
  have hdG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hdS : IsUnit S.det := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    have h := congrArg Matrix.det hSS
    rw [Matrix.det_mul, he, zero_mul] at h
    exact hG.inv.det_pos.ne' h.symm
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdS
  have hS'inv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdS
  have hSGS : Sᵀ * G * S = 1 := by
    rw [hS]
    have h : (S * G * S) * S = 1 * S := by
      calc
        (S * G * S) * S = S * (G * (S * S)) := by simp only [mul_assoc]
        _ = 1 * S := by rw [hSS, Matrix.mul_nonsing_inv G hdG, mul_one, one_mul]
    simpa only [mul_assoc, hSinv, mul_one] using congrArg (· * S⁻¹) h
  let e₀ : E n ≃L[ℝ] E n :=
    { Matrix.toEuclideanLin S with
      invFun := Matrix.toEuclideanLin S⁻¹
      left_inv := fun x => by
        apply WithLp.ofLp_injective
        change (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S x)).ofLp = x.ofLp
        rw [toEuclideanLin_mulVec, toEuclideanLin_mulVec, Matrix.mulVec_mulVec,
          hS'inv, Matrix.one_mulVec]
      right_inv := fun x => by
        apply WithLp.ofLp_injective
        change (Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ x)).ofLp = x.ofLp
        rw [toEuclideanLin_mulVec, toEuclideanLin_mulVec, Matrix.mulVec_mulVec,
          hSinv, Matrix.one_mulVec]
      continuous_toFun := (Matrix.toEuclideanLin S).continuous_of_finiteDimensional
      continuous_invFun := (Matrix.toEuclideanLin S⁻¹).continuous_of_finiteDimensional }
  have he₀ (x y : E n) : (e₀ x).ofLp ⬝ᵥ (G *ᵥ (e₀ y).ofLp) = inner ℝ x y := by
    change ((Matrix.toEuclideanLin S) x).ofLp ⬝ᵥ
      (G *ᵥ ((Matrix.toEuclideanLin S) y).ofLp) = _
    rw [toEuclideanLin_mulVec, toEuclideanLin_mulVec,
      ← Matrix.vecMul_transpose S, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSGS,
      Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  let d₀ : E n →L[ℝ] ℝ := d.comp e₀.toContinuousLinearMap
  let v := (InnerProductSpace.toDual ℝ (E n)).symm d₀
  have hv : v ≠ 0 := by
    intro h
    apply hd
    ext x
    have he : inner ℝ v (e₀.symm x) = d₀ (e₀.symm x) :=
      InnerProductSpace.toDual_symm_apply
    simpa [h, d₀] using he.symm
  let w := ‖v‖ • (axis k : E n)
  have hw : ‖w‖ = ‖v‖ := by
    simp [w, norm_smul, Construct.norm_axis]
  let R := (ℝ ∙ (w - v))ᗮ.reflection
  have hR : R w = v := Submodule.reflection_sub hw
  refine ⟨R.toContinuousLinearEquiv.trans e₀, ‖v‖, norm_pos_iff.mpr hv, ?_, ?_⟩
  · intro x
    change d₀ (R x) = _
    rw [← InnerProductSpace.toDual_symm_apply (x := R x) (y := d₀)]
    change inner ℝ v (R x) = _
    rw [← hR, R.inner_map_map]
    change inner ℝ (‖v‖ • axis k) x = _
    rw [real_inner_smul_left, axis, EuclideanSpace.inner_single_left]
    simp [hw]
  · intro x y
    change (e₀ (R x)).ofLp ⬝ᵥ (G *ᵥ (e₀ (R y)).ofLp) = _
    rw [he₀, R.inner_map_map]

/-- Matrix of a linear change of coordinates in the standard Euclidean bases. -/
def chartMatrix (e : E n ≃L[ℝ] E n) : Matrix (Fin n) (Fin n) ℝ :=
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  LinearMap.toMatrix b b e.toLinearEquiv.toLinearMap

theorem chartMatrix_mulVec (e : E n ≃L[ℝ] E n) (x : E n) :
    chartMatrix e *ᵥ x.ofLp = (e x).ofLp := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  exact LinearMap.toMatrix_mulVec_repr b b e.toLinearEquiv.toLinearMap x

theorem chartMatrix_apply (e : E n ≃L[ℝ] E n) (i j : Fin n) :
    chartMatrix e i j = (e (axis j)).ofLp i := by
  rw [chartMatrix, LinearMap.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

theorem chartMatrix_mul_symm (e : E n ≃L[ℝ] E n) : chartMatrix e * chartMatrix e.symm = 1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change LinearMap.toMatrix b b _ * LinearMap.toMatrix b b _ = _
  rw [← LinearMap.toMatrix_comp]
  have h : e.toLinearEquiv.toLinearMap ∘ₗ e.symm.toLinearEquiv.toLinearMap =
      LinearMap.id := by ext1 x; exact e.apply_symm_apply x
  rw [h, LinearMap.toMatrix_id]

theorem chartMatrix_det_ne_zero (e : E n ≃L[ℝ] E n) : (chartMatrix e).det ≠ 0 := by
  have h := congrArg Matrix.det (chartMatrix_mul_symm e)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact left_ne_zero_of_mul (h.trans_ne one_ne_zero)

theorem chartMatrix_inv (e : E n ≃L[ℝ] E n) : (chartMatrix e)⁻¹ = chartMatrix e.symm := by
  have ht : IsUnit (chartMatrix e).det := isUnit_iff_ne_zero.mpr (chartMatrix_det_ne_zero e)
  calc
    (chartMatrix e)⁻¹ = (chartMatrix e)⁻¹ * (chartMatrix e * chartMatrix e.symm) := by
      rw [chartMatrix_mul_symm, mul_one]
    _ = chartMatrix e.symm := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ ht, one_mul]

/-- Pullback of the defining function and its open chart by a linear coordinate change. -/
def Interface.linearPull (I : Interface n) (e : E n ≃L[ℝ] E n) : Interface n where
  U := ⟨e ⁻¹' (I.U : Set (E n)), I.U.isOpen.preimage e.continuous⟩
  ρ := I.ρ ∘ e
  zero_mem := by simpa using I.zero_mem
  smooth := I.smooth.comp e.contDiff
  at_zero := by simp [I.at_zero]
  regular := by
    change fderiv ℝ (I.ρ ∘ e.toContinuousLinearMap) 0 ≠ 0
    rw [fderiv_comp 0 (I.smooth.differentiable (by simp)).differentiableAt
      e.toContinuousLinearMap.differentiableAt, e.toContinuousLinearMap.fderiv]
    change fderiv ℝ I.ρ (e 0) ∘SL e.toContinuousLinearMap ≠ 0
    rw [e.map_zero]
    intro h
    apply I.regular
    ext x
    have he := DFunLike.congr_fun h (e.symm x)
    simpa using he

theorem Interface.linearPull_W (I : Interface n) (e : E n ≃L[ℝ] E n) :
    (Interface.linearPull I e).W = e ⁻¹' I.W := rfl

/-- Pullback of a covariant metric by the constant derivative of the chart change. -/
def linearPullMetric (e : E n ≃L[ℝ] E n) (g : MetricField n) : MetricField n :=
  fun x => (chartMatrix e)ᵀ * g (e x) * chartMatrix e

theorem linearPullMetric_elliptic {U : Set (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) (e : E n ≃L[ℝ] E n) :
    SmoothElliptic (e ⁻¹' U) (linearPullMetric e g) := by
  constructor
  · intro i j
    simp only [linearPullMetric, Matrix.mul_apply]
    apply ContDiffOn.sum
    intro l _
    apply ContDiffOn.mul _ contDiffOn_const
    apply ContDiffOn.sum
    intro k _
    exact contDiffOn_const.mul ((hg.1 k l).comp e.contDiff.contDiffOn fun _ h => h)
  · intro x hx
    unfold linearPullMetric
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    refine (hg.2 (e x) hx).conjTranspose_mul_mul_same ?_
    intro v w h
    have he : (e (WithLp.toLp 2 v)).ofLp = (e (WithLp.toLp 2 w)).ofLp := by
      rw [← chartMatrix_mulVec, ← chartMatrix_mulVec]
      exact h
    exact congrArg WithLp.ofLp (e.injective (WithLp.ofLp_injective 2 he))

theorem linearPullMetric_center {G : Matrix (Fin n) (Fin n) ℝ} {e : E n ≃L[ℝ] E n}
    (he : ∀ x y, (e x).ofLp ⬝ᵥ (G *ᵥ (e y).ofLp) = inner ℝ x y)
    {g : MetricField n} (hg : g 0 = G) : linearPullMetric e g 0 = 1 := by
  ext i j
  have h := he (axis i) (axis j)
  rw [← chartMatrix_mulVec, ← chartMatrix_mulVec, ← Matrix.vecMul_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa [linearPullMetric, hg, axis, EuclideanSpace.inner_single_left,
    PiLp.single_apply, dotProduct, Matrix.mulVec, Matrix.one_apply] using h

theorem linearPull_Jg (e : E n ≃L[ℝ] E n) (g : MetricField n) (x : E n) :
    Jg (linearPullMetric e g) x = |(chartMatrix e).det| * Jg g (e x) := by
  simp only [Jg, linearPullMetric, Matrix.det_mul, Matrix.det_transpose]
  rw [mul_right_comm, ← pow_two, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem linearPull_Dg (e : E n ≃L[ℝ] E n) (g : MetricField n)
    (x : E n) :
    Dg (linearPullMetric e g) x = |(chartMatrix e).det| •
      (chartMatrix e.symm * Dg g (e x) * (chartMatrix e.symm)ᵀ) := by
  let M := chartMatrix e
  rw [Dg, linearPull_Jg]
  change (|M.det| * Jg g (e x)) • (Mᵀ * g (e x) * M)⁻¹ =
    |M.det| • (chartMatrix e.symm * (Jg g (e x) • (g (e x))⁻¹) * (chartMatrix e.symm)ᵀ)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    show M⁻¹ = chartMatrix e.symm from chartMatrix_inv e, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_assoc]

theorem caseIII_root_geometry (hn : 2 ≤ n) (I : Interface n) (g : MetricField n)
    (hg : SmoothElliptic I.U g) :
    ∃ e : E n ≃L[ℝ] E n,
      SmoothElliptic (Interface.linearPull I e).U (linearPullMetric e g) ∧
      linearPullMetric e g 0 = 1 ∧
      ∃ a > (0 : ℝ), ∀ x : E n,
        fderiv ℝ (Interface.linearPull I e).ρ 0 x = a * x ⟨n - 1, by omega⟩ := by
  obtain ⟨e, a, ha, hρ, hG⟩ := caseIII_linear_chart (g 0) (hg.2 _ I.zero_mem)
    (fderiv ℝ I.ρ 0) I.regular ⟨n - 1, by omega⟩
  refine ⟨e, linearPullMetric_elliptic hg e, linearPullMetric_center hG rfl, a, ha, fun x => ?_⟩
  change fderiv ℝ (I.ρ ∘ e.toContinuousLinearMap) 0 x = _
  rw [fderiv_comp 0 (I.smooth.differentiable (by simp)).differentiableAt
    e.toContinuousLinearMap.differentiableAt, e.toContinuousLinearMap.fderiv]
  change fderiv ℝ I.ρ (e 0) (e x) = _
  rw [e.map_zero]
  exact hρ x

end LocalCalderon.Thm21.Geom
