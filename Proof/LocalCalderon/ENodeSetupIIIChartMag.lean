module

public import Proof.LocalCalderon.ENodeSetupIIIChart
import Proof.LocalCalderon.GlobalPatchG3Alg
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom

open Matrix Set Filter
open scoped ContDiff Topology
variable {n : ℕ}

theorem chart_axis (e : E n ≃L[ℝ] E n) (i : Fin n) :
    e (axis i) = ∑ j, chartMatrix e j i • (axis j : E n) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have h := b.sum_repr (e (axis i))
  rw [← h]
  congr 1
  funext j
  rw [chartMatrix_apply]
  simp [b, axis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

theorem chart_d1 (e : E n ≃L[ℝ] E n) {f : E n → ℂ} {x : E n}
    (hf : DifferentiableAt ℝ f (e x)) (i : Fin n) :
    d1 (f ∘ e) i x = ∑ j, (chartMatrix e j i : ℂ) * d1 f j (e x) := by
  change fderiv ℝ (f ∘ e) x (axis i) = _
  have hd := (hf.hasFDerivAt.comp x e.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hd]
  change fderiv ℝ f (e x) (e (axis i)) = _
  rw [chart_axis]
  simp only [map_sum, map_smul, Complex.real_smul, d1]

/-- Pullback of the coordinate components of a complex-valued one-form. -/
def linearPullPotential (e : E n ≃L[ℝ] E n) (A : E n → Fin n → ℂ) (x : E n) :
    Fin n → ℂ :=
  (cplx (chartMatrix e))ᵀ *ᵥ A (e x)

theorem linearPullPotential_apply (e : E n ≃L[ℝ] E n) (A : E n → Fin n → ℂ)
    (x : E n) (i : Fin n) :
    linearPullPotential e A x i = ∑ j, (chartMatrix e j i : ℂ) * A (e x) j := rfl

theorem linearPullPotential_smooth (e : E n ≃L[ℝ] E n) {U : Set (E n)}
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x => linearPullPotential e A x i) (e ⁻¹' U) := by
  simp only [linearPullPotential_apply]
  apply ContDiffOn.sum
  intro j _
  exact contDiffOn_const.mul ((hA j).comp e.contDiff.contDiffOn fun _ hx => hx)

theorem chart_cplx_mul_symm (e : E n ≃L[ℝ] E n) :
    cplx (chartMatrix e) * cplx (chartMatrix e.symm) = 1 := by
  change (chartMatrix e).map Complex.ofRealHom * (chartMatrix e.symm).map Complex.ofRealHom = _
  rw [← Matrix.map_mul, chartMatrix_mul_symm, Matrix.map_one] <;> simp

theorem chart_cplx_Dg (e : E n ≃L[ℝ] E n) (g : MetricField n) (x : E n) :
    cplx (Dg (linearPullMetric e g) x) = ((|(chartMatrix e).det| : ℝ) : ℂ) •
      (cplx (chartMatrix e.symm) * cplx (Dg g (e x)) * (cplx (chartMatrix e.symm))ᵀ) := by
  rw [linearPull_Dg]
  change Matrix.map ((|(chartMatrix e).det| : ℝ) •
    (chartMatrix e.symm * Dg g (e x) * (chartMatrix e.symm)ᵀ)) Complex.ofRealHom = _
  rw [Matrix.map_smul, Matrix.map_mul, Matrix.map_mul]
  · ext i j
    rfl
  · intro z
    simp [smul_eq_mul, Complex.real_smul]

private theorem chart_contract (e : E n ≃L[ℝ] E n) (F : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ k, (chartMatrix e j i : ℂ) * (chartMatrix e.symm i k : ℂ) * F j k) =
      ∑ j, F j j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have h (k : Fin n) : (∑ i, (chartMatrix e j i : ℂ) * (chartMatrix e.symm i k : ℂ)) =
      (1 : Matrix (Fin n) (Fin n) ℂ) j k := by
    exact congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j k) (chart_cplx_mul_symm e)
  simp [h, Matrix.one_apply]

/-- Covariant first derivatives in the formula for the magnetic operator. -/
private def covector (A : E n → Fin n → ℂ) (u : E n → ℂ) (x : E n) (i : Fin n) : ℂ :=
  d1 u i x + Complex.I * A x i * u x

private def flux (g : MetricField n) (A : E n → Fin n → ℂ) (u : E n → ℂ) (x : E n) :
    Fin n → ℂ := cplx (Dg g x) *ᵥ covector A u x

private theorem covector_pull (e : E n ≃L[ℝ] E n) (A : E n → Fin n → ℂ)
    {u : E n → ℂ} {x : E n} (hu : DifferentiableAt ℝ u (e x)) :
    covector (linearPullPotential e A) (u ∘ e) x =
      (cplx (chartMatrix e))ᵀ *ᵥ covector A u (e x) := by
  funext i
  simp only [covector, chart_d1 e hu, linearPullPotential_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, cplx, Matrix.map_apply, Function.comp_apply, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem flux_pull (e : E n ≃L[ℝ] E n) (g : MetricField n) (A : E n → Fin n → ℂ)
    {u : E n → ℂ} {x : E n} (hu : DifferentiableAt ℝ u (e x)) :
    flux (linearPullMetric e g) (linearPullPotential e A) (u ∘ e) x =
      ((|(chartMatrix e).det| : ℝ) : ℂ) •
      (cplx (chartMatrix e.symm) *ᵥ flux g A u (e x)) := by
  simp only [flux, covector_pull e A hu, chart_cplx_Dg, Matrix.mulVec_mulVec]
  rw [Matrix.smul_mul, mul_assoc, ← Matrix.transpose_mul, chart_cplx_mul_symm e,
    Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mulVec]

private theorem flux_differentiable {U : Set (E n)} (hU : IsOpen U) {g : MetricField n}
    (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) {x : E n} (hx : x ∈ U) (j : Fin n) :
    DifferentiableAt ℝ (fun y => flux g A u y j) x := by
  have hN := hU.mem_nhds hx
  have hu' := hu.contDiffAt hN
  have hdu := (hu'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simp only [flux, Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, covector]
  apply DifferentiableAt.fun_sum
  intro k _
  apply DifferentiableAt.mul
  · exact ((contDiffOn_Dg_cplx hg j k).contDiffAt hN).differentiableAt (by simp)
  · exact (hdu.clm_apply (differentiableAt_const _)).add
      (((differentiableAt_const _).mul (((hA k).contDiffAt hN).differentiableAt (by simp))).mul
        (hu'.differentiableAt (by simp)))

private theorem chart_flux_div (e : E n ≃L[ℝ] E n) (A F : E n → Fin n → ℂ)
    {x : E n} (hF : ∀ j, DifferentiableAt ℝ (fun y => F y j) (e x)) :
    (∑ i, (d1 (fun z => (cplx (chartMatrix e.symm) *ᵥ F (e z)) i) i x +
      Complex.I * linearPullPotential e A x i *
        (cplx (chartMatrix e.symm) *ᵥ F (e x)) i)) =
      ∑ j, (d1 (fun y => F y j) j (e x) + Complex.I * A (e x) j * F (e x) j) := by
  have hd (i : Fin n) : d1 (fun z => (cplx (chartMatrix e.symm) *ᵥ F (e z)) i) i x =
      ∑ k, (chartMatrix e.symm i k : ℂ) *
        ∑ j, (chartMatrix e j i : ℂ) * d1 (fun y => F y k) j (e x) := by
    simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply]
    rw [d1_sum Finset.univ (f := fun k z => (chartMatrix e.symm i k : ℂ) * F (e z) k)
      (fun k _ => (differentiableAt_const _).mul ((hF k).comp x e.differentiableAt))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [d1_const_mul]
    congr 1
    exact chart_d1 e (hF k) i
  calc
    _ = ∑ i, ∑ j, ∑ k, (chartMatrix e j i : ℂ) * (chartMatrix e.symm i k : ℂ) *
      (d1 (fun y => F y k) j (e x) + Complex.I * A (e x) j * F (e x) k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd i]
        simp only [linearPullPotential_apply, Matrix.mulVec, dotProduct, cplx, Matrix.map_apply,
          mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => by ring
    _ = _ := chart_contract e _

/-- Magnetic application under a common invertible linear chart change. -/
theorem magOp_app_linearPull (e : E n ≃L[ℝ] E n) {U : Set (E n)} (hU : IsOpen U)
    {g : MetricField n} (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U) (q : E n → ℂ)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) {x : E n} (hx : e x ∈ U) :
    (magOp (linearPullMetric e g) (linearPullPotential e A) (q ∘ e)).app (u ∘ e) x =
      ((|(chartMatrix e).det| : ℝ) : ℂ) * (magOp g A q).app u (e x) := by
  let V := e ⁻¹' U
  let c : ℂ := ((|(chartMatrix e).det| : ℝ) : ℂ)
  have hV : IsOpen V := hU.preimage e.continuous
  have hUV : MapsTo e V U := fun _ h => h
  have hdiff : ∀ y ∈ V, DifferentiableAt ℝ u (e y) := fun y hy =>
    (hu.contDiffAt (hU.mem_nhds (hUV hy))).differentiableAt (by simp)
  have hflux (i : Fin n) : (fun z => flux (linearPullMetric e g) (linearPullPotential e A)
        (u ∘ e) z i) =ᶠ[𝓝 x]
      (fun z => c * (cplx (chartMatrix e.symm) *ᵥ flux g A u (e z)) i) := by
    filter_upwards [hV.mem_nhds (show x ∈ V from hx)] with y hy
    exact congrFun (flux_pull e g A (hdiff y hy)) i
  rw [magOp_app_eq V hV _ (linearPullMetric_elliptic hg e) _ (linearPullPotential_smooth e hA)
    _ _ (hu.comp e.contDiff.contDiffOn hUV) _ hx,
    magOp_app_eq U hU _ hg _ hA _ _ hu _ hx]
  change -(∑ i, (d1 (fun z => flux (linearPullMetric e g) (linearPullPotential e A)
      (u ∘ e) z i) i x + Complex.I * linearPullPotential e A x i *
        flux (linearPullMetric e g) (linearPullPotential e A) (u ∘ e) x i)) +
    (Jg (linearPullMetric e g) x : ℂ) * q (e x) * u (e x) =
    c * (-(∑ j, (d1 (fun y => flux g A u y j) j (e x) +
      Complex.I * A (e x) j * flux g A u (e x) j)) + (Jg g (e x) : ℂ) * q (e x) * u (e x))
  have hsum : (∑ i, (d1 (fun z => flux (linearPullMetric e g) (linearPullPotential e A)
      (u ∘ e) z i) i x + Complex.I * linearPullPotential e A x i *
        flux (linearPullMetric e g) (linearPullPotential e A) (u ∘ e) x i)) =
      c * (∑ j, (d1 (fun y => flux g A u y j) j (e x) +
        Complex.I * A (e x) j * flux g A u (e x) j)) := by
    rw [← chart_flux_div e A (flux g A u) (flux_differentiable hU hg hA hu hx), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : d1 (fun z => flux (linearPullMetric e g) (linearPullPotential e A) (u ∘ e) z i) i x =
        d1 (fun z => c * (cplx (chartMatrix e.symm) *ᵥ flux g A u (e z)) i) i x :=
      congrArg (fun D : E n →L[ℝ] ℂ => D (axis i)) (hflux i).fderiv_eq
    rw [hd, d1_const_mul, (hflux i).eq_of_nhds]
    ring
  rw [hsum, linearPull_Jg, Complex.ofReal_mul]
  dsimp [c]
  ring

theorem linearPullPotential_neg (e : E n ≃L[ℝ] E n) (A : E n → Fin n → ℂ) :
    linearPullPotential e (fun x i => -A x i) =
      fun x i => -linearPullPotential e A x i := by
  funext x i
  simp only [linearPullPotential_apply, mul_neg, Finset.sum_neg_distrib]

/-- The same change of coordinates for the formal transpose. -/
theorem magOp_appT_linearPull (e : E n ≃L[ℝ] E n) {U : Set (E n)} (hU : IsOpen U)
    {g : MetricField n} (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U) (q : E n → ℂ)
    {u : E n → ℂ} (hu : ContDiff ℝ ∞ u) {x : E n} (hx : e x ∈ U) :
    (magOp (linearPullMetric e g) (linearPullPotential e A) (q ∘ e)).appT (u ∘ e) x =
      ((|(chartMatrix e).det| : ℝ) : ℂ) * (magOp g A q).appT u (e x) := by
  rw [Global.GP.appT_magOp (hU.preimage e.continuous) (linearPullMetric_elliptic hg e)
    (linearPullPotential_smooth e hA) _ (hu.comp e.contDiff) (show x ∈ e ⁻¹' U from hx),
    Global.GP.appT_magOp hU hg hA q hu hx, ← linearPullPotential_neg]
  exact magOp_app_linearPull e hU hg (fun i => (hA i).neg) q hu.contDiffOn hx

end LocalCalderon.Thm21.Geom
