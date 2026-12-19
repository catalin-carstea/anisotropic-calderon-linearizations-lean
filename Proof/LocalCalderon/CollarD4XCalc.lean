module

public import Proof.LocalCalderon.CollarD4BG
import Proof.LocalCalderon.CollarBGUHessianTaylor
import Mathlib

/-! # D4: coordinate calculus under the affine rescaling `ξ = b (x - y)`

If `h x = (a²)⁻¹ k (b (x - y))` and `f x = F (b (x - y))`, then first and second coordinate
derivatives pick up `b`, `b²`, the Christoffel symbols pick up `b`, the covariant Hessian picks
up `b²`, and gradient/Laplacian scale accordingly. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Filter Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- The affine rescaling map. -/
def aff (y : E n) (b : ℝ) (x : E n) : E n := b • (x - y)

theorem hasFDerivAt_aff (y : E n) (b : ℝ) (x : E n) :
    HasFDerivAt (aff y b) (b • ContinuousLinearMap.id ℝ (E n)) x := by
  have := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul b
  exact this

theorem hasFDerivAt_comp_aff {F : E n → ℝ} {y x : E n} {b : ℝ}
    (hF : DifferentiableAt ℝ F (aff y b x)) :
    HasFDerivAt (fun z => F (aff y b z)) (b • fderiv ℝ F (aff y b x)) x := by
  have := hF.hasFDerivAt.comp x (hasFDerivAt_aff y b x)
  refine this.congr_fderiv ?_
  ext v
  simp

theorem continuous_aff (y : E n) (b : ℝ) : Continuous (aff y b) := by
  unfold aff; fun_prop

theorem d1_aff {F : E n → ℝ} {y x : E n} {b : ℝ} (hF : DifferentiableAt ℝ F (aff y b x))
    (i : Fin n) : d1 (fun z => F (aff y b z)) i x = b * d1 F i (aff y b x) := by
  unfold d1
  rw [(hasFDerivAt_comp_aff hF).fderiv]
  simp [smul_eq_mul]

theorem d1_aff_eventually {F : E n → ℝ} {y x : E n} {b : ℝ}
    (hF : ∀ᶠ ξ in 𝓝 (aff y b x), DifferentiableAt ℝ F ξ) (j : Fin n) :
    (fun z => d1 (fun z => F (aff y b z)) j z) =ᶠ[𝓝 x]
      fun z => b * d1 F j (aff y b z) := by
  have hc : Tendsto (aff y b) (𝓝 x) (𝓝 (aff y b x)) := (continuous_aff y b).continuousAt
  filter_upwards [hc.eventually hF] with z hz
  exact d1_aff hz j

theorem d2_aff {F : E n → ℝ} {y x : E n} {b : ℝ} (hF : ContDiffAt ℝ 2 F (aff y b x))
    (i j : Fin n) :
    d2 (fun z => F (aff y b z)) i j x = b ^ 2 * d2 F i j (aff y b x) := by
  have hd : ∀ᶠ ξ in 𝓝 (aff y b x), DifferentiableAt ℝ F ξ :=
    (hF.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hG : DifferentiableAt ℝ (fun z => d1 F j z) (aff y b x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  change fderiv ℝ (fun z => d1 (fun z => F (aff y b z)) j z) x (axis i) = _
  rw [(d1_aff_eventually hd j).fderiv_eq]
  have hcomp := (hasFDerivAt_comp_aff hG).const_mul b
  rw [hcomp.fderiv]
  unfold d2 d1
  simp
  ring

theorem inv_smul_field (c : ℝ) (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · let _ : Invertible c := invertibleOfNonzero hc
    rw [Matrix.inv_smul A c hA, invOf_eq_inv]
  · have hA' : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul]
      intro h
      exact hA (IsUnit.mul_iff.mp h).2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hA', Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

/-- Rescaled metric relation. -/
def IsRescale (h k : MetricField n) (y : E n) (a b : ℝ) : Prop :=
  ∀ x, h x = (a ^ 2)⁻¹ • k (aff y b x)

theorem christoffel_rescale {h k : MetricField n} {y : E n} {a b : ℝ} (ha : a ≠ 0)
    (hr : IsRescale h k y a b) {x : E n}
    (hk : ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff y b x)) (m i j : Fin n) :
    christoffel h x m i j = b * christoffel k (aff y b x) m i j := by
  have hfun : ∀ i l, (fun z => h z i l) = fun z => (a ^ 2)⁻¹ * k (aff y b z) i l := by
    intro i l; funext z; rw [hr z]; rfl
  have hd : ∀ c i l, d1 (fun z => h z i l) c x = (a ^ 2)⁻¹ * (b * d1 (fun ξ => k ξ i l) c
      (aff y b x)) := by
    intro c i l
    rw [hfun]
    unfold d1
    rw [((hasFDerivAt_comp_aff (hk i l)).const_mul (a ^ 2)⁻¹).fderiv]
    simp [smul_eq_mul]
  have hinv : (h x)⁻¹ = (a ^ 2) • (k (aff y b x))⁻¹ := by
    rw [hr x, inv_smul_field _ (inv_ne_zero (pow_ne_zero 2 ha)), inv_inv]
  unfold christoffel
  simp only [hd, hinv, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

theorem covHess_rescale {h k : MetricField n} {y : E n} {a b : ℝ} (ha : a ≠ 0)
    (hr : IsRescale h k y a b) {x : E n}
    (hk : ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff y b x))
    {F : E n → ℝ} (hF : ContDiffAt ℝ 2 F (aff y b x)) (v w : Fin n → ℝ) :
    covHess h (fun z => F (aff y b z)) x v w = b ^ 2 * covHess k F (aff y b x) v w := by
  have hd1 : DifferentiableAt ℝ F (aff y b x) := hF.differentiableAt (by norm_num)
  unfold covHess
  simp only [d2_aff hF, d1_aff hd1, christoffel_rescale ha hr hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : ∑ l, b * christoffel k (aff y b x) l i j * (b * d1 F l (aff y b x)) =
      b ^ 2 * ∑ l, christoffel k (aff y b x) l i j * d1 F l (aff y b x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]; ring

theorem gInner_rescale {h k : MetricField n} {y : E n} {a b : ℝ}
    (hr : IsRescale h k y a b) (x : E n) (u v : Fin n → ℝ) :
    gInner h x u v = (a ^ 2)⁻¹ * gInner k (aff y b x) u v := by
  unfold gInner
  rw [hr x]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gradVec_rescale {h k : MetricField n} {y : E n} {a b : ℝ} (ha : a ≠ 0)
    (hr : IsRescale h k y a b) {x : E n}
    {F : E n → ℝ} (hF : DifferentiableAt ℝ F (aff y b x)) :
    gradVec h (fun z => F (aff y b z)) x = (a ^ 2 * b) • gradVec k F (aff y b x) := by
  have hinv : (h x)⁻¹ = (a ^ 2) • (k (aff y b x))⁻¹ := by
    rw [hr x, inv_smul_field _ (inv_ne_zero (pow_ne_zero 2 ha)), inv_inv]
  funext m
  simp only [gradVec, d1_aff hF, hinv, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- Laplacian `Δ_g`. -/
theorem lap_rescale {h k : MetricField n} {y : E n} {a b : ℝ} (ha : a ≠ 0)
    (hr : IsRescale h k y a b) {x : E n}
    (hk : ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff y b x))
    {F : E n → ℝ} (hF : ContDiffAt ℝ 2 F (aff y b x)) :
    lap h (fun z => F (aff y b z)) x = a ^ 2 * b ^ 2 * lap k F (aff y b x) := by
  have hinv : (h x)⁻¹ = (a ^ 2) • (k (aff y b x))⁻¹ := by
    rw [hr x, inv_smul_field _ (inv_ne_zero (pow_ne_zero 2 ha)), inv_inv]
  unfold lap
  simp only [covHess_rescale ha hr hk hF, hinv, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end LocalCalderon.Thm21.Geom.D4X
