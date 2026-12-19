module

public import Proof.LocalCalderon.CollarD1FlowEikonal
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped BigOperators Matrix ContDiff
open LocalCalderon.Thm21

/-- A metric gradient contracts to the inverse-metric quadratic form on covectors. -/
theorem collar_gradient_contraction {n : ℕ} (g : MetricField n) (ψ : E n → ℝ)
    (x : E n) (hP : (g x).PosDef) :
    gInner g x (gradVec g ψ x) (gradVec g ψ x) =
      ∑ i, ∑ j, (g x)⁻¹ i j * d1 ψ i x * d1 ψ j x := by
  let A := g x
  let p : Fin n → ℝ := fun i => d1 ψ i x
  let w : Fin n → ℝ := gradVec g ψ x
  have hw : w = A⁻¹ *ᵥ p := by
    funext i; simp [w, A, p, gradVec, Matrix.mulVec, dotProduct]
  have hAw : A *ᵥ w = p := by
    rw [hw, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hP.isUnit), Matrix.one_mulVec]
  change gInner g x w w = _
  rw [D1.gInner_eq]
  change w ⬝ᵥ (A *ᵥ w) = _
  rw [hAw, hw]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The metric Hamiltonian at energy one half is the eikonal equation for any
function whose differential equals the momentum covector. -/
theorem collar_metric_energy_eikonal {n : ℕ} (g : MetricField n) (ψ : E n → ℝ)
    (ε lam : ℝ) (vert : Fin n) (x p : E n) (hP : (g (lam • x)).PosDef)
    (hp : ∀ i, d1 ψ i x = p i)
    (hE : collarMetricHamiltonian g ε vert (x, p, lam) = 1 / 2) :
    gInner (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) ψ x)
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) ψ x) = 1 := by
  let M : MetricField n := fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)
  have hMP : (M x).PosDef := hP.smul (Real.exp_pos _)
  have hunit : IsUnit (g (lam • x)).det := hP.det_pos.ne'.isUnit
  have hc : Real.exp (2 * ε * x vert) * Real.exp (-2 * (ε * x vert)) = 1 := by
    rw [← Real.exp_add]
    have h : 2 * ε * x vert + -2 * (ε * x vert) = 0 := by ring
    rw [h, Real.exp_zero]
  have hinv : (M x)⁻¹ = Real.exp (2 * ε * x vert) • (g (lam • x))⁻¹ := by
    apply Matrix.inv_eq_left_inv
    change (Real.exp (2 * ε * x vert) • (g (lam • x))⁻¹) *
      (Real.exp (-2 * (ε * x vert)) • g (lam • x)) = 1
    rw [smul_mul_smul_comm, Matrix.nonsing_inv_mul _ hunit, hc, one_smul]
  have hQ : (∑ i, ∑ j, (M x)⁻¹ i j * p i * p j) =
      2 * collarMetricHamiltonian g ε vert (x, p, lam) := by
    rw [hinv]
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, collarMetricHamiltonian]
    ring
  change gInner M x (gradVec M ψ x) (gradVec M ψ x) = 1
  rw [collar_gradient_contraction M ψ x hMP]
  simp_rw [hp]
  rw [hQ, hE]
  norm_num

/-- Eikonal identity for inverse time at a point of a characteristic chart. -/
theorem collar_inverse_time_eikonal {n : ℕ}
    (g : MetricField n) (ε lam : ℝ) (vert : Fin n) (x p : E n)
    (F G : E n × ℝ → E n × ℝ) (hF : DifferentiableAt ℝ F (G (x, lam)))
    (hG : DifferentiableAt ℝ G (x, lam))
    (hright : (fun z => F (G z)) =ᶠ[𝓝 (x, lam)] id)
    (hparam : (fun z => (G z).2) =ᶠ[𝓝 (x, lam)] fun z => z.2)
    (hpair : ∀ u : E n, inner ℝ p (fderiv ℝ F (G (x, lam)) (u, 0)).1 = u vert)
    (hP : (g (lam • x)).PosDef)
    (hE : collarMetricHamiltonian g ε vert (x, p, lam) = 1 / 2) :
    let ψ : E n → ℝ := fun z => (G (z, lam)).1 vert
    gInner (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) ψ x)
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) ψ x) = 1 := by
  let Φ : E n × ℝ → ℝ := fun z => (G z).1 vert
  let ψ : E n → ℝ := fun z => Φ (z, lam)
  have hΦ : DifferentiableAt ℝ Φ (x, lam) := by
    let V : (E n × ℝ) →L[ℝ] ℝ := (EuclideanSpace.proj vert).comp
      (ContinuousLinearMap.fst ℝ (E n) ℝ)
    exact (V.hasFDerivAt.comp (x, lam) hG.hasFDerivAt).differentiableAt
  have hdiff : ∀ i, d1 ψ i x = p i := by
    intro i
    rw [d1, fderiv_slice_apply hΦ]
    rw [collar_inverse_momentum vert F G (x, lam) p hF hG hright hparam hpair (axis i)]
    simp [axis, EuclideanSpace.inner_single_right]
  exact collar_metric_energy_eikonal g ψ ε lam vert x p hP hdiff hE

end LocalCalderon.Thm21.Geom.Construct
