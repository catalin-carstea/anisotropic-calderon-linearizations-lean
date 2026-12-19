module

public import Proof.LocalCalderon.GlobalG11G8Pack

@[expose] public section
noncomputable section
namespace LocalCalderon.G8
open Set MeasureTheory Filter TopologicalSpace TauCeti LocalCalderon.G6
open scoped InnerProductSpace Matrix
variable {n : ℕ} [NeZero n]

/-- Matrices act on the Euclidean chart space via its coordinate basis. -/
def matrixCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (E n →L[ℝ] E n) :=
  (Matrix.toEuclideanLin.trans
    LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

omit [NeZero n] in
theorem matrixCLM_apply (a : Matrix (Fin n) (Fin n) ℝ) (v : E n) (i : Fin n) :
    matrixCLM a v i = ∑ j, a i j * v j := by
  change (WithLp.ofLp (Matrix.toEuclideanLin a v)) i = _
  rw [Matrix.ofLp_toLpLin]
  rfl

theorem matrixCLM_trace (a : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → Fin n → E n → ℝ) (x : E n) :
    traceCLM ℝ (E n) (matrixCLM a ∘L hessOf w x) = ∑ i, ∑ j, a i j * w j i x := by
  rw [traceCLM_apply, LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis]
  change matrixCLM a (hessOf w x (axis i)) i = _
  rw [matrixCLM_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [hessOf_apply_axis_coord]

theorem matrixCLM_elliptic {a : Matrix (Fin n) (Fin n) ℝ} (ha : a.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ v : E n, lam * ‖v‖ ^ 2 ≤ ⟪matrixCLM a v, v⟫_ℝ := by
  let Q : E n → ℝ := fun v => ⟪matrixCLM a v, v⟫_ℝ
  have hQc : Continuous Q := (matrixCLM a).continuous.inner continuous_id
  have hQp (v : E n) (hv : v ≠ 0) : 0 < Q v := by
    change 0 < ⟪Matrix.toEuclideanLin a v, v⟫_ℝ
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin]
    simpa [dotProduct_comm] using ha.dotProduct_mulVec_pos (fun h => hv (WithLp.ofLp_injective 2 h))
  have hs : (_root_.Metric.sphere (0 : E n) 1).Nonempty :=
    ⟨axis 0, mem_sphere_zero_iff_norm.2 (by simp [axis])⟩
  obtain ⟨e, hes, hem⟩ := (isCompact_sphere (0 : E n) 1).exists_isMinOn hs hQc.continuousOn
  have hen : ‖e‖ = 1 := mem_sphere_zero_iff_norm.1 hes
  have he0 : e ≠ 0 := by intro he; simp [he] at hen
  refine ⟨Q e, hQp e he0, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hvs : ‖v‖⁻¹ • v ∈ _root_.Metric.sphere (0 : E n) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hle : Q e ≤ Q (‖v‖⁻¹ • v) := hem hvs
  have heq : Q (‖v‖⁻¹ • v) = ‖v‖⁻¹ ^ 2 * Q v := by
    dsimp [Q]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [heq] at hle
  calc
    Q e * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ ^ 2 * Q v) * ‖v‖ ^ 2 := by gcongr
    _ = Q v := by field_simp

end LocalCalderon.G8
