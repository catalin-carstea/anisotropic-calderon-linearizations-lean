module

public import Proof.LocalCalderon.LemCubicCompact
public import Proof.LocalCalderon.Geometry
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Matrix

variable {n : ℕ}

/-- Bounded matrices whose quadratic form has the indicated lower bound. -/
def cubicMetricFamily (R c : ℝ) : Set (Fin n → Fin n → ℝ) :=
  {G | ‖G‖ ≤ R ∧ ∀ v : E n, c * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, G i j * v i * v j}

/-- The bounded elliptic metric family is compact, including nonsymmetric matrices. -/
theorem cubicMetricFamily_compact (R c : ℝ) : IsCompact (cubicMetricFamily (n := n) R c) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · have h : cubicMetricFamily (n := n) R c =
        {G | ‖G‖ ≤ R} ∩ ⋂ v : E n,
          {G | c * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, G i j * v i * v j} := by
      ext G
      simp [cubicMetricFamily]
    rw [h]
    apply IsClosed.inter (isClosed_le continuous_norm continuous_const)
    apply isClosed_iInter
    intro v
    apply isClosed_le continuous_const
    apply continuous_finsetSum
    intro i hi
    apply continuous_finsetSum
    intro j hj
    have hv : Continuous (fun G : Fin n → Fin n → ℝ => G i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hv.mul_const (v i)).mul_const (v j)
  · apply isBounded_iff_forall_norm_le.mpr
    exact ⟨R, fun G hG => hG.1⟩

/-- The symmetric part of an elliptic (possibly nonsymmetric) matrix is positive definite. -/
theorem cubicMetricFamily_posDef (R c : ℝ) (hc : 0 < c)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G ∈ cubicMetricFamily (n := n) R c) :
    (G + Gᵀ).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, add_comm]
  · intro x hx
    let v : E n := WithLp.toLp 2 x
    have hv : v ≠ 0 := by
      intro hv0
      apply hx
      have hh := congrArg (fun w : E n => WithLp.ofLp w) hv0
      simpa [v] using hh
    have hl := hG.2 v
    have hpos : 0 < c * ‖v‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.mpr hv) _)
    have hquad : (star x ⬝ᵥ ((G + Gᵀ) *ᵥ x)) =
        2 * (∑ i, ∑ j, G i j * v i * v j) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.transpose_apply,
        star_trivial, mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      have hswap : (∑ i, ∑ j, x i * G j i * x j) =
          ∑ i, ∑ j, x i * G i j * x j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      simp only [← mul_assoc]
      rw [hswap]
      simp only [v, WithLp.ofLp_toLp, ← Finset.mul_sum]
      simp_rw [show ∀ a b d : ℝ, a * b * d = b * a * d by intros; ring]
      ring_nf
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hquad]
    linarith

/-- A positive definite real matrix has an invertible real square-root factor. -/
theorem cubic_posDef_factor (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A ∧ Aᵀ * A = S := by
  open scoped MatrixOrder in
  let A := CFC.sqrt S
  have ha : IsUnit A := by
    open scoped MatrixOrder in
    exact (hS.isStrictlyPositive.sqrt S).isUnit
  have ht : Aᵀ = A := by
    open scoped MatrixOrder in
    have hherm := (CFC.sqrt_nonneg S).posSemidef.isHermitian
    change (CFC.sqrt S)ᴴ = CFC.sqrt S at hherm
    ext i j
    have hh := congrFun (congrFun hherm i) j
    simpa [A, Matrix.conjTranspose_apply, Matrix.transpose_apply] using hh
  refine ⟨A, ha, ?_⟩
  rw [ht]
  open scoped MatrixOrder in
  exact CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg

end LocalCalderon.Thm21.Geom
