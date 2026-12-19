module

public import Proof.LocalCalderon.Geometry
public import Proof.LocalCalderon.Frames
import Mathlib

/-! # Pure algebra for the gauge change of the Green integrand -/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
namespace LocalCalderon
open Matrix

/-- The contraction of two vectors against a real symmetric matrix `H` (read in `ℂ`). -/
def Bm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℂ) : ℂ :=
  α ⬝ᵥ ((H.map (fun r : ℝ => (r : ℂ))) *ᵥ β)

theorem Bm_symm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : Hᵀ = H) (α β : Fin n → ℂ) :
    Bm H α β = Bm H β α := by
  unfold Bm
  have : (H.map (fun r : ℝ => (r : ℂ)))ᵀ = H.map (fun r : ℝ => (r : ℂ)) := by
    ext i j; simpa using congrArg (fun K : Matrix _ _ ℝ => (K i j : ℂ)) hH
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, this, dotProduct_comm]

/-- The core identity: completing the weight `c⁻¹` against the gradient direction. -/
theorem alg_core {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : Hᵀ = H)
    (a A d b : Fin n → ℂ) (u w c : ℂ) :
    Bm H (a + (Complex.I * u) • A - (u / c) • d) (b - (Complex.I * w) • A - (w / c) • d) =
      Bm H (a + (Complex.I * u) • A) (b - (Complex.I * w) • A)
        - (w / c) * Bm H (a + (Complex.I * u) • A) d
        - (u / c) * Bm H (b - (Complex.I * w) • A) d
        + (u / c) * (w / c) * Bm H d d := by
  have e1 := Bm_symm H hH d b
  have e2 := Bm_symm H hH d A
  have e3 := Bm_symm H hH d a
  simp only [Bm] at e1 e2 e3
  simp only [Bm, sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_add,
    dotProduct_smul, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul, e1, e2, e3]
  ring

theorem Bm_inv_eq_sum {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℂ) :
    Bm G⁻¹ α β = ∑ i, ∑ j, (((G⁻¹ i j : ℝ)) : ℂ) * α i * β j := by
  unfold Bm
  rw [sum_sum_eq_dotProduct, inv_map_ofReal]

/-- Transformation of the inverse-Gram contraction under a linear change `Q` of the frame. -/
theorem Bm_inv_transform {n : ℕ} (G' G Q : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (hlam : lam ≠ 0)
    (hQ : Qᵀ * G' * Q = lam • G) (hG : IsUnit G.det) (a b : Fin n → ℂ) :
    Bm G'⁻¹ a b = ((lam : ℝ) : ℂ)⁻¹ *
      Bm G⁻¹ ((Q.map (fun r : ℝ => (r : ℂ)))ᵀ *ᵥ a) ((Q.map (fun r : ℝ => (r : ℂ)))ᵀ *ᵥ b) := by
  set f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℂ := fun A => A.map (fun r : ℝ => (r : ℂ))
    with hf
  have hfm : ∀ A B : Matrix (Fin n) (Fin n) ℝ, f (A * B) = f A * f B := fun A B =>
    (Complex.ofRealHom.mapMatrix.map_mul A B)
  have hdet : ∀ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det → IsUnit (f A).det := fun A hA => by
    have : (f A).det = ((A.det : ℝ) : ℂ) := (Complex.ofRealHom.map_det A).symm
    rw [this]; exact hA.map Complex.ofRealHom
  have hQdet : IsUnit Q.det := by
    have h1 : IsUnit (Qᵀ * G' * Q).det := by
      rw [hQ, det_smul]
      exact ((IsUnit.mk0 lam hlam).pow _).mul hG
    rw [det_mul] at h1
    exact isUnit_of_mul_isUnit_right h1
  have hcc := contraction_change G' Q hQdet a b
  simp only at hcc
  have hfG : IsUnit (f G).det := hdet G hG
  have hfinv : (f (Qᵀ * G' * Q))⁻¹ = ((lam : ℂ)⁻¹) • (f G)⁻¹ := by
    rw [hQ]
    have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
    have : f (lam • G) = (lam : ℂ) • f G := by
      ext i j; simp [hf]
    rw [this]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hl, one_smul,
      Matrix.mul_nonsing_inv _ hfG]
  rw [hfinv] at hcc
  unfold Bm
  rw [inv_map_ofReal G', inv_map_ofReal G, ← hcc]
  have hT : (Q.map (fun r : ℝ => (r : ℂ)))ᵀ = Qᵀ.map (fun r : ℝ => (r : ℂ)) := by
    ext i j; simp
  rw [hT]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hf]

section Manifold

open Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- Transformation of the inverse-Gram contraction of two forms under a conformal linear map. -/
theorem contraction_conformal (g : Metric n M) (g' : Metric n N) (x : M) (y : N)
    (L : TangentSpace (𝓡∂ n) x →L[ℝ] TangentSpace (𝓡∂ n) y) (lam : ℝ) (hlam : 0 < lam)
    (h : ∀ v w : TangentSpace (𝓡∂ n) x, g'.inner y (L v) (L w) = lam * g.inner x v w)
    (α β : TangentSpace (𝓡∂ n) y →L[ℝ] ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, (((gram g' y)⁻¹ i j : ℝ) : ℂ) * α (basisAt y i) * β (basisAt y j)) =
      ((lam : ℝ) : ℂ)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (α.comp L) (basisAt x i) * (β.comp L) (basisAt x j) := by
  set Q : Matrix (Fin n) (Fin n) ℝ := fun i k => (toE (L (basisAt x k))) i with hQ
  have hL : ∀ k, L (basisAt x k) = ∑ i, Q i k • basisAt y i := fun k => eq_sum_basisAt y _
  have hGram : Qᵀ * gram g' y * Q = lam • gram g x := by
    ext k l
    have h1 := h (basisAt x k) (basisAt x l)
    rw [hL k, hL l, inner_sum_basisAt] at h1
    rw [Matrix.smul_apply, smul_eq_mul]
    show _ = lam * g.inner x (basisAt x k) (basisAt x l)
    rw [← h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hform : ∀ γ : TangentSpace (𝓡∂ n) y →L[ℝ] ℂ, (fun k => (γ.comp L) (basisAt x k)) =
      ((Q.map (fun r : ℝ => (r : ℂ)))ᵀ *ᵥ (fun i => γ (basisAt y i))) := by
    intro γ
    ext k
    simp only [ContinuousLinearMap.comp_apply]
    rw [hL k, map_sum]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, map_smul,
      Complex.real_smul]
  have := Bm_inv_transform (gram g' y) (gram g x) Q lam hlam.ne' hGram (isUnit_det_gram g x)
    (fun i => α (basisAt y i)) (fun i => β (basisAt y i))
  rw [← hform, ← hform] at this
  rw [Bm_inv_eq_sum, Bm_inv_eq_sum] at this
  exact this

end Manifold

end LocalCalderon
