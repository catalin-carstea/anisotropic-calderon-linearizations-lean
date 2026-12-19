module

public import Proof.LocalCalderon.Frames
public import Proof.LocalCalderon.Tensor
public import Proof.LocalCalderon.GlobalT1FormAlg
import Mathlib

/-! # B4, geometry: chart readings of `variation`

Reading `variation g k u v` at `e_p.symm y` in the chart frame of `p`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T1Form
open Set Finset Matrix
open scoped ContDiff Manifold Topology
open LocalCalderon

section MatrixLemmas
variable {n : ℕ}

theorem frame_inv (F Gp : Matrix (Fin n) (Fin n) ℝ) (hF : IsUnit F.det) :
    F * (Fᵀ * Gp * F)⁻¹ * Fᵀ = Gp⁻¹ := by
  have hFt : IsUnit Fᵀ.det := by rwa [det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc F * (F⁻¹ * (Gp⁻¹ * (Fᵀ)⁻¹)) * Fᵀ = (F * F⁻¹) * Gp⁻¹ * ((Fᵀ)⁻¹ * Fᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = Gp⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hF, Matrix.nonsing_inv_mul _ hFt]; simp

theorem sum_eq_trace (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, A i j * B i j = (A * Bᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem trace_change (F Gp K : Matrix (Fin n) (Fin n) ℝ) (hF : IsUnit F.det)
    (hKs : Kᵀ = K) :
    ∑ i, ∑ j, (Fᵀ * Gp * F)⁻¹ i j * (Fᵀ * K * F) i j = ∑ i, ∑ j, Gp⁻¹ i j * K i j := by
  rw [sum_eq_trace, sum_eq_trace]
  have hB : (Fᵀ * K * F)ᵀ = Fᵀ * K * F := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hKs, Matrix.mul_assoc]
  rw [hB, hKs]
  have := frame_inv F Gp hF
  calc ((Fᵀ * Gp * F)⁻¹ * (Fᵀ * K * F)).trace
      = (((Fᵀ * Gp * F)⁻¹ * Fᵀ * K) * F).trace := by simp only [Matrix.mul_assoc]
    _ = (F * ((Fᵀ * Gp * F)⁻¹ * Fᵀ * K)).trace := Matrix.trace_mul_comm _ _
    _ = ((F * (Fᵀ * Gp * F)⁻¹ * Fᵀ) * K).trace := by simp only [Matrix.mul_assoc]
    _ = (Gp⁻¹ * K).trace := by rw [this]

end MatrixLemmas

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

/-- The matrix of a bilinear tensor in the preferred basis. -/
def kmat (k : Tensor n M) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => k x (basisAt x i) (basisAt x j)

theorem tensorCoeff_eq (k : Tensor n M) (p : M) (y : E n) :
    (fun i j => tensorCoeff k p i j y) =
      (frameMatrix p y)ᵀ * kmat k ((extChartAt J p).symm y) * frameMatrix p y := by
  ext i j
  simp only [tensorCoeff, kmat, Matrix.mul_apply, Matrix.transpose_apply]
  rw [frame_eq_sum p y i, frame_eq_sum p y j]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem k_sum_basisAt (k : Tensor n M) (x : M) (c d : Fin n → ℝ) :
    k x (∑ i, c i • basisAt x i) (∑ l, d l • basisAt x l) =
      ∑ i, ∑ l, c i * d l * kmat k x i l := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, kmat,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- `du(fᵢ)` in terms of the preferred basis: `û = Fᵀ a`. -/
theorem du_frame (u : M → ℝ) (p : M) (y : E n) (j : Fin n) :
    (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u ((extChartAt J p).symm y) (frame p y j)) =
      ∑ k, frameMatrix p y k j *
        (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u ((extChartAt J p).symm y)
          (basisAt ((extChartAt J p).symm y) k)) := by
  rw [frame_eq_sum p y j]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ => rfl

theorem grad_eq_frame (g : Metric n M) (u : M → ℝ) (p : M) {y : E n}
    (hy : y ∈ (extChartAt J p).target) :
    grad g u ((extChartAt J p).symm y) =
      ∑ i, (∑ j, (coeff g p y)⁻¹ i j *
        (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u ((extChartAt J p).symm y) (frame p y j))) •
          frame p y i := by
  set x := (extChartAt J p).symm y with hx
  set F := frameMatrix p y with hF
  set a : Fin n → ℝ := fun k => (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u x (basisAt x k)) with ha
  set uh : Fin n → ℝ := fun j => (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u x (frame p y j)) with huh
  have huh' : uh = Fᵀ *ᵥ a := funext fun j => by
    have h := du_frame u p y j
    simp only [huh, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hF, ha]
    exact h
  have hFu : IsUnit F.det := isUnit_det_frameMatrix p hy
  have hkey : F *ᵥ ((coeff g p y)⁻¹ *ᵥ uh) = (gram g x)⁻¹ *ᵥ a := by
    rw [huh', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, coeff_eq g p y, hF,
      frame_inv F (gram g x) hFu]
  unfold grad
  have hrhs : ∑ i, (∑ j, (coeff g p y)⁻¹ i j * uh j) • frame p y i =
      ∑ k, (F *ᵥ ((coeff g p y)⁻¹ *ᵥ uh)) k • basisAt x k := by
    simp_rw [frame_eq_sum p y, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hrhs, hkey]
  rfl

/-- The covector components of `du` in the chart frame. -/
def duC (u : M → ℝ) (p : M) (y : E n) (j : Fin n) : ℝ :=
  (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u ((extChartAt J p).symm y) (frame p y j))

theorem k_frames (k : Tensor n M) (p : M) (y : E n) (c d : Fin n → ℝ) :
    k ((extChartAt J p).symm y) (∑ i, c i • frame p y i) (∑ l, d l • frame p y l) =
      ∑ i, ∑ l, c i * d l * tensorCoeff k p i l y := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, tensorCoeff,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- Chart reading of `variation`. -/
theorem variation_chart (g : Metric n M) (k : Tensor n M) (u v : M → ℝ) (p : M) {y : E n}
    (hy : y ∈ (extChartAt J p).target) (hks : ∀ x a b, k x a b = k x b a) :
    variation g k u v ((extChartAt J p).symm y) =
      (1 / 2 * ∑ i, ∑ j, (coeff g p y)⁻¹ i j * tensorCoeff k p i j y) *
          (∑ i, ∑ j, (coeff g p y)⁻¹ i j * duC u p y i * duC v p y j) -
        ∑ i, ∑ j, (∑ l, (coeff g p y)⁻¹ i l * duC u p y l) *
          (∑ l, (coeff g p y)⁻¹ j l * duC v p y l) * tensorCoeff k p i j y := by
  set x := (extChartAt J p).symm y with hx
  have hFu : IsUnit (frameMatrix p y).det := isUnit_det_frameMatrix p hy
  have hKs : (kmat k x)ᵀ = kmat k x := by
    ext i j; simp [kmat, hks x]
  have htr : ∑ i, ∑ j, (gram g x)⁻¹ i j * k x (basisAt x i) (basisAt x j) =
      ∑ i, ∑ j, (coeff g p y)⁻¹ i j * tensorCoeff k p i j y := by
    have h1 : coeff g p y = (frameMatrix p y)ᵀ * gram g x * frameMatrix p y := coeff_eq g p y
    have h2 : (Matrix.of fun i j => tensorCoeff k p i j y) =
        (frameMatrix p y)ᵀ * kmat k x * frameMatrix p y := tensorCoeff_eq k p y
    have := trace_change (frameMatrix p y) (gram g x) (kmat k x) hFu hKs
    rw [← h1] at this
    rw [← h2] at this
    simpa [kmat] using this.symm
  have hin : g.inner x (grad g u x) (grad g v x) =
      ∑ i, ∑ j, (coeff g p y)⁻¹ i j * duC u p y i * duC v p y j := by
    rw [inner_grad_eq]
    exact gram_contraction_eq_coeff_real g p hy (mfderiv J 𝓘(ℝ, ℝ) u x) (mfderiv J 𝓘(ℝ, ℝ) v x)
  unfold variation
  simp only []
  rw [htr, hin, grad_eq_frame g u p hy, grad_eq_frame g v p hy, k_frames]
  congr 1
  ring

end LocalCalderon.Global.T1Form
