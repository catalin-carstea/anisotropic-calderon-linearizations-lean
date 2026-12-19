module

public import Proof.LocalCalderon.Geometry
public import Proof.LocalCalderon.Tensor
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon
open Set Matrix
open scoped ContDiff Manifold Topology

/-- Real matrix inverse commutes with the coercion to complex matrices. -/
theorem inv_map_ofReal {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    (A⁻¹).map (fun r : ℝ => (r : ℂ)) = (A.map (fun r : ℝ => (r : ℂ)))⁻¹ := by
  have h := (Complex.ofRealHom.map_adjugate A)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [show (A.map fun r : ℝ => (r : ℂ)) = Complex.ofRealHom.mapMatrix A from rfl,
    ← RingHom.map_det, ← h]
  simp [Complex.ofReal_mul, Complex.ofReal_inv]

/-- Basis invariance of the inverse-Gram contraction, for an invertible change of basis. -/
theorem contraction_change {m : Type*} [Fintype m] [DecidableEq m]
    (G P : Matrix m m ℝ) (hP : IsUnit P.det) (a b : m → ℂ) :
    let f : Matrix m m ℝ → Matrix m m ℂ := fun A => A.map (fun r : ℝ => (r : ℂ))
    (f Pᵀ *ᵥ a) ⬝ᵥ ((f (Pᵀ * G * P))⁻¹ *ᵥ (f Pᵀ *ᵥ b)) = a ⬝ᵥ ((f G)⁻¹ *ᵥ b) := by
  intro f
  have hf : ∀ A B : Matrix m m ℝ, f (A * B) = f A * f B := fun A B =>
    (Complex.ofRealHom.mapMatrix.map_mul A B)
  have hdet : ∀ A : Matrix m m ℝ, IsUnit A.det → IsUnit (f A).det := fun A hA => by
    have : (f A).det = ((A.det : ℝ) : ℂ) := (Complex.ofRealHom.map_det A).symm
    rw [this]; exact hA.map Complex.ofRealHom
  have hPt : IsUnit (Pᵀ).det := by rwa [det_transpose]
  have hPt' : f Pᵀ = (f P)ᵀ := by ext i j; rfl
  have hp : IsUnit (f P).det := hdet P hP
  have hpt : IsUnit ((f P)ᵀ).det := by rwa [det_transpose]
  have h1 : ((f P)ᵀ)⁻¹ *ᵥ ((f P)ᵀ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hpt, Matrix.one_mulVec]
  have h2 : ∀ v : m → ℂ, ((f P)ᵀ *ᵥ a) ⬝ᵥ ((f P)⁻¹ *ᵥ v) = a ⬝ᵥ v := fun v => by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hp, Matrix.one_mulVec]
  rw [hf, hf, hPt', Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, h1, h2]


theorem sum_sum_eq_dotProduct {m : Type*} [Fintype m] [DecidableEq m]
    (G : Matrix m m ℝ) (a b : m → ℂ) :
    (∑ i, ∑ j, (((G⁻¹ i j : ℝ)) : ℂ) * a i * b j) =
      a ⬝ᵥ ((G.map (fun r : ℝ => (r : ℂ)))⁻¹ *ᵥ b) := by
  rw [← inv_map_ofReal]
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)

/-- A tangent vector read in the model space. -/
abbrev toE {x : M} (v : T x) : E n := v

/-- Coordinates of a tangent vector in the preferred basis. -/
theorem eq_sum_basisAt (x : M) (v : T x) : v = ∑ k : Fin n, (toE v) k • basisAt x k := by
  change toE v = ∑ k : Fin n, (toE v) k • (EuclideanSpace.single k (1 : ℝ) : E n)
  exact ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (toE v)).symm.trans (by simp)

/-- The change-of-basis matrix from preferred to chart frame. -/
def frameMatrix (p : M) (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun k j => (toE (frame p y j)) k

theorem frame_eq_sum (p : M) (y : E n) (j : Fin n) :
    frame p y j = ∑ k, frameMatrix p y k j • basisAt ((extChartAt J p).symm y) k :=
  eq_sum_basisAt _ _

theorem coeff_eq (g : Metric n M) (p : M) (y : E n) :
    coeff g p y = (frameMatrix p y)ᵀ * gram g ((extChartAt J p).symm y) * frameMatrix p y := by
  ext i j
  simp only [coeff, gram, Matrix.mul_apply, Matrix.transpose_apply]
  rw [frame_eq_sum p y i, frame_eq_sum p y j]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem isUnit_det_frameMatrix (p : M) {y : E n} (hy : y ∈ (extChartAt J p).target) :
    IsUnit (frameMatrix p y).det := by
  obtain ⟨A, hA⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := J) (x := p) hy
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  set f := mfderivWithin 𝓘(ℝ, E n) J (extChartAt J p).symm (range J) y with hf
  have hAf : ∀ w : E n, (A w : E n) = f w := fun w => by rw [← hA]; rfl
  have hw : ∀ a : Fin n → ℝ, (WithLp.toLp 2 a : E n) = ∑ j, a j • (axis j : E n) := fun a => by
    ext i
    simp [axis, Pi.single_apply]
  have hsum : ∀ c : Fin n → ℝ,
      f (show TangentSpace 𝓘(ℝ, E n) y from (∑ j, c j • (axis j : E n))) =
        ∑ j, c j • f (axis j) := fun c => by
    refine (map_sum f (fun j => c j • (axis j : E n)) Finset.univ).trans ?_
    exact Finset.sum_congr rfl fun j _ => map_smul f (c j) (axis j)
  have key : ∀ a : Fin n → ℝ, frameMatrix p y *ᵥ a =
      fun k => (toE (f (WithLp.toLp 2 a))) k := by
    intro a
    ext k
    have hframe : ∀ j, frame p y j = f (axis j) := fun j => rfl
    have h1 : f (WithLp.toLp 2 a) = ∑ j, a j • f (axis j) :=
      (congrArg f (hw a)).trans (hsum a)
    rw [h1]
    simp only [Matrix.mulVec, dotProduct, frameMatrix, hframe]
    change ∑ x, (toE (f (axis x))) k * a x = (toE (∑ j, a j • f (axis j))) k
    refine Eq.symm ((map_sum (EuclideanSpace.proj k : E n →L[ℝ] ℝ)
      (fun j => a j • (f (axis j) : E n)) Finset.univ).trans
      (Finset.sum_congr rfl fun j _ => ?_))
    exact mul_comm _ _
  intro a b hab
  rw [key, key] at hab
  have h2 : A (WithLp.toLp 2 a : E n) = A (WithLp.toLp 2 b : E n) := by
    rw [hAf, hAf]
    exact WithLp.ofLp_injective 2 (funext fun k => congrFun hab k)
  have h3 := congrArg WithLp.ofLp (A.injective h2)
  exact h3

theorem gram_contraction_eq_coeff (g : Metric n M) (p : M) {y : E n}
    (hy : y ∈ (extChartAt J p).target)
    (α β : T ((extChartAt J p).symm y) →L[ℝ] ℂ) :
    (∑ i : Fin n, ∑ j : Fin n, (((gram g ((extChartAt J p).symm y))⁻¹ i j : ℝ) : ℂ) *
        α (basisAt _ i) * β (basisAt _ j)) =
      ∑ i : Fin n, ∑ j : Fin n, (((coeff g p y)⁻¹ i j : ℝ) : ℂ) *
        α (frame p y i) * β (frame p y j) := by
  have hv : ∀ γ : T ((extChartAt J p).symm y) →L[ℝ] ℂ,
      (fun j => γ (frame p y j)) = ((frameMatrix p y)ᵀ.map (fun r : ℝ => (r : ℂ))) *ᵥ
        (fun k => γ (basisAt _ k)) := fun γ => by
    ext j
    rw [frame_eq_sum p y j]
    refine (map_sum γ _ _).trans ?_
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Complex.real_smul, mul_comm]
  rw [sum_sum_eq_dotProduct, sum_sum_eq_dotProduct, coeff_eq g p y, hv α, hv β,
    contraction_change _ _ (isUnit_det_frameMatrix p hy)]

theorem gram_contraction_eq_coeff_real (g : Metric n M) (p : M) {y : E n}
    (hy : y ∈ (extChartAt J p).target)
    (α β : T ((extChartAt J p).symm y) →L[ℝ] ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (gram g ((extChartAt J p).symm y))⁻¹ i j *
        α (basisAt _ i) * β (basisAt _ j)) =
      ∑ i : Fin n, ∑ j : Fin n, (coeff g p y)⁻¹ i j * α (frame p y i) * β (frame p y j) := by
  have h := gram_contraction_eq_coeff g p hy
    (Complex.ofRealCLM.comp α) (Complex.ofRealCLM.comp β)
  apply Complex.ofReal_injective
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at h
  push_cast
  exact h

/-- The Gram matrix is symmetric. -/
theorem gram_symm (g : Metric n M) (x : M) : (gram g x)ᵀ = gram g x := by
  ext i j
  exact g.symm x _ _

theorem inner_sum_basisAt (g : Metric n M) (x : M) (c d : Fin n → ℝ) :
    g.inner x (∑ i, c i • basisAt x i) (∑ k, d k • basisAt x k) =
      ∑ i, ∑ k, c i * d k * gram g x i k := by
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, gram, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

theorem isUnit_det_gram (g : Metric n M) (x : M) : IsUnit (gram g x).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have hx : (gram g x) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
  by_contra hne
  have hne' : a - b ≠ 0 := sub_ne_zero.mpr hne
  let v : T x := (WithLp.toLp 2 (a - b) : E n)
  have hv : v = ∑ k, (a - b) k • basisAt x k := eq_sum_basisAt x v
  have hv0 : v ≠ 0 := fun h => hne' (by
    ext i; exact congrArg (fun w : T x => (toE w) i) h)
  have hpos := g.pos x v hv0
  have hin : g.inner x v v = (a - b) ⬝ᵥ ((gram g x) *ᵥ (a - b)) := by
    conv_lhs => rw [hv]
    rw [inner_sum_basisAt]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hin, hx, dotProduct_zero] at hpos
  exact lt_irrefl _ hpos

theorem inner_grad_eq (g : Metric n M) (u v : M → ℝ) (x : M) :
    g.inner x (grad g u x) (grad g v x) =
      ∑ i, ∑ j, (gram g x)⁻¹ i j * (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u x (basisAt x i)) *
        (show ℝ from mfderiv J 𝓘(ℝ, ℝ) v x (basisAt x j)) := by
  set G := gram g x with hG
  set a : Fin n → ℝ := fun j => (show ℝ from mfderiv J 𝓘(ℝ, ℝ) u x (basisAt x j)) with ha
  set b : Fin n → ℝ := fun j => (show ℝ from mfderiv J 𝓘(ℝ, ℝ) v x (basisAt x j)) with hb
  have hU : IsUnit G.det := isUnit_det_gram g x
  have hsym : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, gram_symm]
  have h1 : g.inner x (grad g u x) (grad g v x) =
      ∑ i, ∑ k, (G⁻¹ *ᵥ a) i * (G⁻¹ *ᵥ b) k * G i k := by
    unfold grad
    exact inner_sum_basisAt g x (fun i => ∑ j, G⁻¹ i j * a j) (fun i => ∑ j, G⁻¹ i j * b j)
  rw [h1]
  have h2 : ∀ c d : Fin n → ℝ, (∑ i, ∑ k, c i * d k * G i k) = c ⬝ᵥ (G *ᵥ d) := by
    intro c d
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : G *ᵥ (G⁻¹ *ᵥ b) = b := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  rw [h2, h3]
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun hsym i) j
  simp only [Matrix.transpose_apply] at this
  rw [this]

end LocalCalderon
