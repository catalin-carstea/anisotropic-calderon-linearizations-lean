module

public import Proof.LocalCalderon.CollarD1FlowInitial
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open LocalCalderon.Thm21
open scoped ContDiff

/-- The tangential projection as a continuous linear map. -/
def collarTangentialCLM {n : ℕ} (vert : Fin n) : E n →L[ℝ] E n :=
  ContinuousLinearMap.id ℝ (E n) - (EuclideanSpace.proj vert).smulRight (axis vert)

@[simp] theorem collarTangentialCLM_apply {n : ℕ} (vert : Fin n) (y : E n) :
    collarTangentialCLM vert y = collarTangential vert y := by
  simp [collarTangentialCLM, collarTangential]

@[simp] theorem collarTangential_vert {n : ℕ} (vert : Fin n) (y : E n) :
    collarTangential vert y vert = 0 := by
  simp [collarTangential, axis]

/-- The surface differential has the expected graph form. -/
theorem collarSurface_fderiv {n : ℕ} (vert : Fin n) (δ : ℝ) (y u : E n) :
    fderiv ℝ (collarSurface vert δ) y u = collarTangential vert u -
      (2 * δ * inner ℝ (collarTangential vert y) (collarTangential vert u)) • axis vert := by
  let T := collarTangentialCLM vert
  have hT : HasDerivAt (fun t : ℝ => T (y + t • u)) (T u) 0 := by
    have h := T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const u |>.const_add y)
    change HasDerivAt (fun t : ℝ => T (y + t • u)) (T (1 • u)) 0 at h
    rw [one_smul] at h
    exact h
  have hi := hT.inner ℝ hT
  have hi' : HasDerivAt (fun t : ℝ => ‖T (y + t • u)‖ ^ 2)
      (2 * inner ℝ (T y) (T u)) 0 := by
    convert hi using 1 <;> simp [real_inner_self_eq_norm_sq, real_inner_comm] <;> ring
  have hd := hT.sub ((hi'.const_mul δ).smul_const (axis vert))
  have heq : (fun t : ℝ => collarSurface vert δ (y + t • u)) =
      (fun t => T (y + t • u) - (δ * ‖T (y + t • u)‖ ^ 2) • axis vert) := by
    funext t; simp [T, collarSurface]
  have hcomp := (collarSurface_smooth vert δ).differentiable (by simp) y
  have hc : HasFDerivAt (collarSurface vert δ) (fderiv ℝ (collarSurface vert δ) y) (y + (0 : ℝ) • u) := by
    simpa using hcomp.hasFDerivAt
  have hchain := hc.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const u |>.const_add y)
  change HasDerivAt (fun t : ℝ => collarSurface vert δ (y + t • u)) _ 0 at hchain
  rw [heq] at hchain
  have h := hchain.unique hd
  simpa [T, mul_assoc, mul_comm, mul_left_comm] using h

/-- The conormal annihilates every tangent vector of the initial surface. -/
theorem collarConormal_surface_tangent {n : ℕ} (vert : Fin n) (δ : ℝ) (y u : E n) :
    inner ℝ (collarConormal vert δ y) (fderiv ℝ (collarSurface vert δ) y u) = 0 := by
  rw [collarSurface_fderiv]
  simp only [collarConormal, inner_add_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, axis, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, map_one, one_mul, RCLike.conj_to_real,
    collarTangential_vert, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    ite_true, mul_zero, mul_one]
  ring

/-- Normalization does not change annihilation of the initial tangent space. -/
theorem collarInitialPhase_surface_tangent {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (a : E n × ℝ) (u : E n) :
    inner ℝ (collarInitialPhase g ε δ vert a).2.1
      (fderiv ℝ (collarSurface vert δ) a.1 u) = 0 := by
  simp only [collarInitialPhase, real_inner_smul_left, collarConormal_surface_tangent, mul_zero]

end LocalCalderon.Thm21.Geom.Construct
