module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! Quadratic polynomials in the coordinates of `E n` used for the Carleman weights `ψᵢ` of
`prop_germ` (TeX 2581–2590): `poly c ℓ B x = ℓ·(x-c) + ½ (x-c)ᵀ B (x-c)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- `ℓ·(x-c) + ½ (x-c)ᵀ B (x-c)`. -/
def poly (c : E n) (ℓ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (x : E n) : ℝ :=
  (∑ i, ℓ i * (x i - c i)) + (1 / 2) * ∑ i, ∑ j, B i j * ((x i - c i) * (x j - c j))

theorem proj_axis (i k : Fin n) :
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ) (axis k) = if i = k then 1 else 0 := by
  simp [axis, PiLp.single_apply]

theorem axis_coord (i k : Fin n) : (axis k : E n) i = if i = k then 1 else 0 := by
  simp [axis, PiLp.single_apply]

theorem hasFDerivAt_poly (c : E n) (ℓ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    HasFDerivAt (poly c ℓ B)
      ((∑ i, ℓ i • (EuclideanSpace.proj i : E n →L[ℝ] ℝ)) +
        (1 / 2 : ℝ) • ∑ i, ∑ j, B i j • (((x i - c i) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) +
          ((x j - c j) • (EuclideanSpace.proj i : E n →L[ℝ] ℝ)))) x := by
  have hc : ∀ i, HasFDerivAt (fun y : E n => y i - c i) (EuclideanSpace.proj i : E n →L[ℝ] ℝ) x :=
    fun i => ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt).sub_const (c i)
  have h1 : HasFDerivAt (fun y : E n => ∑ i, ℓ i * (y i - c i))
      (∑ i, ℓ i • (EuclideanSpace.proj i : E n →L[ℝ] ℝ)) x :=
    HasFDerivAt.fun_sum (fun i _ => (hc i).const_mul (ℓ i))
  have h2 : HasFDerivAt (fun y : E n => ∑ i, ∑ j, B i j * ((y i - c i) * (y j - c j)))
      (∑ i, ∑ j, B i j • (((x i - c i) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) +
          ((x j - c j) • (EuclideanSpace.proj i : E n →L[ℝ] ℝ)))) x := by
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    have := ((hc i).mul (hc j)).const_mul (B i j)
    convert this using 1
  exact h1.add (h2.const_mul (1 / 2))

theorem contDiff_poly (c : E n) (ℓ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (poly c ℓ B) := by
  have hc : ∀ i, ContDiff ℝ ∞ (fun y : E n => y i - c i) := fun i =>
    ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).contDiff).sub contDiff_const
  unfold poly
  refine (ContDiff.sum fun i _ => contDiff_const.mul (hc i)).add
    (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_))
  exact contDiff_const.mul ((hc i).mul (hc j))

theorem poly_center (c : E n) (ℓ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    poly c ℓ B c = 0 := by simp [poly]

theorem fderiv_poly_axis (c : E n) (ℓ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (x : E n)
    (k : Fin n) :
    fderiv ℝ (poly c ℓ B) x (axis k) =
      ℓ k + (1 / 2) * ∑ j, (B k j + B j k) * (x j - c j) := by
  rw [(hasFDerivAt_poly c ℓ B x).fderiv]
  simp [axis_coord, mul_ite, Finset.sum_add_distrib, add_mul]
  ring

theorem d1_poly (c : E n) (ℓ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (x : E n) (k : Fin n) :
    d1 (poly c ℓ B) k x = ℓ k + (1 / 2) * ∑ j, (B k j + B j k) * (x j - c j) :=
  fderiv_poly_axis c ℓ B x k

theorem d2_poly (c : E n) (ℓ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (x : E n) (i k : Fin n) :
    d2 (poly c ℓ B) i k x = (1 / 2) * (B k i + B i k) := by
  have hf : (fun z => fderiv ℝ (poly c ℓ B) z (axis k)) =
      fun z : E n => ℓ k + (1 / 2) * ∑ j, (B k j + B j k) * (z j - c j) :=
    funext fun z => fderiv_poly_axis c ℓ B z k
  have hd : HasFDerivAt (fun z : E n => ℓ k + (1 / 2) * ∑ j, (B k j + B j k) * (z j - c j))
      ((1 / 2 : ℝ) • ∑ j, (B k j + B j k) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) x := by
    have hc : ∀ j, HasFDerivAt (fun y : E n => y j - c j) (EuclideanSpace.proj j : E n →L[ℝ] ℝ) x :=
      fun j => ((EuclideanSpace.proj j : E n →L[ℝ] ℝ).hasFDerivAt).sub_const (c j)
    have h1 : HasFDerivAt (fun y : E n => ∑ j, (B k j + B j k) * (y j - c j))
        (∑ j, (B k j + B j k) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) x :=
      HasFDerivAt.fun_sum (fun j _ => (hc j).const_mul (B k j + B j k))
    exact (h1.const_mul (1 / 2)).const_add (ℓ k)
  unfold d2
  rw [hf, hd.fderiv]
  simp [axis_coord]

end LocalCalderon.Thm21.PG
