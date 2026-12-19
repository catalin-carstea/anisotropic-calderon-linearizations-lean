module

public import Proof.LocalCalderon.GlobalN10Principal
import Proof.LocalCalderon.ENodeE6III
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # N10: the magnetic gauge forced by the first-order coefficient -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set Matrix LocalCalderon.Thm21
open scoped ContDiff Topology

variable {n : ℕ}

/-- Equality of the first-order coefficients, after the principal identity is
differentiated, is an equality of covectors. -/
theorem matched_magnetic_covector {U : Set (E n)} (hU : IsOpen U)
    {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : SmoothElliptic U g₁) (hg₂ : SmoothElliptic U g₂)
    {A₁ A₂ : E n → Fin n → ℂ} {q₁ q₂ a b : E n → ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (him : ∀ x ∈ U, (a x * b x).im = 0)
    (h : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ U,
      (magOp g₂ A₂ q₂).app u x = b x * (magOp g₁ A₁ q₁).app (fun y => a y * u y) x) :
    ∀ x ∈ U, ∀ i,
      2 * Complex.I * (a x * b x) * (A₂ x i - A₁ x i) =
        2 * b x * d1 a i x - d1 (fun z => a z * b z) i x := by
  intro x hx
  let T := fun z => a z * b z
  let D := fun z => cplx (Dg g₁ z)
  let D' := fun z => cplx (Dg g₂ z)
  have hpart := matched_coefficients hU hg₁ hg₂ ha h
  have hD (y : E n) (hy : y ∈ U) (i j : Fin n) : D' y i j = T y * D y i j := by
    have ht : (((T y).re : ℝ) : ℂ) = T y := Complex.ext (by simp) (by simpa [T] using (him y hy).symm)
    have he := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B i j) (hpart y hy).1
    change Dg g₂ y i j = (T y).re * Dg g₁ y i j at he
    change ((Dg g₂ y i j : ℝ) : ℂ) = T y * (Dg g₁ y i j : ℂ)
    rw [he, Complex.ofReal_mul, ht]
  have hDr (i j : Fin n) : d1 (fun y => D' y i j) i x =
      d1 T i x * D x i j + T x * d1 (fun y => D y i j) i x := by
    have he : (fun y => D' y i j) =ᶠ[𝓝 x] fun y => T y * D y i j :=
      mem_of_superset (hU.mem_nhds hx) fun y hy => hD y hy i j
    have hd := congrArg (fun d : E n →L[ℝ] ℂ => d (axis i)) (he.fderiv_eq (𝕜 := ℝ))
    change d1 (fun y => D' y i j) i x = d1 (fun y => T y * D y i j) i x at hd
    rw [hd]
    exact Geom.ENodeE6.d1_mul (((ha.mul hb).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      (((contDiffOn_Dg_cplx hg₁ i j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) i
  have hsym (i j : Fin n) : D x j i = D x i j :=
    congrArg (fun z : ℝ => (z : ℂ)) (Dg_symm hg₁ hx j i)
  let w : Fin n → ℂ := fun i => 2 * Complex.I * T x * (A₂ x i - A₁ x i) -
    2 * b x * d1 a i x + d1 T i x
  have heq (j : Fin n) : ∑ i, D x i j * w i = 0 := by
    have hh := congrFun (hpart x hx).2.1 j
    change -(∑ i, d1 (fun y => D' y i j) i x) -
      2 * Complex.I * ∑ i, D' x i j * A₂ x i =
      b x * (a x * (-(∑ i, d1 (fun y => D y i j) i x) -
        2 * Complex.I * ∑ i, D x i j * A₁ x i) -
        ∑ i, (D x i j + D x j i) * d1 a i x) at hh
    have hsymSum : (∑ i, (D x i j + D x j i) * d1 a i x) =
        ∑ i, (D x i j + D x i j) * d1 a i x :=
      Finset.sum_congr rfl fun i _ => by rw [hsym i j]
    rw [hsymSum] at hh
    simp_rw [hDr, hD x hx] at hh
    let d : Fin n → ℂ := fun i => D x i j
    let f : Fin n → ℂ := fun i => d1 (fun y => D y i j) i x
    let t : Fin n → ℂ := fun i => d1 T i x
    let p : Fin n → ℂ := fun i => d1 a i x
    change -(∑ i, (t i * d i + T x * f i)) -
      2 * Complex.I * (∑ i, T x * d i * A₂ x i) =
      b x * (a x * (-(∑ i, f i) - 2 * Complex.I * ∑ i, d i * A₁ x i) -
        ∑ i, (d i + d i) * p i) at hh
    change (∑ i, d i * (2 * Complex.I * T x * (A₂ x i - A₁ x i) -
      2 * b x * p i + t i)) = 0
    calc
      (∑ i, d i * (2 * Complex.I * T x * (A₂ x i - A₁ x i) -
          2 * b x * p i + t i)) =
          ∑ i, (b x * (a x * (-f i - (2 * Complex.I) * (d i * A₁ x i)) -
            (d i + d i) * p i) -
            (-(t i * d i + T x * f i) - (2 * Complex.I) * (T x * d i * A₂ x i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        show _ = _
        dsimp only [T]
        ring
      _ = 0 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hh, sub_self]
  have hz : Matrix.vecMul w (D x) = 0 := by
    funext j
    change (∑ i, w i * D x i j) = 0
    simpa only [mul_comm] using heq j
  have hDetReal := Geom.ENodeE6.Dg_det_ne hg₁ hx
  have hDet : (D x).det ≠ 0 := by
    change (Matrix.map (Dg g₁ x) Complex.ofRealHom).det ≠ 0
    change (Complex.ofRealHom.mapMatrix (Dg g₁ x)).det ≠ 0
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hDetReal
  have hw : w = 0 := Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hDet))
    (hz.trans (Matrix.zero_vecMul _).symm)
  intro i
  have hi := congrFun hw i
  change 2 * Complex.I * T x * (A₂ x i - A₁ x i) - 2 * b x * d1 a i x + d1 T i x = 0 at hi
  linear_combination hi

/-- Splitting the positive density factor recovers the logarithmic magnetic gauge. -/
theorem magnetic_eq_of_covector {U : Set (E n)} (hU : IsOpen U)
    {a b c κ : E n → ℂ} {A₁ A₂ : E n → Fin n → ℂ}
    (hc : ContDiffOn ℝ ∞ c U) (hκ : ContDiffOn ℝ ∞ κ U)
    (hcn : ∀ x ∈ U, c x ≠ 0) (hκn : ∀ x ∈ U, κ x ≠ 0)
    (ha : EqOn a (fun x => c x * κ x) U) (hb : EqOn b (fun x => c x / κ x) U)
    (h : ∀ x ∈ U, ∀ i,
      2 * Complex.I * (a x * b x) * (A₂ x i - A₁ x i) =
        2 * b x * d1 a i x - d1 (fun z => a z * b z) i x) :
    ∀ x ∈ U, ∀ i, A₂ x i = A₁ x i - Complex.I * (κ x)⁻¹ * d1 κ i x := by
  intro x hx i
  have hprod (y : E n) (hy : y ∈ U) : a y * b y = c y * c y := by
    rw [ha hy, hb hy]
    field_simp [hκn y hy]
  have hDa : d1 a i x = c x * d1 κ i x + κ x * d1 c i x := by
    have hEv : a =ᶠ[𝓝 x] (fun y => c y * κ y) := mem_of_superset (hU.mem_nhds hx) (fun _ hy => ha hy)
    have hd := congrArg (fun d : E n →L[ℝ] ℂ => d (axis i)) (hEv.fderiv_eq (𝕜 := ℝ))
    change d1 _ i x = d1 _ i x at hd
    rw [hd]
    simpa only [mul_comm, add_comm] using Geom.ENodeE6.d1_mul ((hc.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hκ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) i
  have hDt : d1 (fun y => a y * b y) i x = c x * d1 c i x + c x * d1 c i x := by
    have hEv : (fun y => a y * b y) =ᶠ[𝓝 x] (fun y => c y * c y) :=
      mem_of_superset (hU.mem_nhds hx) hprod
    have hd := congrArg (fun d : E n →L[ℝ] ℂ => d (axis i)) (hEv.fderiv_eq (𝕜 := ℝ))
    change d1 _ i x = d1 _ i x at hd
    rw [hd]
    simpa only [mul_comm, add_comm] using Geom.ENodeE6.d1_mul ((hc.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hc.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) i
  have hh := h x hx i
  rw [hprod x hx, hb hx, hDa, hDt] at hh
  have hEq : Complex.I * (c x * c x) * (A₂ x i - A₁ x i) =
      (c x * c x) * (κ x)⁻¹ * d1 κ i x := by
    field_simp [hκn x hx] at hh ⊢
    linear_combination hh / 2
  have hcancel : Complex.I * (A₂ x i - A₁ x i) = (κ x)⁻¹ * d1 κ i x := by
    apply mul_left_cancel₀ (mul_ne_zero (hcn x hx) (hcn x hx))
    linear_combination hEq
  calc
    A₂ x i = A₁ x i - Complex.I * (Complex.I * (A₂ x i - A₁ x i)) := by
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = _ := by rw [hcancel, mul_assoc]

end LocalCalderon.Global.N10
