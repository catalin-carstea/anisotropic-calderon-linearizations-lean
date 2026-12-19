module

public import Proof.LocalCalderon.CollarF1Radial
public import Proof.LocalCalderon.CollarF1TangentialIdentity
import Proof.LocalCalderon.CollarF1MetricCompat
import Proof.LocalCalderon.CollarCurvInv
import Proof.LocalCalderon.CollarCurvCalc
import Proof.LocalCalderon.PropGermStrict
import Proof.LocalCalderon.CollarF1BoundaryFlux
import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

/-! The exact radial and Hardy multipliers for the metric Laplacian. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 PG
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

theorem cotangent_grad_eq_inner {g : MetricField n} {x : E n} (hG : (g x).PosDef)
    (u v : E n → ℝ) :
    coordDot (fun i => d1 u i x) (gradVec g v x) =
      gInner g x (gradVec g v x) (gradVec g u x) := by
  rw [PG.gInner_eq]
  change _ = grF g x (fun i => d1 v i x) ⬝ᵥ (g x *ᵥ grF g x (fun i => d1 u i x))
  rw [G_mulVec_gr hG, dotProduct_comm]
  rfl

theorem metric_radial_covRellich {g : MetricField n}
    {w f u : E n → ℝ} {x : E n} {w' : ℝ}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hG : (g x).PosDef) (hgs : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (hw : DifferentiableAt ℝ w x) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)
    (hw' : ∀ i, d1 w i x = w' * d1 f i x) :
    let X := gradVec g f
    let p := gradVec g u x
    covDiv g (rellichCurrent (fun y => (g y)⁻¹) (fun y i => w y * X y i) u) x =
       2 * w x * coordDot (fun i => d1 f i x) p * lap g u x +
       2 * w' * (coordDot (fun i => d1 f i x) p) ^ 2 +
       2 * w x * covHess g f x p p -
       (w' * gInner g x (X x) (X x) + w x * lap g f x) * gInner g x p p := by
  have hi : ((g x)⁻¹).transpose = (g x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hgs.self_of_nhds]
  have hAs (i j : Fin n) : (g x)⁻¹ i j = (g x)⁻¹ j i :=
    (congrFun (congrFun hi i) j).symm
  have hdet : 0 < (g x).det := hG.det_pos
  have h := weighted_gradient_covRellich
    (fun i j => D1.differentiableAt_inv_entry hg hdet.ne' i j) hAs hgs hw hf hu hw'
  have hpair :
      coordDot (gradVec g f x) (fun i => d1 u i x) =
        coordDot (fun i => d1 f i x) (gradVec g u x) := by
    calc
      _ = coordDot (fun i => d1 u i x) (gradVec g f x) :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := (energyFlux_pair_symm (A := fun y => (g y)⁻¹) (x := x) hAs
        (fun i => d1 f i x) (fun i => d1 u i x)).symm
  change _ = _ at h
  simpa only [show energyFlux (fun y => (g y)⁻¹) f = gradVec g f from rfl,
    show energyFlux (fun y => (g y)⁻¹) u = gradVec g u from rfl,
    hpair, covDiv_gradVec hg hdet hgs hu, covDiv_gradVec hg hdet hgs hf,
    covD2_inv_zero hg hdet.ne' hgs, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
    fluxEnergy, cotangent_grad_eq_inner hG] using h

theorem metric_hardy_div {g : MetricField n}
    {w f : E n → ℝ} {x : E n} {w' : ℝ}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hG : (g x).PosDef) (hgs : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (hw : DifferentiableAt ℝ w x) (hf : ContDiffAt ℝ 2 f x)
    (hw' : ∀ i, d1 w i x = w' * d1 f i x)
    (heik : gInner g x (gradVec g f x) (gradVec g f x) = 1) :
    covDiv g (fun y i => w y * gradVec g f y i) x = w' + w x * lap g f x := by
  have hV : ∀ i, DifferentiableAt ℝ (fun y => gradVec g f y i) x :=
    energyFlux_diff (fun i j => D1.differentiableAt_inv_entry hg hG.det_pos.ne' i j) hf
  rw [covDiv_mul hw hV, covDiv_gradVec hg hG.det_pos hgs hf]
  have hd :
      coordDot (fun i => d1 w i x) (gradVec g f x) =
        w' * coordDot (fun i => d1 f i x) (gradVec g f x) := by
    simp only [hw', coordDot, mul_assoc, Finset.mul_sum]
  rw [hd, cotangent_grad_eq_inner hG, heik, mul_one]

private theorem d1_half_sq {f : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (i : Fin n) : d1 (fun y => f y ^ 2 / 2) i x = f x * d1 f i x := by
  simp_rw [pow_two, div_eq_mul_inv]
  have hs : DifferentiableAt ℝ (fun y => f y * f y) x := hf.mul hf
  rw [d1_mul_real hs (differentiableAt_const _), d1_mul_real hf hf]
  have h : d1 (fun _ : E n => (2 : ℝ)⁻¹) i x = 0 := by simp [d1]
  rw [h]
  ring

private theorem d1_pow_weight {l : E n → ℝ} {x : E n} {k : ℝ}
    (hl : DifferentiableAt ℝ l x) (hx : 0 < l x) (i : Fin n) :
    d1 (fun y => l y ^ k) i x = (k * l x ^ (k - 1)) * d1 l i x := by
  unfold d1
  rw [(hl.hasFDerivAt.rpow_const (Or.inl hx.ne') (p := k)).fderiv]
  rfl

theorem radial_current_div {g : MetricField n} {l u : E n → ℝ} {x : E n} {k : ℝ}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hG : (g x).PosDef) (hgs : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (hl : ContDiffAt ℝ 2 l x) (hx : 0 < l x) (hu : ContDiffAt ℝ 2 u x)
    (heik : gInner g x (gradVec g l x) (gradVec g l x) = 1) :
    let f := fun y => l y ^ 2 / 2
    let W := fun y => l y ^ k
    let p := gradVec g u x
    let radial := coordDot (fun i => d1 l i x) p
    covDiv g (rellichCurrent (fun y => (g y)⁻¹)
      (fun y i => (W y - 1) * gradVec g f y i) u) x =
      2 * (W x - 1) * l x * radial * lap g u x +
      radialBulk k (W x) (gInner g x p p) (radial ^ 2) (covHess g f x p p) (lap g f x) := by
  dsimp only
  let f := fun y => l y ^ 2 / 2
  let w := fun y => l y ^ k - 1
  let p := gradVec g u x
  let radial := coordDot (fun i => d1 l i x) p
  have hd := hl.differentiableAt (by norm_num)
  have hf : ContDiffAt ℝ 2 f x := (hl.pow 2).div_const 2
  have hw : DifferentiableAt ℝ w x :=
    (hd.rpow_const (Or.inl hx.ne')).sub_const 1
  have hds := d1_half_sq hd
  have hw' (i : Fin n) :
      d1 w i x = (k * l x ^ k / l x ^ 2) * d1 f i x := by
    change d1 (fun y => l y ^ k - 1) i x = _
    rw [D1.cc_d1_sub (hd.rpow_const (Or.inl hx.ne')) (differentiableAt_const _),
      d1_pow_weight hd hx, Real.rpow_sub_one hx.ne']
    change _ = (k * l x ^ k / l x ^ 2) * d1 (fun y => l y ^ 2 / 2) i x
    rw [hds]
    have hconst : d1 (fun _ : E n => (1 : ℝ)) i x = 0 := by simp [d1]
    rw [hconst, sub_zero]
    field_simp
  have H := metric_radial_covRellich hg hG hgs hw hf hu hw'
  have hrad :
      coordDot (fun i => d1 f i x) p = l x * radial := by
    simp only [f, hds, coordDot, radial, mul_assoc, Finset.mul_sum]
  have hgrad : gradVec g f x = l x • gradVec g l x := by
    funext i
    simp only [gradVec, f, hds, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hnorm : gInner g x (gradVec g f x) (gradVec g f x) = l x ^ 2 := by
    rw [hgrad, PG.gInner_smul_left, PG.gInner_smul_right, heik]
    ring
  dsimp only at H
  change _ = 2 * w x * coordDot (fun i => d1 f i x) p * lap g u x + _ + _ - _ at H
  rw [hrad, hnorm] at H
  change covDiv g (rellichCurrent (fun y => (g y)⁻¹)
      (fun y i => w y * gradVec g f y i) u) x = _
  rw [H]
  unfold radialBulk
  change _ = 2 * (l x ^ k - 1) * l x * radial * lap g u x + _
  dsimp only [w]
  field_simp
  ring

theorem hardy_current_div {g : MetricField n} {l : E n → ℝ} {x : E n} {k : ℝ}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) x)
    (hG : (g x).PosDef) (hgs : ∀ᶠ y in nhds x, (g y).transpose = g y)
    (hl : ContDiffAt ℝ 2 l x) (hx : 0 < l x)
    (heik : gInner g x (gradVec g l x) (gradVec g l x) = 1) :
    covDiv g (fun y i => l y ^ (k - 1) * gradVec g l y i) x =
      (k - 1) * (l x ^ k / l x ^ 2) + l x ^ k / l x * lap g l x := by
  have hd := hl.differentiableAt (by norm_num)
  have hw' (i : Fin n) :
      d1 (fun y => l y ^ (k - 1)) i x = ((k - 1) * (l x ^ k / l x ^ 2)) * d1 l i x := by
    rw [d1_pow_weight hd hx, sub_sub, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.rpow_sub hx, Real.rpow_two]
  exact (metric_hardy_div hg hG hgs (hd.rpow_const (Or.inl hx.ne')) hl hw' heik).trans
    (by rw [Real.rpow_sub_one hx.ne'])

end LocalCalderon.Thm21.Geom.Energy
