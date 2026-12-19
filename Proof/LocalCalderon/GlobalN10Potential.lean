module

public import Proof.LocalCalderon.GlobalN10Magnetic
import Proof.LocalCalderon.ENodeE6III
import Proof.LocalCalderon.GlobalN4Density
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # N10: the electric gauge forced by the zeroth-order coefficient -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set Matrix LocalCalderon.Thm21
open scoped ContDiff Topology

variable {n : ℕ}

def covGrad (A : E n → Fin n → ℂ) (u : E n → ℂ) (i : Fin n) (x : E n) : ℂ :=
  d1 u i x + Complex.I * A x i * u x

def covFlux (g : E n → Matrix (Fin n) (Fin n) ℝ) (A : E n → Fin n → ℂ)
    (u : E n → ℂ) (i : Fin n) (x : E n) : ℂ :=
  ∑ j, (Dg g x i j : ℂ) * covGrad A u j x

def covDiv (A : E n → Fin n → ℂ) (V : Fin n → E n → ℂ) (x : E n) : ℂ :=
  ∑ i, (d1 (V i) i x + Complex.I * A x i * V i x)

theorem diff_covGrad {U : Set (E n)} {x : E n} (hx : U ∈ 𝓝 x)
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun z => A z i) U)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) (i : Fin n) :
    DifferentiableAt ℝ (covGrad A u i) x := by
  have h := hu.contDiffAt hx
  have hdu : DifferentiableAt ℝ (fun z => d1 u i z) x :=
    ((h.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  exact hdu.add (((differentiableAt_const _).mul ((hA i).contDiffAt hx
    |>.differentiableAt (by simp))).mul (h.differentiableAt (by simp)))

theorem diff_covFlux {U : Set (E n)} {x : E n} (hx : U ∈ 𝓝 x)
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g)
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun z => A z i) U)
    {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) (i : Fin n) :
    DifferentiableAt ℝ (covFlux g A u i) x :=
  DifferentiableAt.fun_sum fun j _ =>
    (((contDiffOn_Dg_cplx hg i j).contDiffAt hx).differentiableAt (by simp)).mul
      (diff_covGrad hx hA hu j)

theorem covGrad_mul {A : E n → Fin n → ℂ} {c u : E n → ℂ} {i : Fin n} {x : E n}
    (hc : DifferentiableAt ℝ c x) (hu : DifferentiableAt ℝ u x) :
    covGrad A (fun y => c y * u y) i x = c x * covGrad A u i x + d1 c i x * u x := by
  unfold covGrad
  rw [Geom.ENodeE6.d1_mul hc hu]
  ring

theorem covDiv_congr {A : E n → Fin n → ℂ} {V W : Fin n → E n → ℂ} {x : E n}
    (h : ∀ i, V i =ᶠ[𝓝 x] W i) : covDiv A V x = covDiv A W x := by
  unfold covDiv d1
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).fderiv_eq, (h i).eq_of_nhds]

theorem covDiv_mul (A : E n → Fin n → ℂ) {V : Fin n → E n → ℂ} {c : E n → ℂ} {x : E n}
    (hc : DifferentiableAt ℝ c x) (hV : ∀ i, DifferentiableAt ℝ (V i) x) :
    covDiv A (fun i y => c y * V i y) x =
      c x * covDiv A V x + ∑ i, d1 c i x * V i x := by
  unfold covDiv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Geom.ENodeE6.d1_mul hc (hV i)]
  ring

theorem covDiv_add (A : E n → Fin n → ℂ) {V W : Fin n → E n → ℂ} {x : E n}
    (hV : ∀ i, DifferentiableAt ℝ (V i) x) (hW : ∀ i, DifferentiableAt ℝ (W i) x) :
    covDiv A (fun i y => V i y + W i y) x = covDiv A V x + covDiv A W x := by
  unfold covDiv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [d1_add (hV i) (hW i)]
  ring

theorem covGrad_change {A₁ A₂ : E n → Fin n → ℂ} {κ u : E n → ℂ} {i : Fin n} {x : E n}
    (hκ : DifferentiableAt ℝ κ x) (hu : DifferentiableAt ℝ u x) (hκ0 : κ x ≠ 0)
    (hA : A₂ x i = A₁ x i - Complex.I * (κ x)⁻¹ * d1 κ i x) :
    covGrad A₁ (fun y => κ y * u y) i x = κ x * covGrad A₂ u i x := by
  rw [covGrad_mul hκ hu, covGrad, covGrad, hA]
  field_simp [hκ0]
  ring_nf
  simp [Complex.I_sq]

theorem covDiv_change {A₁ A₂ : E n → Fin n → ℂ} {κ : E n → ℂ} {V : Fin n → E n → ℂ}
    {x : E n} (hκ : DifferentiableAt ℝ κ x) (hκ0 : κ x ≠ 0)
    (hV : ∀ i, DifferentiableAt ℝ (V i) x)
    (hA : ∀ i, A₂ x i = A₁ x i - Complex.I * (κ x)⁻¹ * d1 κ i x) :
    covDiv A₁ (fun i y => κ y * V i y) x = κ x * covDiv A₂ V x := by
  unfold covDiv
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => covGrad_change hκ (hV i) hκ0 (hA i)

theorem covFlux_mul {g : E n → Matrix (Fin n) (Fin n) ℝ} {A : E n → Fin n → ℂ}
    {i : Fin n} {x : E n} {c u : E n → ℂ}
    (hc : DifferentiableAt ℝ c x) (hu : DifferentiableAt ℝ u x) :
    covFlux g A (fun y => c y * u y) i x =
      c x * covFlux g A u i x + u x * covFlux g 0 c i x := by
  unfold covFlux
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [covGrad_mul hc hu]
  simp only [covGrad, Pi.zero_apply, mul_zero, zero_mul, add_zero]
  ring

theorem magOp_covDiv {U : Set (E n)} (hU : IsOpen U)
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g)
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun z => A z i) U)
    (q : E n → ℂ) {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) {x : E n} (hx : x ∈ U) :
    (magOp g A q).app u x = - covDiv A (covFlux g A u) x + (Jg g x : ℂ) * q x * u x :=
  magOp_app_eq U hU g hg A hA q u hu x hx

theorem covDiv_mul_plain (A : E n → Fin n → ℂ) {V : Fin n → E n → ℂ} {u : E n → ℂ} {x : E n}
    (hu : DifferentiableAt ℝ u x) (hV : ∀ i, DifferentiableAt ℝ (V i) x) :
    covDiv A (fun i y => u y * V i y) x =
      u x * covDiv 0 V x + ∑ i, covGrad A u i x * V i x := by
  unfold covDiv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Geom.ENodeE6.d1_mul hu (hV i)]
  simp only [covGrad, Pi.zero_apply, mul_zero, zero_mul, add_zero]
  ring

/-- The two derivatives of the scalar weight in the mixed terms coincide because
the principal matrix is symmetric. -/
theorem covDiv_conformal {U : Set (E n)} (hU : IsOpen U) {x : E n} (hx : x ∈ U)
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g)
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun z => A z i) U)
    {c v : E n → ℂ} (hc : ContDiffOn ℝ ∞ c U) (hv : ContDiffOn ℝ ∞ v U) :
    c x * covDiv A (covFlux g A (fun y => c y * v y)) x =
      covDiv A (fun i y => (c y * c y) * covFlux g A v i y) x +
        c x * v x * covDiv 0 (covFlux g 0 c) x := by
  have hUx := hU.mem_nhds hx
  have hdc (z : E n) (hz : z ∈ U) := ((hc.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have hdv (z : E n) (hz : z ∈ U) := ((hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have hFv := diff_covFlux hUx hg hA hv
  have hFc := diff_covFlux hUx hg (A := 0) (fun _ => contDiffOn_const) hc
  have he (i : Fin n) : covFlux g A (fun y => c y * v y) i =ᶠ[𝓝 x]
      (fun y => c y * covFlux g A v i y + v y * covFlux g 0 c i y) :=
    mem_of_superset hUx fun z hz => covFlux_mul (hdc z hz) (hdv z hz)
  rw [covDiv_congr he, covDiv_add A
    (V := fun i y => c y * covFlux g A v i y) (W := fun i y => v y * covFlux g 0 c i y)
    (fun i => (hdc x hx).mul (hFv i))
    (fun i => (hdv x hx).mul (hFc i)), covDiv_mul A (hdc x hx) hFv,
    covDiv_mul_plain A (hdv x hx) hFc, covDiv_mul A (c := fun y => c y * c y) ((hdc x hx).mul (hdc x hx)) hFv]
  have hswap : (∑ i, covGrad A v i x * covFlux g 0 c i x) =
      ∑ i, d1 c i x * covFlux g A v i x := by
    simp only [covFlux, covGrad, Pi.zero_apply, mul_zero, zero_mul, add_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Dg_symm hg hx j i]
    ring
  rw [hswap]
  simp_rw [Geom.ENodeE6.d1_mul (hdc x hx) (hdc x hx)]
  have hsum : (∑ i, (d1 c i x * c x + c x * d1 c i x) * covFlux g A v i x) =
      2 * c x * (∑ i, d1 c i x * covFlux g A v i x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

/-- The density potential is fixed by the differential identity evaluated at one.
The derivative term is the Laplace density of the real conformal weight. -/
theorem matched_potential_density {U : Set (E n)} (hU : IsOpen U)
    {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : SmoothElliptic U g₁) (hg₂ : SmoothElliptic U g₂)
    {A₁ A₂ : E n → Fin n → ℂ} {q₁ q₂ a b c κ : E n → ℂ}
    (hA₁ : ∀ i, ContDiffOn ℝ ∞ (fun z => A₁ z i) U)
    (hA₂ : ∀ i, ContDiffOn ℝ ∞ (fun z => A₂ z i) U)
    (hc : ContDiffOn ℝ ∞ c U) (hκ : ContDiffOn ℝ ∞ κ U)
    (hκ0 : ∀ z ∈ U, κ z ≠ 0)
    (ha : EqOn a (fun z => c z * κ z) U) (hb : EqOn b (fun z => c z / κ z) U)
    (hD : ∀ z ∈ U, ∀ i j, (Dg g₂ z i j : ℂ) = (c z * c z) * (Dg g₁ z i j : ℂ))
    (hA : ∀ z ∈ U, ∀ i, A₂ z i = A₁ z i - Complex.I * (κ z)⁻¹ * d1 κ i z)
    (h : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ U,
      (magOp g₂ A₂ q₂).app u x = b x * (magOp g₁ A₁ q₁).app (fun y => a y * u y) x) :
    ∀ x ∈ U, (Jg g₂ x : ℂ) * q₂ x =
      c x * (-covDiv 0 (covFlux g₁ 0 c) x + (Jg g₁ x : ℂ) * q₁ x * c x) := by
  intro x hx
  let u : E n → ℂ := fun _ => 1
  have hu : ContDiff ℝ ∞ u := contDiff_const
  have hux := hU.mem_nhds hx
  have haev : (fun z => a z * u z) =ᶠ[𝓝 x] fun z => c z * κ z :=
    mem_of_superset hux fun z hz => by
      change a z * u z = _
      rw [ha hz]
      simp [u]
  have hmain := h u hu x hx
  rw [n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl haev,
    magOp_covDiv hU hg₁ hA₁ q₁ (hc.mul hκ) hx,
    magOp_covDiv hU hg₂ hA₂ q₂ hu.contDiffOn hx, hb hx] at hmain
  have hev (i : Fin n) : (fun z => κ z * covFlux g₂ A₂ u i z) =ᶠ[𝓝 x]
      (fun z => (c z * c z) * covFlux g₁ A₁ κ i z) := by
    filter_upwards [hux] with z hz
    unfold covFlux
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgauge := covGrad_change ((hκ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
      (hu.differentiable (by simp) z) (hκ0 z hz) (hA z hz j) (u := u)
    have hmul : (fun y => κ y * u y) = κ := by ext y; simp [u]
    rw [hmul] at hgauge
    rw [hgauge, hD z hz i j]
    ring
  have hd := covDiv_change ((hκ.contDiffAt hux).differentiableAt (by simp)) (hκ0 x hx)
    (diff_covFlux hux hg₂ hA₂ hu.contDiffOn) (hA x hx)
  rw [covDiv_congr hev] at hd
  have hcdiv := covDiv_conformal hU hx hg₁ hA₁ hc hκ
  change -covDiv A₂ (covFlux g₂ A₂ u) x + (Jg g₂ x : ℂ) * q₂ x * 1 =
    c x / κ x * (-covDiv A₁ (covFlux g₁ A₁ (fun z => c z * κ z)) x +
      (Jg g₁ x : ℂ) * q₁ x * (c x * κ x)) at hmain
  field_simp [hκ0 x hx] at hmain
  apply mul_right_cancel₀ (hκ0 x hx)
  linear_combination hmain - hd - hcdiv

end LocalCalderon.Global.N10
