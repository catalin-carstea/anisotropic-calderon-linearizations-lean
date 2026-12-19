module

public import Proof.LocalCalderon.PropGermStrict
public import Proof.LocalCalderon.PropGermPoly
public import Proof.LocalCalderon.PropGermGapTaylor
import Mathlib

/-! The gap function `θ = ρ + Kρ²/2 - ψ₁(x) - ψ₂(y)` of `prop_germ` (TeX 2581–2590, (gap)):
its first derivative vanishes at `p₀` and its Hessian is `Hρ + K dρ⊗dρ - H₁ - H₂`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set Filter Topology Matrix
open scoped ContDiff

variable {n : ℕ}

theorem fderiv_slot_eq' {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (p v w : X) :
    fderiv ℝ (fun q => fderiv ℝ f q w) p v = fderiv ℝ (fderiv ℝ f) p v w := by
  have h1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have := fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ : X => w) (x := p) (h1 p)
    (differentiableAt_const w)
  rw [this]; simp

/-- The gap function. -/
def theta (ρ : P n → ℝ) (ψ₁ ψ₂ : E n → ℝ) (K : ℝ) (q : P n) : ℝ :=
  ρ q + K / 2 * (ρ q * ρ q) - ψ₁ q.1 - ψ₂ q.2

theorem hasFDerivAt_theta {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) {ψ₁ ψ₂ : E n → ℝ}
    (h₁ : ContDiff ℝ ∞ ψ₁) (h₂ : ContDiff ℝ ∞ ψ₂) (K : ℝ) (q : P n) :
    HasFDerivAt (theta ρ ψ₁ ψ₂ K)
      ((1 + K * ρ q) • fderiv ℝ ρ q - (fderiv ℝ ψ₁ q.1).comp (ContinuousLinearMap.fst ℝ (E n) (E n)) -
        (fderiv ℝ ψ₂ q.2).comp (ContinuousLinearMap.snd ℝ (E n) (E n))) q := by
  have hr : HasFDerivAt ρ (fderiv ℝ ρ q) q := (hρ.differentiable (by simp) q).hasFDerivAt
  have h1 : HasFDerivAt (fun q : P n => ψ₁ q.1) ((fderiv ℝ ψ₁ q.1).comp (ContinuousLinearMap.fst ℝ (E n) (E n))) q :=
    ((h₁.differentiable (by simp) q.1).hasFDerivAt).comp q (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun q : P n => ψ₂ q.2) ((fderiv ℝ ψ₂ q.2).comp (ContinuousLinearMap.snd ℝ (E n) (E n))) q :=
    ((h₂.differentiable (by simp) q.2).hasFDerivAt).comp q (hasFDerivAt_snd)
  have h3 := (hr.mul hr).const_mul (K / 2)
  have h4 := ((hr.add h3).sub h1).sub h2
  have hfun : theta ρ ψ₁ ψ₂ K =
      (((ρ + fun y => K / 2 * (ρ * ρ) y) - fun q => ψ₁ q.1) - fun q => ψ₂ q.2) := by
    funext y; simp [theta]
  rw [hfun]
  refine h4.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun W => ?_
  simp
  ring

theorem contDiff_theta {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) {ψ₁ ψ₂ : E n → ℝ}
    (h₁ : ContDiff ℝ ∞ ψ₁) (h₂ : ContDiff ℝ ∞ ψ₂) (K : ℝ) : ContDiff ℝ ∞ (theta ρ ψ₁ ψ₂ K) :=
  ((hρ.add (contDiff_const.mul (hρ.mul hρ))).sub (h₁.comp contDiff_fst)).sub (h₂.comp contDiff_snd)

theorem fderiv_theta_apply {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) {ψ₁ ψ₂ : E n → ℝ}
    (h₁ : ContDiff ℝ ∞ ψ₁) (h₂ : ContDiff ℝ ∞ ψ₂) (K : ℝ) (q W : P n) :
    fderiv ℝ (theta ρ ψ₁ ψ₂ K) q W =
      (1 + K * ρ q) * fderiv ℝ ρ q W - fderiv ℝ ψ₁ q.1 W.1 - fderiv ℝ ψ₂ q.2 W.2 := by
  rw [(hasFDerivAt_theta hρ h₁ h₂ K q).fderiv]
  simp

theorem theta_hess {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) {ψ₁ ψ₂ : E n → ℝ}
    (h₁ : ContDiff ℝ ∞ ψ₁) (h₂ : ContDiff ℝ ∞ ψ₂) (K : ℝ) {p : P n} (hρ0 : ρ p = 0) (W : P n) :
    fderiv ℝ (fderiv ℝ (theta ρ ψ₁ ψ₂ K)) p W W =
      fderiv ℝ (fderiv ℝ ρ) p W W + K * (fderiv ℝ ρ p W) ^ 2 -
        fderiv ℝ (fderiv ℝ ψ₁) p.1 W.1 W.1 - fderiv ℝ (fderiv ℝ ψ₂) p.2 W.2 W.2 := by
  rw [← fderiv_slot_eq' (contDiff_theta hρ h₁ h₂ K) p W W]
  have hfun : (fun q => fderiv ℝ (theta ρ ψ₁ ψ₂ K) q W) = fun q =>
      (1 + K * ρ q) * fderiv ℝ ρ q W - fderiv ℝ ψ₁ q.1 W.1 - fderiv ℝ ψ₂ q.2 W.2 :=
    funext fun q => fderiv_theta_apply hρ h₁ h₂ K q W
  rw [hfun]
  have hr : HasFDerivAt ρ (fderiv ℝ ρ p) p := (hρ.differentiable (by simp) p).hasFDerivAt
  have hc : HasFDerivAt (fun q => 1 + K * ρ q) (K • fderiv ℝ ρ p) p :=
    (hr.const_mul K).const_add 1
  have hd : HasFDerivAt (fun q : P n => fderiv ℝ ρ q W)
      (fderiv ℝ (fun q : P n => fderiv ℝ ρ q W) p) p := by
    refine (DifferentiableAt.hasFDerivAt ?_)
    exact ((hρ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable (by simp) p
  have hB : ∀ (ψ : E n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (x : E n) (c : P n →L[ℝ] E n),
      HasFDerivAt (fun x : E n => fderiv ℝ ψ x (c W)) (fderiv ℝ (fun x : E n => fderiv ℝ ψ x (c W)) x) x := by
    intro ψ hψ x c
    refine (DifferentiableAt.hasFDerivAt ?_)
    exact ((hψ.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable (by simp) x
  have hB1 : HasFDerivAt (fun q : P n => fderiv ℝ ψ₁ q.1 W.1)
      ((fderiv ℝ (fun x : E n => fderiv ℝ ψ₁ x W.1) p.1).comp (ContinuousLinearMap.fst ℝ (E n) (E n))) p :=
    (hB ψ₁ h₁ p.1 (ContinuousLinearMap.fst ℝ (E n) (E n))).comp p hasFDerivAt_fst
  have hB2 : HasFDerivAt (fun q : P n => fderiv ℝ ψ₂ q.2 W.2)
      ((fderiv ℝ (fun x : E n => fderiv ℝ ψ₂ x W.2) p.2).comp (ContinuousLinearMap.snd ℝ (E n) (E n))) p :=
    (hB ψ₂ h₂ p.2 (ContinuousLinearMap.snd ℝ (E n) (E n))).comp p hasFDerivAt_snd
  have hT := ((hc.mul hd).sub hB1).sub hB2
  change (fderiv ℝ ((((fun q : P n => 1 + K * ρ q) * fun q : P n => fderiv ℝ ρ q W) -
    fun q : P n => fderiv ℝ ψ₁ q.1 W.1) - fun q : P n => fderiv ℝ ψ₂ q.2 W.2) p) W = _
  rw [hT.fderiv]
  simp
  rw [fderiv_slot_eq' hρ p W W, fderiv_slot_eq' h₁ p.1 W.1 W.1, fderiv_slot_eq' h₂ p.2 W.2 W.2,
    hρ0]
  ring

end LocalCalderon.Thm21.PG
