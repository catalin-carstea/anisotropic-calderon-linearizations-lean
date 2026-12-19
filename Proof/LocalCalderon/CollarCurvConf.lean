module

public import Proof.LocalCalderon.CollarCurvRiem
import Mathlib

/-! # D4 support: the conformal curvature identity (step (c) of `curvature`)

For `h = e^{-2ϱ} G` and a `G(x)`-orthonormal pair `a, b`,
`G(R_h(a,b)b, a) = G(R_G(a,b)b, a) + Hess_G ϱ(a,a) + Hess_G ϱ(b,b) + (aϱ)² + (bϱ)² − |∇ϱ|²_G`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace D1

theorem cc_differentiableAt_fderiv_apply {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x)
    (Y : E n) : DifferentiableAt ℝ (fun z => fderiv ℝ f z Y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

theorem cc_differentiableAt_frozen_grad (G : MetricField n) (ϱ : E n → ℝ) (x : E n)
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) x) (hdet : (G x).det ≠ 0)
    (hϱ : ∀ j, DifferentiableAt ℝ (fun z => d1 ϱ j z) x) (W : E n) :
    DifferentiableAt ℝ (fun z => gIn G x (ccGrad G ϱ z) W) x := by
  have e0 : (fun z => gIn G x (ccGrad G ϱ z) W) =
      fun z => ∑ l, (∑ q, (G z)⁻¹ l q * d1 ϱ q z) * ∑ m, G x l m * W m := by
    funext z
    rw [cc_gIn_eq_left]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cc_grad_apply]
  rw [e0]
  exact DifferentiableAt.fun_sum fun l _ => (DifferentiableAt.fun_sum fun q _ =>
    (differentiableAt_inv_entry hG hdet l q).mul (hϱ q)).mul_const _

theorem cc_gIn_A (G : MetricField n) (ϱ : E n → ℝ) (x z Y Z W : E n) :
    gIn G x (ccA G ϱ z Y Z) W = -(fderiv ℝ ϱ z Y * gIn G x Z W) -
      fderiv ℝ ϱ z Z * gIn G x Y W + gIn G z Y Z * gIn G x (ccGrad G ϱ z) W := by
  simp only [ccA, cc_gIn_add_left, cc_gIn_sub_left, cc_gIn_neg_left, cc_gIn_smul_left]

/-- Derivative of the conformal correction against a frozen covector. -/
theorem cc_fderiv_frozen_A (G : MetricField n) (ϱ : E n → ℝ) (x : E n)
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) x) (hdet : (G x).det ≠ 0)
    (hsym : (G x).transpose = G x) (hϱ2 : ContDiffAt ℝ 2 ϱ x) (X Y Z W : E n) :
    fderiv ℝ (fun z => gIn G x (ccA G ϱ z Y Z) W) x X =
      -(fderiv ℝ (fun z => fderiv ℝ ϱ z Y) x X * gIn G x Z W) -
        fderiv ℝ (fun z => fderiv ℝ ϱ z Z) x X * gIn G x Y W +
        (ccDG G x X Y Z * gIn G x (ccGrad G ϱ x) W +
          gIn G x Y Z * (-ccDG G x X W (ccGrad G ϱ x) +
            fderiv ℝ (fun z => fderiv ℝ ϱ z W) x X)) := by
  have hϱ : ∀ j, DifferentiableAt ℝ (fun z => d1 ϱ j z) x :=
    fun j => cc_differentiableAt_fderiv_apply hϱ2 (axis j)
  have e : (fun z => gIn G x (ccA G ϱ z Y Z) W) = fun z =>
      -(fderiv ℝ ϱ z Y * gIn G x Z W) - fderiv ℝ ϱ z Z * gIn G x Y W +
        gIn G z Y Z * gIn G x (ccGrad G ϱ z) W := by
    funext z; exact cc_gIn_A G ϱ x z Y Z W
  have h1 := cc_differentiableAt_fderiv_apply hϱ2 Y
  have h2 := cc_differentiableAt_fderiv_apply hϱ2 Z
  have h3 := cc_differentiableAt_gIn G x hG Y Z
  have h4 := cc_differentiableAt_frozen_grad G ϱ x hG hdet hϱ W
  have H := ((h1.hasFDerivAt.mul_const (gIn G x Z W)).neg.sub
    (h2.hasFDerivAt.mul_const (gIn G x Y W))).add (h3.hasFDerivAt.mul h4.hasFDerivAt)
  have H' : HasFDerivAt (fun z => -(fderiv ℝ ϱ z Y * gIn G x Z W) -
      fderiv ℝ ϱ z Z * gIn G x Y W + gIn G z Y Z * gIn G x (ccGrad G ϱ z) W) _ x := H
  rw [e, H'.fderiv]
  simp only [add_apply, sub_apply,
    neg_apply, smul_apply, smul_eq_mul]
  rw [cc_fderiv_gIn G x hG, cc_fderiv_frozen_grad G ϱ x hG hdet hsym hϱ]
  ring

/-- The conformal curvature identity for a `G(x)`-orthonormal pair. -/
theorem cc_conformal (G : MetricField n) (ϱ : E n → ℝ) (U : Set (E n)) (hU : IsOpen U)
    (hpd : ∀ z ∈ U, (G z).PosDef) (hGs : ∀ a b, ContDiffOn ℝ ∞ (fun z => G z a b) U)
    (hϱs : ContDiffOn ℝ ∞ ϱ U) {x : E n} (hx : x ∈ U) (a b : E n)
    (haa : gIn G x a a = 1) (hbb : gIn G x b b = 1) (hab : gIn G x a b = 0) :
    gIn G x (riem (ccConf G ϱ) x a b b) a =
      gIn G x (riem G x a b b) a + covHess G ϱ x (fun i => a i) (fun i => a i) +
        covHess G ϱ x (fun i => b i) (fun i => b i) + (fderiv ℝ ϱ x a) ^ 2 +
        (fderiv ℝ ϱ x b) ^ 2 - gIn G x (ccGrad G ϱ x) (ccGrad G ϱ x) := by
  have hdetU : ∀ z ∈ U, (G z).det ≠ 0 := fun z hz => (hpd z hz).det_pos.ne'
  have hsymU : ∀ z ∈ U, (G z).transpose = G z := fun z hz => (hpd z hz).isHermitian
  have hGc : ∀ z ∈ U, ∀ a b, ContDiffAt ℝ ∞ (fun z => G z a b) z :=
    fun z hz a b => (hGs a b).contDiffAt (hU.mem_nhds hz)
  have hϱc : ∀ z ∈ U, ContDiffAt ℝ ∞ ϱ z := fun z hz => hϱs.contDiffAt (hU.mem_nhds hz)
  have hGd : ∀ z ∈ U, ∀ a b, DifferentiableAt ℝ (fun z => G z a b) z :=
    fun z hz a b => (hGc z hz a b).differentiableAt (by simp)
  have hϱd : ∀ z ∈ U, DifferentiableAt ℝ ϱ z := fun z hz => (hϱc z hz).differentiableAt (by simp)
  have hnhds : ∀ᶠ z in 𝓝 x, z ∈ U := hU.mem_nhds hx
  have hsymN : ∀ᶠ z in 𝓝 x, (G z).transpose = G z := by
    filter_upwards [hnhds] with z hz using hsymU z hz
  have hdet := hdetU x hx
  have hsym := hsymU x hx
  have hG2 : ∀ a b, ContDiffAt ℝ 2 (fun z => G z a b) x :=
    fun a b => (hGc x hx a b).of_le (by norm_cast)
  have hϱ2 : ContDiffAt ℝ 2 ϱ x := (hϱc x hx).of_le (by norm_cast)
  have hΓG := cc_christoffel_differentiableAt G x hG2 hdet
  have hh2 : ∀ a b, ContDiffAt ℝ 2 (fun z => ccConf G ϱ z a b) x := by
    intro a b
    have e : (fun z => ccConf G ϱ z a b) = fun z => Real.exp (-2 * ϱ z) * G z a b := by
      funext z; exact cc_conf_apply G ϱ z a b
    rw [e]
    exact (Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul hϱ2)).mul (hG2 a b)
  have hhdet : (ccConf G ϱ x).det ≠ 0 := by
    unfold ccConf
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.exp_pos _).ne') hdet
  have hΓh := cc_christoffel_differentiableAt (ccConf G ϱ) x hh2 hhdet
  rw [cc_riem_frozen (ccConf G ϱ) G x hΓh, cc_riem_frozen G G x hΓG]
  have hev : ∀ Y Z W, (fun z => gIn G x (chr (ccConf G ϱ) z Y Z) W) =ᶠ[𝓝 x]
      fun z => gIn G x (chr G z Y Z) W + gIn G x (ccA G ϱ z Y Z) W := by
    intro Y Z W
    filter_upwards [hnhds] with z hz
    rw [cc_chr_conf (hdetU z hz) (hsymU z hz) (hGd z hz) (hϱd z hz), cc_gIn_add_left]
  have hAd : ∀ Y Z W, DifferentiableAt ℝ (fun z => gIn G x (ccA G ϱ z Y Z) W) x := by
    intro Y Z W
    have e : (fun z => gIn G x (ccA G ϱ z Y Z) W) = fun z =>
        -(fderiv ℝ ϱ z Y * gIn G x Z W) - fderiv ℝ ϱ z Z * gIn G x Y W +
          gIn G z Y Z * gIn G x (ccGrad G ϱ z) W := by
      funext z; exact cc_gIn_A G ϱ x z Y Z W
    rw [e]
    exact (((cc_differentiableAt_fderiv_apply hϱ2 Y).mul_const _).neg.sub
      ((cc_differentiableAt_fderiv_apply hϱ2 Z).mul_const _)).add
      ((cc_differentiableAt_gIn G x (hGd x hx) Y Z).mul
        (cc_differentiableAt_frozen_grad G ϱ x (hGd x hx) hdet
          (fun j => cc_differentiableAt_fderiv_apply hϱ2 (axis j)) W))
  rw [(hev b b a).fderiv_eq, (hev a b a).fderiv_eq,
    fderiv_fun_add (cc_differentiableAt_frozen G G x hΓG b b a) (hAd b b a),
    fderiv_fun_add (cc_differentiableAt_frozen G G x hΓG a b a) (hAd a b a)]
  simp only [add_apply]
  rw [cc_fderiv_frozen_A G ϱ x (hGd x hx) hdet hsym hϱ2,
    cc_fderiv_frozen_A G ϱ x (hGd x hx) hdet hsym hϱ2]
  simp only [cc_chr_conf hdet hsym (hGd x hx) (hϱd x hx)]
  rw [cc_covHess_eq G ϱ x (fun j => cc_differentiableAt_fderiv_apply hϱ2 (axis j)),
    cc_covHess_eq G ϱ x (fun j => cc_differentiableAt_fderiv_apply hϱ2 (axis j))]
  simp only [cc_metric_compat G x hdet hsymN]
  simp only [ccA, cc_chr_add_right, cc_chr_sub_right, cc_chr_neg_right, cc_chr_smul_right,
    cc_gIn_add_left, cc_gIn_sub_left, cc_gIn_neg_left, cc_gIn_smul_left,
    cc_gIn_add_right, cc_gIn_sub_right, cc_gIn_neg_right, cc_gIn_smul_right,
    cc_gIn_grad G ϱ x hdet hsym]
  have hQ : ∀ U V, gIn G x U V = gIn G x V U := cc_gIn_symm G x hsym
  have hgr : ∀ W, gIn G x W (ccGrad G ϱ x) = fderiv ℝ ϱ x W := fun W => by
    rw [hQ, cc_gIn_grad G ϱ x hdet hsym]
  have hΓ : ∀ U V, chr G x U V = chr G x V U := cc_chr_symm G x hsymN
  have hba : gIn G x b a = 0 := by rw [hQ]; exact hab
  simp only [hgr, map_add, map_sub, map_neg, map_smul, smul_eq_mul]
  simp only [hQ, hΓ, haa, hbb, hab, hba]
  ring

end D1
end LocalCalderon.Thm21.Geom
