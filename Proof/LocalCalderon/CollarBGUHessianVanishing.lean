module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open Filter Set
open scoped ContDiff Topology
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A symmetric bilinear defect annihilating a radial vector field has zero
first derivative at the centre when the defect vanishes there and the radial
field has a nonzero scalar linearization. -/
theorem fderiv_bilinear_defect_eq_zero {H : X → X →L[ℝ] X →L[ℝ] ℝ}
    {W : X → X} {x : X} {μ : ℝ} (hμ : μ ≠ 0)
    (hH : ContDiffAt ℝ 2 H x) (hW : ContDiffAt ℝ 2 W x)
    (hH₀ : H x = 0) (hW₀ : W x = 0)
    (hW₁ : fderiv ℝ W x = μ • ContinuousLinearMap.id ℝ X)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ u v, H y u v = H y v u)
    (hkill : ∀ᶠ y in 𝓝 x, H y (W y) = 0) :
    fderiv ℝ H x = 0 := by
  let T := fderiv ℝ H x
  have hTdiag (u : X) : T u u = 0 := by
    let φ : ℝ → X := fun t => x + t • u
    let a := H ∘ φ
    let b := W ∘ φ
    let c : ℝ → X →L[ℝ] ℝ := fun t => a t (b t)
    have hφ : HasDerivAt φ u 0 := by
      simpa only [φ, one_smul, id_eq] using
        ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hφ₀ : φ 0 = x := by simp [φ]
    have hφd : ContDiff ℝ 2 φ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have ha : ContDiffAt ℝ 2 a 0 := (hφ₀.symm ▸ hH).comp 0 hφd.contDiffAt
    have hb : ContDiffAt ℝ 2 b 0 := (hφ₀.symm ▸ hW).comp 0 hφd.contDiffAt
    have ha₀ : a 0 = 0 := by simp only [a, Function.comp_apply, hφ₀, hH₀]
    have hb₀ : b 0 = 0 := by simp only [b, Function.comp_apply, hφ₀, hW₀]
    have ha₁ : deriv a 0 = T u := by
      have hh : HasFDerivAt H T (φ 0) := hφ₀.symm ▸ (hH.differentiableAt (by norm_num)).hasFDerivAt
      have hd := (hh.comp (0 : ℝ) hφ.hasFDerivAt).hasDerivAt
      change HasDerivAt a (T ((1 : ℝ) • u)) 0 at hd
      simpa only [one_smul] using hd.deriv
    have hb₁ : deriv b 0 = μ • u := by
      have hh : HasFDerivAt W (μ • ContinuousLinearMap.id ℝ X) (φ 0) := by
        rw [hφ₀, ← hW₁]
        exact (hW.differentiableAt (by norm_num)).hasFDerivAt
      have hd := (hh.comp (0 : ℝ) hφ.hasFDerivAt).hasDerivAt
      change HasDerivAt b (μ • ((1 : ℝ) • u)) 0 at hd
      simpa only [one_smul] using hd.deriv
    have hc : c =ᶠ[𝓝 0] fun _ => 0 := by
      have hh := hφ.continuousAt
      rw [ContinuousAt, hφ₀] at hh
      exact hh.eventually hkill
    have had : DifferentiableAt ℝ (deriv a) 0 :=
      ((ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
    have hbd : DifferentiableAt ℝ (deriv b) 0 :=
      ((hb.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
    have hcd : deriv c =ᶠ[𝓝 0] fun t => deriv a t (b t) + a t (deriv b t) := by
      filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with t hat hbt
      exact (((hat.differentiableAt (by norm_num)).hasDerivAt).clm_apply
        ((hbt.differentiableAt (by norm_num)).hasDerivAt)).deriv
    have hdd : deriv (deriv c) 0 = (2 * μ) • T u u := by
      rw [hcd.deriv_eq]
      have hh := (had.hasDerivAt.clm_apply (hb.differentiableAt (by norm_num)).hasDerivAt).add
        ((ha.differentiableAt (by norm_num)).hasDerivAt.clm_apply hbd.hasDerivAt)
      have hh' := hh.deriv
      simp only [ha₀, hb₀, map_zero, zero_apply, zero_add, add_zero,
        ha₁, hb₁, map_smul, two_mul, add_smul] at hh' ⊢
      change deriv ((fun t => deriv a t (b t)) + (fun t => a t (deriv b t))) 0 = _
      exact hh'
    have hz : deriv (deriv c) 0 = 0 := by rw [hc.deriv.deriv_eq]; simp
    rw [hz] at hdd
    exact (smul_eq_zero.mp hdd.symm).resolve_left (mul_ne_zero (by norm_num) hμ)
  have hTsym (u v w : X) : T u v w = T u w v := by
    have hloc : (fun y => H y v w) =ᶠ[𝓝 x] (fun y => H y w v) :=
      hsym.mono fun _ hy => hy v w
    let L : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) v)
    let R : (X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (X →L[ℝ] ℝ) w)
    have hL := (L.hasFDerivAt.comp x (hH.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have hR := (R.hasFDerivAt.comp x (hH.differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have heq := hloc.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (L ∘ H) x = fderiv ℝ (R ∘ H) x at heq
    rw [hL, hR] at heq
    exact DFunLike.congr_fun heq u
  have hTanti (u v w : X) : T u v w + T v u w = 0 := by
    have hh := DFunLike.congr_fun (hTdiag (u + v)) w
    have hu := DFunLike.congr_fun (hTdiag u) w
    have hv := DFunLike.congr_fun (hTdiag v) w
    rw [T.map_add u v] at hh
    change ((T u (u + v)) + (T v (u + v))) w = _ at hh
    rw [map_add, map_add] at hh
    change (T u u w + T u v w) + (T v u w + T v v w) = 0 at hh
    change T u u w = 0 at hu
    change T v v w = 0 at hv
    linarith
  change T = 0
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change T u v w = 0
  linarith [hTsym u v w, hTsym v u w, hTsym w u v, hTanti u v w, hTanti u w v, hTanti v w u]

end LocalCalderon.Thm21.Geom.BG
