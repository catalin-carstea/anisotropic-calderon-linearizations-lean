module

public import Proof.LocalCalderon.CollarCurvJet
import Mathlib

/-! # D4 (curvature), TeX 924–928 -/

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

theorem cc_r_pos (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (x : E n) : 0 < C.r m s x := by
  have := RadiusAux.wS_pos s (C.t x) hs
  simp only [Collar.r, rS, hs.ne', ite_false]
  positivity

theorem cc_h_conf (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) :
    C.h m s 0 = ccConf C.g (C.vr m s) := by
  funext z
  have hr := cc_r_pos C m hs z
  have e : Real.exp (-2 * Real.log (C.r m s z)) = (C.r m s z ^ 2)⁻¹ := by
    have : -2 * Real.log (C.r m s z) = Real.log ((C.r m s z ^ 2)⁻¹) := by
      rw [Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this, Real.exp_log (by positivity)]
  simp only [Collar.h, ccConf, Collar.vr, Collar.g, e]

theorem cc_gIn_smul_metric (G : MetricField n) (c : E n → ℝ) (x U V : E n) :
    gIn (fun z => c z • G z) x U V = c x * gIn G x U V := by
  unfold gIn gInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

end D1

open D1 in
/-- **D4 (curvature)**, TeX 924–928: `r^{-2} sec_h(E) ≤ -c β` on the band
`{x ∈ Ωc, |t| < 1/16}` (so along every segment used by `index_bound`), `c` depending only on
the uniform bounds (not on `m, s`, dilation).  (`h = h₁ = r^{-2}γ₁`.) -/
theorem curvature (K : ℕ → ℝ) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ x ∈ C.Band, ∀ e₁ e₂ : E n, gIn C.g x e₁ e₁ = 1 → gIn C.g x e₂ e₂ = 1 →
        gIn C.g x e₁ e₂ = 0 →
          (C.r m s x ^ 2)⁻¹ * sec (C.h m s 0) x e₁ e₂ ≤ -c * C.β m s x := by
  set c₁ : ℝ := 1 / (1 + Real.log (1 + Real.exp (1 / 16))) with hc₁def
  have hc₁ : 0 < c₁ := by
    have := RadiusAux.log_exp_add_one_pos (1 / 16 : ℝ)
    rw [hc₁def]; positivity
  set c : ℝ := 1 / (2 * max (K 0) 1) with hcdef
  have hc : 0 < c := by
    have : 0 < max (K 0) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [hcdef]; positivity
  set R : ℝ := ccRB n (ccBK K) with hRdef
  refine ⟨c, hc, max 2 ⌈R / (c * c₁)⌉₊, ?_⟩
  intro m hm s hs C hB x hx e₁ e₂ h11 h22 h12
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hmR : R / (c * c₁) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
  have hxΩc : x ∈ C.Ωc := hx.1
  have hxΩ : x ∈ C.Ω := C.Ωc_sub hxΩc
  have hK := cc_K0_pos C hB hxΩ
  have hcs : (K 0)⁻¹ ≤ C.cstar := hB.2.2.2.2.2.2.2.1
  have hc2 : 2 * c ≤ C.cstar := by
    have hmx : K 0 ≤ max (K 0) 1 := le_max_left _ _
    have : 2 * c = (max (K 0) 1)⁻¹ := by rw [hcdef]; field_simp
    rw [this]
    exact (inv_anti₀ hK hmx).trans hcs
  have ht : C.ψ x - C.t₀ ≤ 1 / 16 := le_of_lt (abs_lt.mp hx.2).2
  have hβ : (m : ℝ) * c₁ ≤ C.β m s x := by
    rw [β_eq C m hs.1]
    have := RadiusAux.logSlope_uniform_lower_bound s (C.ψ x - C.t₀) (1 / 16) hs.1 hs.2 ht
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)
  have hβR : R ≤ c * C.β m s x := by
    have h1 : R ≤ (m : ℝ) * (c * c₁) := by
      rwa [div_le_iff₀ (mul_pos hc hc₁)] at hmR
    nlinarith
  -- reduce `r⁻² sec_h` to the `g`-curvature of `h`
  have hr := cc_r_pos C m hs.1 x
  set ρ : ℝ := (C.r m s x ^ 2)⁻¹ with hρ
  have hρpos : 0 < ρ := by positivity
  have hhs : C.h m s 0 = fun z => (C.r m s z ^ 2)⁻¹ • C.g z := by
    funext z; simp [Collar.h, Collar.g]
  have key : ρ * sec (C.h m s 0) x e₁ e₂ = gIn C.g x (riem (C.h m s 0) x e₁ e₂ e₂) e₁ := by
    unfold sec
    conv_lhs => rw [hhs]
    simp only [cc_gIn_smul_metric, h11, h22, h12]
    rw [← hhs]
    rw [← hρ]
    field_simp
    ring
  rw [key, cc_h_conf C m hs.1]
  -- the conformal identity on the collar
  have hGs : ∀ a b, ContDiffOn ℝ ∞ (fun z => C.g z a b) C.Ωc := by
    intro a b
    have e : (fun z => C.g z a b) = fun z => ccPhi C.ε C.vert z * C.gm 0 z a b := by
      funext z; exact cc_g_entry C z a b
    rw [e]
    exact (cc_contDiff_phi C.ε C.vert).contDiffOn.mul ((C.gm_smooth 0 a b).mono C.Ωc_sub)
  have hϱs : ContDiffOn ℝ ∞ (C.vr m s) C.Ωc := by
    rw [vr_eq C m hs.1]
    exact (contDiff_fprof m hs.1 C.t₀).comp_contDiffOn C.ψ_smooth
  rw [cc_conformal C.g (C.vr m s) C.Ωc C.Ωc.isOpen (fun z hz => posDef_g C hz) hGs hϱs hxΩc
    e₁ e₂ h11 h22 h12]
  have hT := trace_le C m hm2 hs.1 hxΩc e₁ e₂ h11 h22 h12
  have hBes := bessel C.g x (posDef_g C hxΩc) (fun l => d1 (C.vr m s) l x)
    (fun i => e₁ i) (fun i => e₂ i) h11 h22 h12
  have e1 : ∀ v : E n, fderiv ℝ (C.vr m s) x v = ∑ i, d1 (C.vr m s) i x * v i := by
    intro v; rw [cc_fderiv_apply]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : gIn C.g x (ccGrad C.g (C.vr m s) x) (ccGrad C.g (C.vr m s) x) =
      gInner C.g x (fun k => ∑ l, (C.g x)⁻¹ k l * d1 (C.vr m s) l x)
        (fun k => ∑ l, (C.g x)⁻¹ k l * d1 (C.vr m s) l x) := by
    unfold gIn; simp only [cc_grad_apply]
  rw [e1, e1, e2]
  have hu1 := cc_collar_unit C hB hxΩ e₁ h11
  have hu2 := cc_collar_unit C hB hxΩ e₂ h22
  have hJ : ccJet C.g x (ccBK K) := cc_collar_jet C hB hxΩ 0
  have hRb := cc_riem_bound hJ e₁ e₂ e₂ e₁ hu1 hu2 hu2 hu1
  have hRb' := (abs_le.mp hRb).2
  rw [← hRdef] at hRb'
  have hβ0 : 0 ≤ C.β m s x := le_trans (by positivity) hβ
  nlinarith

end LocalCalderon.Thm21.Geom
