module

public import Proof.LocalCalderon.GlobalN10InteriorGauge
import Proof.LocalCalderon.GlobalN10GaugeAlgebra
import Proof.LocalCalderon.GlobalN10BoundaryWeights
import Proof.LocalCalderon.GaugeSufficiencyBdry
import Proof.LocalCalderon.Divergence
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import Mathlib

/-! # N0: composition and inversion of gauges on measured patches -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Filter Bundle
open scoped ContDiff Manifold Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {m : ℕ} {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) P] [IsManifold (𝓡∂ (m + 1)) ∞ P]

local notation "J" => 𝓡∂ (m + 1)
local notation "T" => TangentSpace (𝓡∂ (m + 1))
local notation "Jb" => 𝓘(ℝ, E m)
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem patch_deriv_zero (g : Metric (m + 1) M) {Γ : Set M} (hΓ : Patch (m + 1) Γ)
    {c : M → ℝ} (hc : EqOn c 1 Γ) (x : M) (hx : x ∈ Γ)
    (hf : flux g c x 0 (extChartAt J x x) = 0) : mfderiv J Rr c x = 0 := by
  let := g.rb
  have := g.isContinuousRiemannianBundle
  let y : (J).boundary M := ⟨x, hΓ.2.1 hx⟩
  have hloc : c ∘ (Subtype.val : (J).boundary M → M) =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [hΓ.2.2.mem_nhds (show y ∈ ((↑) ⁻¹' Γ : Set ((J).boundary M)) from hx)]
      with z hz
    exact hc hz
  have hgrad : TauCeti.Manifold.mgradient J c x = 0 := by
    have hn : TauCeti.Manifold.mgradient J c x ∈
        TauCeti.orthogonalNormalSpace Jb J (Subtype.val : (J).boundary M → M) y := by
      refine TauCeti.mem_orthogonalNormalSpace_iff.2 (fun u => ?_)
      exact (real_inner_comm _ _).trans
        (TauCeti.Manifold.inner_mgradient_mfderiv_eq_zero_of_eventuallyEq_const y u hloc)
    rw [TauCeti.orthogonalNormalSpace_subtypeVal_boundary_eq_span] at hn
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hn
    have hnormal : inner ℝ (TauCeti.Manifold.mgradient J c x) (TauCeti.outwardUnitNormal y) = 0 := by
      rw [← grad_eq_mgradient g c x, Metric.rb_inner, inner_grad_left]
      exact LocalCalderon.normal_deriv_zero g c x y.2 hf
    rw [← hs, real_inner_smul_left, real_inner_self_eq_norm_sq,
      TauCeti.norm_outwardUnitNormal] at hnormal
    have hs0 : s = 0 := by simpa using hnormal
    rw [← hs, hs0, zero_smul]
  have h0 := TauCeti.Manifold.mgradient_eq_zero_iff.mp hgrad
  ext v
  exact congrArg (fun L : T x →L[ℝ] ℝ => L v) h0

omit [IsManifold (𝓡∂ (m + 1)) ∞ M] in
theorem mfderiv_mul_zero {c d : M → ℝ} {x : M} (hc : MDifferentiableAt J Rr c x)
    (hd : MDifferentiableAt J Rr d x) (hcz : mfderiv J Rr c x = 0)
    (hdz : mfderiv J Rr d x = 0) : mfderiv J Rr (fun y => c y * d y) x = 0 := by
  have hcz' : mvfderiv J c x = 0 := hcz
  have hdz' : mvfderiv J d x = 0 := hdz
  have hh := TauCeti.mvfderiv_smul_algebra (F := ℝ) (𝕜' := ℝ) (a := c) (g := d) hc hd
  rw [hcz', hdz'] at hh
  ext v
  have hv := congrArg (fun L : T x →L[ℝ] ℝ => L v) hh
  simp only [smul_zero, ContinuousLinearMap.zero_smulRight, add_zero,
    zero_apply] at hv
  exact hv

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

theorem gauges_compose (hn : 3 ≤ m + 1)
    {g₁ : Metric (m + 1) M} {g₂ : Metric (m + 1) N} {g₃ : Metric (m + 1) P}
    {A₁ : Form (m + 1) M} {A₂ : Form (m + 1) N} {A₃ : Form (m + 1) P}
    {q₁ : M → ℂ} {q₂ : N → ℂ} {q₃ : P → ℂ} {Γ : Set M} {ι : M → N} {ι' : N → P}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) (ι '' Γ))
    (h : Gauges g₁ g₂ Γ ι A₁ A₂ q₁ q₂) (h' : Gauges g₂ g₃ (ι '' Γ) ι' A₂ A₃ q₂ q₃) :
    Gauges g₁ g₃ Γ (ι' ∘ ι) A₁ A₃ q₁ q₃ := by
  obtain ⟨Φ, c, κ, hΦ, hc, hκ, h0, hcΓ, hκΓ, hflux, hG⟩ := h
  obtain ⟨Ψ, d, κ₂, hΨ, hd, hκ₂, h1, hdΔ, hκ₂Δ, hflux', hG'⟩ := h'
  let f : M → ℝ := fun x => c x * d (Φ x)
  let η : M → ℂ := fun x => κ x * κ₂ (Φ x)
  have hmem x (hx : x ∈ Γ) : Φ x ∈ ι '' Γ := ⟨x, hx, (hΦ hx).symm⟩
  refine ⟨Φ.trans Ψ, f, η, ?_, hc.mul (hd.comp Φ.contMDiff), contMDiff_mul_C hκ
    (hκ₂.comp Φ.contMDiff), ?_, ?_, ?_, ?_, gaugeAt_compose hn Φ Ψ hc hd hκ hκ₂ h0 h1 hG hG'⟩
  · intro x hx
    change Ψ (Φ x) = ι' (ι x)
    rw [hΨ (hmem x hx), hΦ hx]
  · exact fun x => ⟨mul_pos (h0 x).1 (h1 (Φ x)).1, mul_ne_zero (h0 x).2 (h1 (Φ x)).2⟩
  · intro x hx
    simp [f, hcΓ hx, hdΔ (hmem x hx)]
  · intro x hx
    simp [η, hκΓ hx, hκ₂Δ (hmem x hx)]
  · intro x hx
    have hmc := hc.mdifferentiableAt (x := x) (by simp)
    have hmd := hd.mdifferentiableAt (x := Φ x) (by simp)
    have hmΦ := Φ.mdifferentiable (by simp) x
    have hcx := patch_deriv_zero g₁ hΓ hcΓ x hx (hflux x hx)
    have hdx := patch_deriv_zero g₂ hΔ hdΔ (Φ x) (hmem x hx) (hflux' _ (hmem x hx))
    have hdz : mfderiv J Rr (d ∘ (Φ : M → N)) x = 0 := by
      rw [mfderiv_comp x hmd hmΦ, hdx, ContinuousLinearMap.zero_comp]
    have hz : mfderiv J Rr f x = 0 := mfderiv_mul_zero hmc (hmd.comp x hmΦ) hcx hdz
    exact flux_eq_zero_of_normalDerivative g₁ f ⟨x, hΓ.2.1 hx⟩
      (normalDerivative_eq_zero_of_mfderiv g₁ f ⟨x, hΓ.2.1 hx⟩ hz)

theorem gauges_inverse_id (hn : 3 ≤ m + 1)
    {g₁ g₂ : Metric (m + 1) M} {A₁ A₂ : Form (m + 1) M} {q₁ q₂ : M → ℂ} {Γ : Set M}
    (hΓ : Patch (m + 1) Γ) (h : Gauges g₁ g₂ Γ id A₁ A₂ q₁ q₂) :
    Gauges g₂ g₁ Γ id A₂ A₁ q₂ q₁ := by
  obtain ⟨Φ, c, κ, hΦ, hc, hκ, h0, hcΓ, hκΓ, hflux, hG⟩ := h
  let s : M → ℝ := fun x => (c (Φ.symm x))⁻¹
  let η : M → ℂ := fun x => (κ (Φ.symm x))⁻¹
  have hs : ContMDiff J Rr ∞ s := by
    intro x
    exact (contDiffAt_inv ℝ (h0 (Φ.symm x)).1.ne').contMDiffAt.comp x
      ((hc.comp Φ.symm.contMDiff) x)
  have hη := contMDiff_inv_C (hκ.comp Φ.symm.contMDiff) (fun x => (h0 (Φ.symm x)).2)
  have hΦi (x : M) (hx : x ∈ Γ) : Φ.symm x = x := by
    calc
      Φ.symm x = Φ.symm (Φ x) := congrArg Φ.symm (hΦ hx).symm
      _ = x := Φ.symm_apply_apply x
  refine ⟨Φ.symm, s, η, fun x hx => hΦi x hx, hs, hη, ?_, ?_, ?_, ?_,
    gaugeAt_inverse hn Φ hc hκ h0 hG⟩
  · exact fun x => ⟨inv_pos.2 (h0 (Φ.symm x)).1, inv_ne_zero (h0 (Φ.symm x)).2⟩
  · intro x hx
    simp [s, hΦi x hx, hcΓ hx]
  · intro x hx
    simp [η, hΦi x hx, hκΓ hx]
  · intro x hx
    have hz := patch_deriv_zero g₁ hΓ hcΓ x hx (hflux x hx)
    have hm := (hc.comp Φ.symm.contMDiff).mdifferentiableAt (x := x) (by simp)
    have hc0 : mfderiv J Rr (c ∘ (Φ.symm : M → M)) x = 0 := by
      rw [mfderiv_comp x (hc.mdifferentiableAt (by simp)) (Φ.symm.mdifferentiable (by simp) x)]
      rw [hΦi x hx, hz, ContinuousLinearMap.zero_comp]
    have hi : MDifferentiableAt Rr Rr (Inv.inv : ℝ → ℝ) ((c ∘ (Φ.symm : M → M)) x) :=
      ((contDiffAt_inv ℝ (h0 (Φ.symm x)).1.ne') :
        ContDiffAt ℝ ∞ (Inv.inv : ℝ → ℝ) (c (Φ.symm x))).contMDiffAt.mdifferentiableAt (by simp)
    have hsz : mfderiv J Rr s x = 0 := by
      change mfderiv J Rr ((Inv.inv : ℝ → ℝ) ∘ (c ∘ (Φ.symm : M → M))) x = 0
      rw [mfderiv_comp x hi hm, hc0, ContinuousLinearMap.comp_zero]
    exact flux_eq_zero_of_normalDerivative g₂ s ⟨x, hΓ.2.1 hx⟩
      (normalDerivative_eq_zero_of_mfderiv g₂ s ⟨x, hΓ.2.1 hx⟩ hsz)

end LocalCalderon.Global.N10
