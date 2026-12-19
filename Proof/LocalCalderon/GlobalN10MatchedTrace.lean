module

public import Proof.LocalCalderon.GlobalN10InverseLift
import Proof.LocalCalderon.GlobalN10MagneticCauchy
import Proof.LocalCalderon.GlobalN10TraceUniqueness
public import Proof.LocalCalderon.GlobalN10BoundaryIntegral
import Mathlib

/-! # N10: the matching Cauchy pair on the seam determines the transported trace -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem greenPair_sub_solution {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A)
    {q u v h l w : M → ℂ} {Du Dv : Form (m + 1) M}
    (hq : ContMDiff J Cc ∞ q) (hu : H2Trace u Du h) (hv : H2Trace v Dv l)
    (hw : ContMDiff J Cc ∞ w) :
    greenPair g μ A q (u - v) (Du - Dv) w =
      greenPair g μ A q u Du w - greenPair g μ A q v Dv w := by
  simp only [greenPair_eq_integral]
  rw [← integral_sub (integrable_gI g hμ hA hu hq hw) (integrable_gI g hμ hA hv hq hw)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  unfold gI
  simp only [Pi.sub_apply, _root_.sub_apply]
  have hs :
      (∑ i, ∑ j, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (Du x (basisAt x i) - Dv x (basisAt x i) + Complex.I * A x (basisAt x i) * (u x - v x)) *
        ((show ℂ from mfderiv J Cc w x (basisAt x j)) - Complex.I * A x (basisAt x j) * w x)) =
      (∑ i, ∑ j, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (Du x (basisAt x i) + Complex.I * A x (basisAt x i) * u x) *
        ((show ℂ from mfderiv J Cc w x (basisAt x j)) - Complex.I * A x (basisAt x j) * w x)) -
      (∑ i, ∑ j, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (Dv x (basisAt x i) + Complex.I * A x (basisAt x i) * v x) *
        ((show ℂ from mfderiv J Cc w x (basisAt x j)) - Complex.I * A x (basisAt x j) * w x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  ring

theorem matched_trace_from_seam (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} {q : M → ℂ} {q' : N → ℂ}
    (hA : SmoothForm A) (hq : ContMDiff J Cc ∞ q)
    {Γ₀ Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ₀ : Patch (m + 1) Γ₀) (hsub : Γ₀ ⊆ Γ)
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    (Φ : M ≃ₘ⟮J, J⟯ N) {c : M → ℝ} {κ : M → ℂ}
    (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J Cc ∞ κ) (hpos : ∀ x, 0 < c x ∧ κ x ≠ 0)
    (hG : ∀ x, GaugeAt g g' A A' q q' Φ c κ x)
    (hF : EqOn Φ ι Γ₀) (hc₀ : EqOn c 1 Γ₀) (hκ₀ : EqOn κ 1 Γ₀)
    (hN : ∀ x : (J).boundary M, (x : M) ∈ Γ₀ → normalDerivative g c x = 0)
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    {v : N → ℂ} {Dv : Form (m + 1) N} {l : N → ℂ}
    (hu : SolutionWithTrace g μ Γ A q u Du h) (hv : SolutionWithTrace g' ν Δ A' q' v Dv l)
    (hm : EqOn h (l ∘ ι) Γ)
    (hp : ∀ a b, TestTrace (m + 1) Γ a → TestTrace (m + 1) Δ b →
      EqOn a (b ∘ ι) Γ → greenPair g μ A q u Du a = greenPair g' ν A' q' v Dv b) :
    let H : M → ℂ := fun x => ((c x : ℂ) * κ x) * l (Φ x)
    EqOn h H ((J).boundary M) ∧
      ∀ w, ContMDiff J Cc ∞ w →
        greenPair g μ A q u Du w =
          greenPair g' ν A' q' v Dv (fun y =>
            ((c (Φ.symm y) : ℂ)⁻¹ * κ (Φ.symm y)) * w (Φ.symm y)) +
            gaugeBoundaryIntegral g c H (fun x => (c x : ℂ)⁻¹ * w x) := by
  obtain ⟨DU, hLift⟩ := lift_response hn hμ hν hA hq Φ hc hκ hpos hG hv.1.1 hv.2.1 hv.2.2
  let U : M → ℂ := fun x => ((c x : ℂ) * κ x) * v (Φ x)
  let H : M → ℂ := fun x => ((c x : ℂ) * κ x) * l (Φ x)
  obtain ⟨hHs, hHU, hUsol, hUpair⟩ := hLift
  have hDiff : H2Trace (u - U) (Du - DU) (h - H) := h2Trace_sub hu.1.1 hHs hu.2.1 hHU
  have hDiffs : ContMDiff J Cc ∞ (h - H) := hu.1.1.sub hHs
  have hDiff₀ : EqOn (h - H) 0 Γ₀ := by
    intro x hx
    change h x - ((c x : ℂ) * κ x) * l (Φ x) = 0
    rw [hF hx, hc₀ hx, hκ₀ hx, hm (hsub hx)]
    simp
  have hDiffsol (w : M → ℂ) (hw : ContMDiff J Cc ∞ w) (hw0 : EqOn w 0 ((J).boundary M)) :
      greenPair g μ A q (u - U) (Du - DU) w = 0 := by
    rw [greenPair_sub_solution hμ hA hq hu.2.1 hHU hw,
      hu.2.2 w hw hw0, hUsol w hw hw0, sub_self]
  have hDiffflux (w : M → ℂ) (hw : TestTrace (m + 1) Γ₀ w) :
      greenPair g μ A q (u - U) (Du - DU) w = 0 := by
    let r : M → ℂ := fun x => (c x : ℂ)⁻¹ * κ x
    let W : N → ℂ := fun y => r (Φ.symm y) * w (Φ.symm y)
    have hR : ContMDiff J Cc ∞ r := contMDiff_mul_C
      (contMDiff_inv_C (contMDiff_ofReal_C hc)
        (fun x => Complex.ofReal_ne_zero.2 (hpos x).1.ne')) hκ
    have hWs : ContMDiff J Cc ∞ W := contMDiff_mul_C (hR.comp Φ.symm.contMDiff)
      (hw.1.comp Φ.symm.contMDiff)
    have hW₀ : Supported (n := m + 1) (Φ '' Γ₀) W :=
      supported_transport Φ rfl hw.2 r
    have hWΔ : Supported (n := m + 1) Δ W := hW₀.trans (preimage_mono (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hF hx]
      exact hι.1.mapsTo (hsub hx)))
    have hww : EqOn w (W ∘ ι) Γ := by
      intro x hx
      by_cases h₀ : x ∈ Γ₀
      · change w x = r (Φ.symm (ι x)) * w (Φ.symm (ι x))
        rw [← hF h₀, Φ.symm_apply_apply]
        simp [r, hc₀ h₀, hκ₀ h₀]
      · have hbd : x ∈ (J).boundary M := hΓ.2.1 hx
        have hwx := supported_zero hw.2 hbd h₀
        change w x = W (ι x)
        rw [hwx]
        symm
        exact supported_zero hW₀ (hΔ.2.1 (hι.1.mapsTo hx)) (by
          rintro ⟨y, hy, hxy⟩
          rw [hF hy] at hxy
          exact h₀ (hι.1.injOn (hsub hy) hx hxy ▸ hy))
    have hpair := hp w W ⟨hw.1, hw.2.trans (preimage_mono hsub)⟩ ⟨hWs, hWΔ⟩ hww
    rw [greenPair_sub_solution hμ hA hq hu.2.1 hHU hw.1, hUpair w hw.1]
    change greenPair g μ A q u Du w -
      (greenPair g' ν A' q' v Dv W + gaugeBoundaryIntegral g c H (fun x => (c x : ℂ)⁻¹ * w x)) = 0
    rw [boundary_integral_eq_zero_on g hw.2 hN, add_zero, hpair, sub_self]
  have hz := magnetic_boundary_ucp hμ hA hq hΓ₀
    (fun p => ⟨(hDiff p).1, fun i => ((hDiff p).2.1 i).1⟩)
    (trace_byParts_observed hDiffs hDiff hΓ₀ hDiff₀) hDiffsol hDiffflux
  have hZ := trace_zero_of_ae_zero hμ hDiffs hDiff hz
  refine ⟨fun x hx => sub_eq_zero.mp (hZ hx), ?_⟩
  intro w hw
  have hdz := first_jet_zero_of_ae_zero hμ hDiff hz
  have h0 : greenPair g μ A q (u - U) (Du - DU) w = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz, hdz] with x hx hdx
    change (u - U) x = 0 at hx
    change _ + _ = 0
    have hsub : ∀ z : TangentSpace J x, (Du - DU) x z = 0 :=
      fun z => DFunLike.congr_fun hdx z
    simp only [hx, hsub, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  rw [greenPair_sub_solution hμ hA hq hu.2.1 hHU hw] at h0
  rw [sub_eq_zero.mp h0]
  exact hUpair w hw

end LocalCalderon.Global.N10
