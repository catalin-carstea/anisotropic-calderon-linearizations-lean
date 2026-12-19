module

public import Proof.LocalCalderon.GlobalN10BoundaryWeights
import Proof.LocalCalderon.GlobalN10PatchIdentity
import Proof.LocalCalderon.GlobalN10MatchedTrace
import Proof.LocalCalderon.GlobalN10PointTrace
import Proof.LocalCalderon.GlobalN10BoundaryIntegral
import Proof.LocalCalderon.GlobalN10ConormalWeight
import Mathlib

/-! # N10: gauge normalization on the whole measured patch -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

/-- Boundary determination supplies a nonzero tangential direction on which the
metrics agree. This is the part of the boundary result used to normalize the scale. -/
def TangentialMetricAgreement (g : Metric n M) (g' : Metric n N) (Γ : Set M) (ι : M → N) :=
  ∀ (Φ : M ≃ₘ⟮𝓡∂ n, 𝓡∂ n⟯ N), EqOn Φ ι Γ → ∀ x ∈ Γ,
    ∃ v : TangentSpace (𝓡∂ n) x, v ≠ 0 ∧
      g'.inner (Φ x) (mfderiv (𝓡∂ n) (𝓡∂ n) Φ x v) (mfderiv (𝓡∂ n) (𝓡∂ n) Φ x v) =
        g.inner x v v

section Measured

variable {m : ℕ} {P Q : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [ConnectedSpace P] [ChartedSpace (EuclideanHalfSpace (m + 1)) P] [IsManifold (𝓡∂ (m + 1)) ∞ P]
  [MeasurableSpace P] [BorelSpace P] [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) Q] [IsManifold (𝓡∂ (m + 1)) ∞ Q]
  [MeasurableSpace Q] [BorelSpace Q]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

theorem measured_gauge (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) P} {g' : Metric (m + 1) Q} {μ : Measure P} {ν : Measure Q}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {A : Form (m + 1) P} {A' : Form (m + 1) Q} {q : P → ℂ} {q' : Q → ℂ}
    (hA : SmoothForm A) (hq : ContMDiff J Cc ∞ q)
    {Γ₀ Γ : Set P} {Δ : Set Q} {ι : P → Q}
    (hΓ₀ : Patch (m + 1) Γ₀) (hsub : Γ₀ ⊆ Γ)
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    (Φ : P ≃ₘ⟮J, J⟯ Q) {c : P → ℝ} {κ : P → ℂ}
    (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J Cc ∞ κ) (hpos : ∀ x, 0 < c x ∧ κ x ≠ 0)
    (hG : ∀ x, GaugeAt g g' A A' q q' Φ c κ x)
    (hF : EqOn Φ ι Γ₀) (hc₀ : EqOn c 1 Γ₀) (hκ₀ : EqOn κ 1 Γ₀)
    (hN : ∀ x ∈ Γ₀, mfderiv J Rr c x = 0)
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q') :
    Gauges g g' Γ ι A A' q q' := by
  have hnormal (x : (J).boundary P) (hx : (x : P) ∈ Γ₀) :
      normalDerivative g c x = 0 := normalDerivative_eq_zero_of_mfderiv g c x (hN x hx)
  have hresp {u : P → ℂ} {Du : Form (m + 1) P} {h : P → ℂ}
      (hu : SolutionWithTrace g μ Γ A q u Du h) :
      ∃ v Dv l, SolutionWithTrace g' ν Δ A' q' v Dv l ∧ EqOn h (l ∘ ι) Γ ∧
        (∀ a b, TestTrace (m + 1) Γ a → TestTrace (m + 1) Δ b →
          EqOn a (b ∘ ι) Γ → greenPair g μ A q u Du a = greenPair g' ν A' q' v Dv b) ∧
        EqOn h (fun x => ((c x : ℂ) * κ x) * l (Φ x)) ((J).boundary P) ∧
        ∀ w, ContMDiff J Cc ∞ w →
          greenPair g μ A q u Du w =
            greenPair g' ν A' q' v Dv (fun y =>
              ((c (Φ.symm y) : ℂ)⁻¹ * κ (Φ.symm y)) * w (Φ.symm y)) +
              gaugeBoundaryIntegral g c (fun x => ((c x : ℂ) * κ x) * l (Φ x))
                (fun x => (c x : ℂ)⁻¹ * w x) := by
    obtain ⟨v, Dv, l, hv, heq, hpair⟩ := hD u Du h hu
    have h := matched_trace_from_seam hn hμ hν hA hq hΓ₀ hsub hΓ hΔ hι Φ hc hκ hpos
      hG hF hc₀ hκ₀ hnormal hu hv heq hpair
    exact ⟨v, Dv, l, hv, heq, hpair, h⟩
  obtain ⟨hFΓ, haΓ⟩ := patch_identity_of_admissible_responses (by omega : 2 ≤ m + 1)
    hμ hA hq hΓ hι Φ (fun x => (c x : ℂ) * κ x) (fun u Du h hu => by
      obtain ⟨v, Dv, l, hv, heq, _, htrace, _⟩ := hresp hu
      exact ⟨l, hv.1, heq, fun x hx => htrace (hΓ.2.1 hx)⟩)
  have himg : Φ '' Γ = Δ := (hFΓ.image_eq).trans hι.1.image_eq
  have hcΓ : EqOn c 1 Γ := by
    obtain ⟨y, hy⟩ := hΓ₀.1
    refine conformal_patch_of_weighted_flux (by omega : 2 ≤ m + 1) hμ hA hq hΓ hc
      (fun x => (hpos x).1) ⟨y, hsub hy, hc₀ hy⟩ ?_
    intro V hV hVΓ u Du h hu hhV w hw
    obtain ⟨v, Dv, l, hv, heq, hpair, htrace, htransfer⟩ := hresp hu
    let b : P → ℂ := fun x => (c x : ℂ)^2 * w x
    let ρ : P → ℂ := fun x => (c x : ℂ)⁻¹ * κ x
    let W : Q → ℂ := fun y => ρ (Φ.symm y) * b (Φ.symm y)
    have hcs : ContMDiff J Cc ∞ (fun x => (c x : ℂ)^2) := by
      simpa using contMDiff_ofReal_C (hc.pow 2)
    have hb : ContMDiff J Cc ∞ b := contMDiff_mul_C hcs hw.1
    have hsB : Supported (n := m + 1) V b := supported_mul_right hw.2 _
    have hsW : Supported (n := m + 1) Δ W :=
      supported_transport Φ himg (hsB.trans (preimage_mono hVΓ)) ρ
    have hρ : ContMDiff J Cc ∞ ρ := contMDiff_mul_C
      (contMDiff_inv_C (contMDiff_ofReal_C hc) (fun x => Complex.ofReal_ne_zero.2 (hpos x).1.ne'))
      hκ
    have hW : ContMDiff J Cc ∞ W :=
      contMDiff_mul_C (hρ.comp Φ.symm.contMDiff) (hb.comp Φ.symm.contMDiff)
    have htraceW : EqOn w (W ∘ ι) Γ := by
      intro x hx
      change w x = ρ (Φ.symm (ι x)) * b (Φ.symm (ι x))
      rw [← hFΓ hx, Φ.symm_apply_apply]
      have h0 : (c x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos x).1.ne'
      have hcx : (c x : ℂ) * κ x = 1 := haΓ hx
      calc
        w x = ((c x : ℂ) * κ x) * w x := by rw [hcx, one_mul]
        _ = ρ x * b x := by dsimp only [ρ, b]; field_simp [h0]
    have hP := hpair w W ⟨hw.1, hw.2.trans (preimage_mono hVΓ)⟩ ⟨hW, hsW⟩ htraceW
    have hT := htransfer b hb
    have hB : gaugeBoundaryIntegral g c (fun x => ((c x : ℂ) * κ x) * l (Φ x))
        (fun x => (c x : ℂ)⁻¹ * b x) = 0 := by
      unfold gaugeBoundaryIntegral
      refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : (x : P) ∈ V
      · have ht := (htrace x.2).symm.trans (hhV hx)
        simp only [Pi.zero_apply, ht, zero_mul]
      · simp [supported_zero hsB x.2 hx]
    change greenPair g μ A q u Du b = greenPair g' ν A' q' v Dv W + _ at hT
    rw [hB, add_zero, ← hP] at hT
    have he : (fun x => ((c x : ℂ)^2 - 1) * w x) = b - w := by
      funext x
      simp only [Pi.sub_apply, b]
      ring
    rw [he, greenPair_sub_test hμ hA hq hu.2.1 hb hw.1, hT, sub_self]
  have hκΓ : EqOn κ 1 Γ := fun x hx => magnetic_weight_one (hcΓ hx) (haΓ hx)
  have hnorm (x : (J).boundary P) (hx : (x : P) ∈ Γ) :
      normalDerivative g c x = 0 := by
    obtain ⟨u, Du, h, hu, hhx⟩ := exists_point_trace (by omega : 2 ≤ m + 1)
      hμ hA hq hΓ hx 1
    obtain ⟨v, Dv, l, hv, heq, hpair, htrace, htransfer⟩ := hresp hu
    let F : (J).boundary P → ℝ := fun y => Complex.normSq (h y) * normalDerivative g c y
    have hFc : Continuous F :=
      (Complex.continuous_normSq.comp (hu.1.1.continuous.comp continuous_subtypeVal)).mul
        (continuous_normalDerivative g hc)
    have hf := boundary_integral_localizes g hΓ hFc (fun a ha hsa => by
      let w : P → ℂ := fun x => (a x : ℂ) * star (h x)
      let ρ : P → ℂ := fun x => (c x : ℂ)⁻¹ * κ x
      let W : Q → ℂ := fun y => ρ (Φ.symm y) * w (Φ.symm y)
      have hw : ContMDiff J Cc ∞ w := contMDiff_mul_C (contMDiff_ofReal_C ha)
        (Complex.conjCLE.contDiff.comp_contMDiff hu.1.1)
      have hsw : Supported (n := m + 1) Γ w := by
        have hh : tsupport (fun y : (J).boundary P => w y) ⊆
            tsupport (fun y : (J).boundary P => a y) :=
          closure_mono fun y hy => fun hz => by
            exact hy (by change (a y : ℂ) * star (h y) = 0; simp [hz])
        exact hh.trans hsa
      have hsW : Supported (n := m + 1) Δ W := supported_transport Φ himg hsw ρ
      have hρ : ContMDiff J Cc ∞ ρ := contMDiff_mul_C
        (contMDiff_inv_C (contMDiff_ofReal_C hc) (fun x => Complex.ofReal_ne_zero.2 (hpos x).1.ne'))
        hκ
      have hW : ContMDiff J Cc ∞ W :=
        contMDiff_mul_C (hρ.comp Φ.symm.contMDiff) (hw.comp Φ.symm.contMDiff)
      have hWW : EqOn w (W ∘ ι) Γ := by
        intro y hy
        change w y = ρ (Φ.symm (ι y)) * w (Φ.symm (ι y))
        rw [← hFΓ hy, Φ.symm_apply_apply]
        simp [ρ, hcΓ hy, hκΓ hy]
      have hP := hpair w W ⟨hw, hsw⟩ ⟨hW, hsW⟩ hWW
      have hT := htransfer w hw
      change _ = greenPair g' ν A' q' v Dv W + gaugeBoundaryIntegral g c
        (fun y => ((c y : ℂ) * κ y) * l (Φ y)) (fun y => (c y : ℂ)⁻¹ * w y) at hT
      rw [hP] at hT
      have hB := add_left_cancel (hT.symm.trans (add_zero _).symm)
      unfold gaugeBoundaryIntegral at hB
      have hident : (fun y : (J).boundary P =>
          ((c y : ℂ) * κ y) * l (Φ y) * ((c y : ℂ)⁻¹ * w y) *
            (normalDerivative g c y : ℂ)) =
          fun y : (J).boundary P => ((a y * F y : ℝ) : ℂ) := by
        funext y
        by_cases hy : (y : P) ∈ Γ
        · have htr := (htrace y.2).symm
          change ((c y : ℂ) * κ y) * l (Φ y) = h y at htr
          rw [htr, hcΓ hy]
          simp only [Pi.one_apply, Complex.ofReal_one, inv_one, one_mul, w, F, Complex.ofReal_mul]
          have hsq : h y * star (h y) = Complex.normSq (h y) := Complex.mul_conj _
          rw [← hsq]
          ring
        · have hyw : w y = 0 := supported_zero hsw y.2 hy
          have hya : a y = 0 := by
            have hny : y ∉ tsupport (fun z : (J).boundary P => a z) :=
              fun he => hy (hsa he)
            exact image_eq_zero_of_notMem_tsupport (f := fun z : (J).boundary P => a z) hny
          simp [hyw, hya]
      let := g.rb
      have := g.isContinuousRiemannianBundle
      have := g.isContMDiffRiemannianBundle_one
      change (∫ y : (J).boundary P,
        ((c y : ℂ) * κ y) * l (Φ y) * ((c y : ℂ)⁻¹ * w y) * (normalDerivative g c y : ℂ)
          ∂TauCeti.halfSpaceBoundaryVolume) = 0 at hB
      rw [hident, integral_complex_ofReal] at hB
      exact Complex.ofReal_eq_zero.mp hB) x hx
    have h1 : h x = 1 := hhx
    simpa [F, h1] using hf
  exact ⟨Φ, c, κ, hFΓ, hc, hκ, hpos, hcΓ, hκΓ,
    fun x hx => flux_eq_zero_of_normalDerivative g c ⟨x, hΓ.2.1 hx⟩
      (hnorm ⟨x, hΓ.2.1 hx⟩ hx), hG⟩

end Measured
end LocalCalderon.Global.N10
