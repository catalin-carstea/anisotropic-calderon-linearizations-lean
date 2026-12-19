module

public import Proof.LocalCalderon.GaugeSufficiencyTransfer
import Proof.LocalCalderon.WeakGreen
import Mathlib

/-! # N10: the transformed Green pairing and its boundary term -/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.N10
open Bundle Set MeasureTheory Matrix
open scoped ContDiff Manifold Topology

section Transfer

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  [IsManifold (𝓡∂ (m + 1)) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

local notation "J" => 𝓡∂ (m + 1)

/-- Boundary term in the transformed Green pairing, evaluated on the chosen trace. -/
def gaugeBoundaryIntegral (g : Metric (m + 1) M) (c : M → ℝ) (h φ : M → ℂ) : ℂ :=
  let := g.rb
  have := g.isContinuousRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  ∫ x : (J).boundary M, h x * φ x *
    ((inner ℝ (grad g c (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ)
      ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)

/-- The Green pairing under a differential gauge, including the boundary term
when the conformal weight has nonzero normal derivative. -/
theorem greenPair_transfer_boundary (hn : 3 ≤ m + 1)
    (g : Metric (m + 1) M) (g' : Metric (m + 1) N) {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Φ : M ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N) {c : M → ℝ} {κ : M → ℂ}
    (hc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ c) (hκ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ κ)
    (hcpos : ∀ x, 0 < c x) (hκne : ∀ x, κ x ≠ 0)
    (conf : ∀ x (v w : TangentSpace (𝓡∂ (m + 1)) x),
      g'.inner (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v)
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x w) =
        c x ^ (4 / (((m + 1 : ℕ) : ℝ) - 2)) * g.inner x v w)
    {A : Form (m + 1) M} {A' : Form (m + 1) N}
    (gA : ∀ x (v : TangentSpace (𝓡∂ (m + 1)) x),
      A' (Φ x) (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) Φ x v) =
        A x v - Complex.I * (κ x)⁻¹ * (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) κ x v))
    {q : M → ℂ} {q' : N → ℂ}
    (pq : ∀ x, q' (Φ x) = ((c x ^ (-(((m + 1 : ℕ) : ℝ) + 2) / (((m + 1 : ℕ) : ℝ) - 2)) : ℝ) : ℂ) *
        (-(laplace g c x : ℂ) + q x * c x))
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hA : SmoothForm A) (hq : ContMDiff J 𝓘(ℝ, ℂ) ∞ q)
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h)
    (hu : H2Trace u Du h)
    {w' : N → ℂ} (hw' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ w') :
    greenPair g' ν A' q' (fun y => (((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * (κ (Φ.symm y))⁻¹) * u (Φ.symm y))
        (transportForm Φ (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹) u Du) w' =
      let w : M → ℂ := fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ * w' (Φ z)
      greenPair g μ A q u Du w -
        gaugeBoundaryIntegral g c h (fun z => ((c z : ℝ) : ℂ)⁻¹ * w z) := by
  set w : M → ℂ := fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ * w' (Φ z) with hwdef
  have hcC := contMDiff_ofReal_C hc
  have hcne : ∀ z, ((c z : ℝ) : ℂ) ≠ 0 := fun z => by exact_mod_cast (hcpos z).ne'
  have hci := contMDiff_inv_C hcC hcne
  have hki := contMDiff_inv_C hκ hκne
  have hw : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ w :=
    contMDiff_mul_C (contMDiff_mul_C hcC hki) (hw'.comp Φ.contMDiff)
  have hφ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ (fun z => ((c z : ℝ) : ℂ)⁻¹ * w z) :=
    contMDiff_mul_C hci hw
  have hww : ∀ z, w' (Φ z) = (((c z : ℝ) : ℂ)⁻¹ * κ z) * w z := fun z => by
    simp only [hwdef]
    have := hcne z; have := hκne z
    field_simp
  have hpt := pointwise_gauge hn g g' Φ hc hκ hcpos hκne conf gA pq u Du hw hw' hww
  dsimp only
  rw [greenPair_eq_integral, greenPair_eq_integral]
  rw [integral_conformal_diffeo hμ hν Φ hc hcpos conf]
  simp only [Complex.real_smul]
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have hlap : ∀ x, (laplace g c x : ℂ) =
      (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => grad g c x) x : ℂ) := fun x =>
    congrArg (fun r : ℝ => (r : ℂ)) (laplace_eq_divergence g hc x)
  have hE := integral_weak_divergence g hμ hh hu hφ (contMDiff_grad g hc)
  have hEi := integrable_weakE g hμ hh hu hφ (contMDiff_grad g hc)
  have hpt' : ∀ x, ((c x ^ (2 * ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) - 2)) : ℝ) : ℂ) *
      gI g' A' q' (fun y => (((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * (κ (Φ.symm y))⁻¹) * u (Φ.symm y))
        (transportForm Φ (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹) u Du) w' (Φ x) =
      gI g A q u Du w x - (((c x : ℝ) : ℂ)⁻¹ * w x * Du x (grad g c x) +
        u x * ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ)
          (fun z => ((c z : ℝ) : ℂ)⁻¹ * w z) x (grad g c x)) +
          (((c x : ℝ) : ℂ)⁻¹ * w x) *
            (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => grad g c x) x : ℂ))) := by
    intro x
    rw [← hlap x]
    exact hpt x
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt')]
  have hGi := integrable_gI g hμ hA hu hq hw
  rw [integral_sub hGi hEi, hE]
  rfl

end Transfer
end LocalCalderon.Global.N10
