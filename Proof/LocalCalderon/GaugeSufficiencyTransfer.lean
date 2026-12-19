module

public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.TransportDefs
public import Proof.LocalCalderon.GaugeSufficiencyVolume
public import Proof.LocalCalderon.GaugeSufficiencyLaplace
public import Proof.LocalCalderon.GaugeSufficiencyDeriv
public import Proof.LocalCalderon.GaugeSufficiencyPoint
public import Proof.LocalCalderon.GaugeSufficiencyInt
public import Proof.LocalCalderon.GaugeSufficiencyBdry
import Mathlib

/-! # Transfer of the Green pairing under a gauge -/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Matrix
open scoped ContDiff Manifold Topology

section Transfer

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  [IsManifold (𝓡∂ (m + 1)) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]

theorem greenPair_transfer (hn : 3 ≤ m + 1)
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
    {Γ : Set M} (hflux : ∀ x ∈ Γ, flux g c x 0 (extChartAt (𝓡∂ (m + 1)) x x) = 0)
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (hsupp : Supported (n := m + 1) Γ h)
    (hu : H2Trace u Du h)
    {w' : N → ℂ} (hw' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ w') :
    greenPair g' ν A' q' (fun y => (((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * (κ (Φ.symm y))⁻¹) * u (Φ.symm y))
        (transportForm Φ (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹) u Du) w' =
      greenPair g μ A q u Du (fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ * w' (Φ z)) := by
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
  rw [greenPair_eq_integral, greenPair_eq_integral]
  rw [integral_conformal_diffeo hμ hν Φ hc hcpos conf]
  simp only [Complex.real_smul]
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have hlap : ∀ x, (laplace g c x : ℂ) =
      (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => grad g c x) x : ℂ) := fun x =>
    congrArg (fun r : ℝ => (r : ℂ)) (laplace_eq_divergence g hc x)
  have hE0 := integral_weakE_zero g hμ hh hsupp hu hc hflux hφ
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
  exact integral_sub_of_integral_zero hEi hE0

theorem alg_sub (G D Ai Aj u a b c fx kx : ℂ) (h : c = a - b) :
    G * (D + Complex.I * Ai * u) * (c - Complex.I * Aj * (fx - kx)) =
      G * (D + Complex.I * Ai * u) * (a - Complex.I * Aj * fx) -
        G * (D + Complex.I * Ai * u) * (b - Complex.I * Aj * kx) := by subst h; ring

theorem gI_sub (g : Metric (m + 1) M) (A : Form (m + 1) M) (q u : M → ℂ) (Du : Form (m + 1) M)
    {f k : M → ℂ} (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ f)
    (hk : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ k) (x : M) :
    gI g A q u Du (fun z => f z - k z) x = gI g A q u Du f x - gI g A q u Du k x := by
  have hd := mfderiv_sub (I := 𝓡∂ (m + 1)) (hf.mdifferentiableAt (by simp) : MDifferentiableAt _ _ f x)
    (hk.mdifferentiableAt (by simp) : MDifferentiableAt _ _ k x)
  have hd' : ∀ v : TangentSpace (𝓡∂ (m + 1)) x,
      (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (fun z => f z - k z) x v) =
        (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) f x v) -
          (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) k x v) := fun v => by
    have := congrArg (fun L => L v) hd
    exact this
  let T : (M → ℂ) → Fin (m + 1) → Fin (m + 1) → ℂ := fun v i j =>
    (((gram g x)⁻¹ i j : ℝ) : ℂ) * (Du x (basisAt x i) + Complex.I * A x (basisAt x i) * u x) *
      ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x (basisAt x j)) -
        Complex.I * A x (basisAt x j) * v x)
  have hgI : ∀ v, gI g A q u Du v x = ∑ i, ∑ j, T v i j + q x * u x * v x := fun v => rfl
  have hT : ∀ i j, T (fun z => f z - k z) i j = T f i j - T k i j := fun i j => by
    simp only [T]
    exact alg_sub _ _ _ _ _ _ _ _ _ _ (hd' (basisAt x j))
  rw [hgI, hgI, hgI]
  simp only [hT, Finset.sum_sub_distrib]
  ring

theorem supported_transport (Φ : M ≃ₘ⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ N) {Γ : Set M} {Δ : Set N}
    (hΔ : Φ '' Γ = Δ) {f : M → ℂ} (hf : Supported (n := m + 1) Γ f) (ρ : M → ℂ) :
    Supported (n := m + 1) Δ (fun y => ρ (Φ.symm y) * f (Φ.symm y)) := by
  have hpre := Φ.preimage_boundary (n := ∞) (by simp)
  have hmem : ∀ y : N, y ∈ (𝓡∂ (m + 1)).boundary N → Φ.symm y ∈ (𝓡∂ (m + 1)).boundary M := by
    intro y hy
    rw [← hpre]
    simpa using hy
  let ψ : (𝓡∂ (m + 1)).boundary N → (𝓡∂ (m + 1)).boundary M :=
    fun y => ⟨Φ.symm y, hmem y y.2⟩
  have hψ : Continuous ψ :=
    Continuous.subtype_mk (Φ.symm.continuous.comp continuous_subtypeVal) _
  intro y hy
  have h1 : tsupport (fun y : (𝓡∂ (m + 1)).boundary N => ρ (Φ.symm y) * f (Φ.symm y)) ⊆
      ψ ⁻¹' tsupport (fun x : (𝓡∂ (m + 1)).boundary M => f x) := by
    unfold tsupport
    refine (closure_mono ?_).trans (hψ.closure_preimage_subset _)
    intro z hz
    simp only [Function.mem_support, mem_preimage] at hz ⊢
    intro h0
    exact hz (by simp [ψ, h0])
  have h2 : Φ.symm (y : N) ∈ Γ := hf (h1 hy)
  rw [← hΔ]
  exact ⟨_, h2, Φ.apply_symm_apply _⟩

theorem supported_zero {Γ : Set M} {f : M → ℂ} (hf : Supported (n := m + 1) Γ f) {z : M}
    (hz : z ∈ (𝓡∂ (m + 1)).boundary M) (hzΓ : z ∉ Γ) : f z = 0 := by
  have hn : (⟨z, hz⟩ : (𝓡∂ (m + 1)).boundary M) ∉
      tsupport (fun x : (𝓡∂ (m + 1)).boundary M => f x) := fun hxt => hzΓ (hf hxt)
  exact image_eq_zero_of_notMem_tsupport (f := fun x : (𝓡∂ (m + 1)).boundary M => f x) hn

end Transfer
end LocalCalderon
