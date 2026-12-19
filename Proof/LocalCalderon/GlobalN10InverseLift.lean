module

public import Proof.LocalCalderon.GlobalN10InteriorGauge
public import Proof.LocalCalderon.GlobalN10WeakTransfer
import Proof.LocalCalderon.Transport
import Mathlib

/-! # N10: lift actual solutions across the diffeomorphism and gauge -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set MeasureTheory
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ (m + 1)
local notation "C" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- Derivative identity for the inverse multiplier. -/
theorem inverse_transport_form (Φ : M ≃ₘ⟮J, J⟯ N) {ρ : M → ℂ} {σ : N → ℂ} (hρ : ContMDiff J C ∞ ρ)
    (hσ : ContMDiff J C ∞ σ) (hρσ : ∀ y, ρ (Φ.symm y) * σ y = 1) (u₀ : N → ℂ)
    (Du₀ : Form (m + 1) N) (y : N) :
    transportForm Φ ρ (fun z => σ (Φ.symm.symm z) * u₀ (Φ.symm.symm z))
      (transportForm Φ.symm σ u₀ Du₀) y = Du₀ y := by
  have hB : MDifferentiableAt J J Φ.symm y := Φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hρd : MDifferentiableAt J C ρ (Φ.symm y) := hρ.mdifferentiableAt (by simp)
  have hσd : MDifferentiableAt J C σ y := hσ.mdifferentiableAt (by simp)
  have hρ' : ContMDiff J C ∞ (fun y => ρ (Φ.symm y)) := hρ.comp Φ.symm.contMDiff
  have c1 : (show TangentSpace J y →L[ℝ] ℂ from mfderiv J C (fun y => ρ (Φ.symm y)) y) =
      (show TangentSpace J (Φ.symm y) →L[ℝ] ℂ from mfderiv J C ρ (Φ.symm y)).comp
        (mfderiv J J Φ.symm y) := mfderiv_comp y hρd hB
  have pr := mfderiv_mul' (hρ'.mdifferentiableAt (x := y) (by simp)) hσd
  have hconst : (fun y => ρ (Φ.symm y) * σ y) = fun _ => (1 : ℂ) := funext hρσ
  have hzero : (show TangentSpace J y →L[ℝ] ℂ from
      mfderiv J C (fun y => ρ (Φ.symm y) * σ y) y) = 0 := by
    rw [hconst]; exact mfderiv_const
  rw [pr, c1] at hzero
  refine ContinuousLinearMap.ext fun w => ?_
  have h0 := congrArg (fun L => L w) hzero
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, _root_.zero_apply, smul_eq_mul] at h0
  have e : Φ.symm.symm (Φ.symm y) = y := Φ.apply_symm_apply y
  have hw := mfderiv_symm_apply_mfderiv Φ.symm y w
  unfold transportForm
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  rw [hw, e]
  have h0' : ρ (Φ.symm y) * (show ℂ from mfderiv J C σ y w) +
      σ y * (show ℂ from mfderiv J C ρ (Φ.symm y) (mfderiv J J Φ.symm y w)) = 0 := h0
  have h1 := hρσ y
  change ρ (Φ.symm y) * (σ y * Du₀ y w + u₀ y * (show ℂ from mfderiv J C σ y w)) +
      σ y * u₀ y * (show ℂ from mfderiv J C ρ (Φ.symm y) (mfderiv J J Φ.symm y w)) = Du₀ y w
  linear_combination (Du₀ y w) * h1 + u₀ y * h0'


/-- Lift a target solution with its trace. The Green identity keeps the explicit boundary
term, so it also applies before the full measured patch is identified. -/
theorem lift_response (hn : 3 ≤ m + 1) {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {μ : Measure M} {ν : Measure N} (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} {q : M → ℂ} {q' : N → ℂ}
    (hA : SmoothForm A) (hq : ContMDiff J C ∞ q)
    (Φ : M ≃ₘ⟮J, J⟯ N) {c : M → ℝ} {κ : M → ℂ}
    (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J C ∞ κ) (hpos : ∀ x, 0 < c x ∧ κ x ≠ 0)
    (hG : ∀ x, GaugeAt g g' A A' q q' Φ c κ x)
    {v : N → ℂ} {Dv : Form (m + 1) N} {l : N → ℂ} (hl : ContMDiff J C ∞ l)
    (hv : H2Trace v Dv l)
    (hsol : ∀ w', ContMDiff J C ∞ w' → EqOn w' 0 ((J).boundary N) →
      greenPair g' ν A' q' v Dv w' = 0) :
    ∃ Du : Form (m + 1) M,
      let u : M → ℂ := fun x => ((c x : ℂ) * κ x) * v (Φ x)
      let h : M → ℂ := fun x => ((c x : ℂ) * κ x) * l (Φ x)
      ContMDiff J C ∞ h ∧ H2Trace u Du h ∧
      (∀ w, ContMDiff J C ∞ w → EqOn w 0 ((J).boundary M) →
        greenPair g μ A q u Du w = 0) ∧
      ∀ w, ContMDiff J C ∞ w →
        greenPair g μ A q u Du w =
          greenPair g' ν A' q' v Dv (fun y =>
            (((c (Φ.symm y) : ℂ)⁻¹) * κ (Φ.symm y)) * w (Φ.symm y)) +
          gaugeBoundaryIntegral g c h (fun x => (c x : ℂ)⁻¹ * w x) := by
  let σ : N → ℂ := fun y => (c (Φ.symm y) : ℂ) * κ (Φ.symm y)
  let ρ : M → ℂ := fun x => (c x : ℂ)⁻¹ * (κ x)⁻¹
  let u : M → ℂ := fun x => ((c x : ℂ) * κ x) * v (Φ x)
  let h : M → ℂ := fun x => ((c x : ℂ) * κ x) * l (Φ x)
  let Du := transportForm Φ.symm σ v Dv
  have hcC := contMDiff_ofReal_C hc
  have hc0 (x : M) : (c x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hpos x).1.ne'
  have hci := contMDiff_inv_C hcC hc0
  have hki := contMDiff_inv_C hκ (fun x => (hpos x).2)
  have hσ : ContMDiff J C ∞ σ :=
    contMDiff_mul_C (hcC.comp Φ.symm.contMDiff) (hκ.comp Φ.symm.contMDiff)
  have hρ : ContMDiff J C ∞ ρ := contMDiff_mul_C hci hki
  have hρσ (y : N) : ρ (Φ.symm y) * σ y = 1 := by
    dsimp only [ρ, σ]
    field_simp [hc0 (Φ.symm y), (hpos (Φ.symm y)).2]
  have hU : (fun x => σ (Φ.symm.symm x) * v (Φ.symm.symm x)) = u := by
    funext x
    simp [σ, u]
  have hH : (fun x => σ (Φ.symm.symm x) * l (Φ.symm.symm x)) = h := by
    funext x
    simp [σ, h]
  have hh : ContMDiff J C ∞ h := contMDiff_mul_C (contMDiff_mul_C hcC hκ) (hl.comp Φ.contMDiff)
  have hu : H2Trace u Du h := by
    have htr := h2traceTransport Φ.symm σ hσ v Dv l hl hv
    rwa [hU, hH] at htr
  have hbackU : (fun y => ρ (Φ.symm y) * u (Φ.symm y)) = v := by
    funext y
    change ρ (Φ.symm y) * (σ y * v (Φ (Φ.symm y))) = _
    rw [Φ.apply_symm_apply, ← mul_assoc, hρσ, one_mul]
  have hbackD : transportForm Φ ρ u Du = Dv := by
    rw [← hU]
    exact funext (inverse_transport_form Φ hρ hσ hρσ v Dv)
  have htransfer (w : M → ℂ) (hw : ContMDiff J C ∞ w) :
      greenPair g μ A q u Du w =
        greenPair g' ν A' q' v Dv (fun y =>
          ((c (Φ.symm y) : ℂ)⁻¹ * κ (Φ.symm y)) * w (Φ.symm y)) +
        gaugeBoundaryIntegral g c h (fun x => (c x : ℂ)⁻¹ * w x) := by
    let w' : N → ℂ := fun y => ((c (Φ.symm y) : ℂ)⁻¹ * κ (Φ.symm y)) * w (Φ.symm y)
    have hw' : ContMDiff J C ∞ w' := contMDiff_mul_C
      (contMDiff_mul_C (hci.comp Φ.symm.contMDiff) (hκ.comp Φ.symm.contMDiff))
      (hw.comp Φ.symm.contMDiff)
    have hW : (fun x => (c x : ℂ) * (κ x)⁻¹ * w' (Φ x)) = w := by
      funext x
      simp only [w', Φ.symm_apply_apply]
      field_simp [hc0 x, (hpos x).2]
    have hT := greenPair_transfer_boundary hn g g' hμ hν Φ hc hκ
      (fun x => (hpos x).1) (fun x => (hpos x).2) (fun x => (hG x).1)
      (fun x => (hG x).2.1) (fun x => (hG x).2.2) hA hq hh hu hw'
    dsimp only at hT
    change greenPair g' ν A' q' (fun y => ρ (Φ.symm y) * u (Φ.symm y))
      (transportForm Φ ρ u Du) w' = _ at hT
    have hW' : (fun x => (c x : ℂ)⁻¹ * ((c x : ℂ) * (κ x)⁻¹ * w' (Φ x))) =
        fun x => (c x : ℂ)⁻¹ * w x :=
      congrArg (fun f : M → ℂ => fun x => (c x : ℂ)⁻¹ * f x) hW
    rw [hbackU, hbackD, hW, hW'] at hT
    exact (sub_eq_iff_eq_add.mp hT.symm)
  refine ⟨Du, hh, hu, ?_, htransfer⟩
  intro w hw hw0
  rw [htransfer w hw]
  have hB : ∀ y ∈ (J).boundary N, Φ.symm y ∈ (J).boundary M := by
    intro y hy
    rw [← Φ.preimage_boundary (n := ∞) (by simp)]
    simpa using hy
  have hW : ContMDiff J C ∞ (fun y =>
      ((c (Φ.symm y) : ℂ)⁻¹ * κ (Φ.symm y)) * w (Φ.symm y)) :=
    contMDiff_mul_C (contMDiff_mul_C (hci.comp Φ.symm.contMDiff) (hκ.comp Φ.symm.contMDiff))
      (hw.comp Φ.symm.contMDiff)
  rw [hsol _ hW (fun y hy => by simp [hw0 (hB y hy)]), zero_add]
  unfold gaugeBoundaryIntegral
  exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => by simp [hw0 x.2])

end LocalCalderon.Global.N10
