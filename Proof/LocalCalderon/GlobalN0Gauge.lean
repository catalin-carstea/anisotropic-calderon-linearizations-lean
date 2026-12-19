module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GaugeInclusion
import Mathlib

/-! # N0 `dataInclusion_gauge_congr`

Gauges with `Φ` the identity on `Γ` act on solutions by explicit maps.  The forward direction
of the transfer (`greenPair_transfer`, `h2traceTransport`) is proved in `GaugeSufficiency*`.
Here the inverse lift is built: a solution `u₀` for the gauged data is the transfer of an
explicit solution `u` for the original data, obtained by transporting along `Φ.symm` with the
inverse multiplier. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.GlobalN0
open Set MeasureTheory
open scoped ContDiff Manifold Topology
open LocalCalderon

section Lift

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "C" => 𝓘(ℝ, ℂ)

/-- Derivative identity for the inverse multiplier. -/
theorem round_trip (Φ : M ≃ₘ⟮J, J⟯ M) {ρ σ : M → ℂ} (hρ : ContMDiff J C ∞ ρ)
    (hσ : ContMDiff J C ∞ σ) (hρσ : ∀ y, ρ (Φ.symm y) * σ y = 1) (u₀ : M → ℂ)
    (Du₀ : Form (m + 1) M) (y : M) :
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


/-- **Inverse lift of solutions along a gauge fixing `Γ`.** -/
theorem gauge_lift (hn : 3 ≤ m + 1)
    {g g₀ : Metric (m + 1) M} {μ μ₀ : Measure M} (hμ : MetricVolume g μ)
    (hμ₀ : MetricVolume g₀ μ₀) {Γ : Set M} {A A₀ : Form (m + 1) M} {q q₀ : M → ℂ}
    (hG : Gauges g g₀ Γ id A A₀ q q₀)
    {u₀ : M → ℂ} {Du₀ : Form (m + 1) M} {h₀ : M → ℂ}
    (hs : SolutionWithTrace g₀ μ₀ Γ A₀ q₀ u₀ Du₀ h₀) :
    ∃ (u : M → ℂ) (Du : Form (m + 1) M) (h : M → ℂ),
      SolutionWithTrace g μ Γ A q u Du h ∧ EqOn h₀ h Γ ∧
      ∀ a₀ : M → ℂ, TestTrace (m + 1) Γ a₀ → ∃ a : M → ℂ, TestTrace (m + 1) Γ a ∧
        EqOn a₀ a Γ ∧
        greenPair g₀ μ₀ A₀ q₀ u₀ Du₀ a₀ = greenPair g μ A q u Du a := by
  obtain ⟨Φ, c, κ, hΦι, hc, hκ, hpos, hc1, hκ1, hflux, hall⟩ := hG
  have hcpos : ∀ x, 0 < c x := fun x => (hpos x).1
  have hκne : ∀ x, κ x ≠ 0 := fun x => (hpos x).2
  have conf := fun x => (hall x).1
  have gA := fun x => (hall x).2.1
  have pq := fun x => (hall x).2.2
  have hcC := contMDiff_ofReal_C hc
  have hcne : ∀ z, ((c z : ℝ) : ℂ) ≠ 0 := fun z => by exact_mod_cast (hcpos z).ne'
  have hρ : ContMDiff J C ∞ (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹) :=
    contMDiff_mul_C (contMDiff_inv_C hcC hcne) (contMDiff_inv_C hκ hκne)
  obtain ⟨⟨hh₀, hsupp₀⟩, hu₀, hsol₀⟩ := hs
  set ρ : M → ℂ := fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹ with hρdef
  set σ : M → ℂ := fun w => ((c (Φ.symm w) : ℝ) : ℂ) * κ (Φ.symm w) with hσdef
  have hσ : ContMDiff J C ∞ σ :=
    contMDiff_mul_C (hcC.comp Φ.symm.contMDiff) (hκ.comp Φ.symm.contMDiff)
  have hρσ : ∀ y, ρ (Φ.symm y) * σ y = 1 := fun y => by
    simp only [hρdef, hσdef]
    have := hcne (Φ.symm y); have := hκne (Φ.symm y)
    field_simp
  have hpre := Φ.preimage_boundary (n := ∞) (by simp)
  have hbd : ∀ z, z ∈ (J).boundary M → Φ z ∈ (J).boundary M := fun z hz => by
    rw [← hpre] at hz; exact hz
  have hbds : ∀ y, y ∈ (J).boundary M → Φ.symm y ∈ (J).boundary M := fun y hy => by
    rw [← hpre]; simpa using hy
  have hΦΓ : Φ '' Γ = Γ := by
    rw [image_congr (fun x hx => hΦι hx)]; simp
  have hΦsΓ : Φ.symm '' Γ = Γ := by
    have h1 : ∀ x ∈ Γ, Φ.symm x = x := fun x hx => by
      have h2 : Φ x = x := hΦι hx
      have := Φ.symm_apply_apply x
      rwa [h2] at this
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [h1 y hy]
    · intro hx
      exact ⟨x, hx, h1 x hx⟩
  have hsm1 : ContMDiff J C ∞ (fun y => ((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * κ (Φ.symm y)) :=
    contMDiff_mul_C (contMDiff_inv_C (hcC.comp Φ.symm.contMDiff) (fun y => hcne _))
      (hκ.comp Φ.symm.contMDiff)
  have hw'sm : ∀ {w : M → ℂ}, ContMDiff J C ∞ w →
      ContMDiff J C ∞ (fun y => ((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * κ (Φ.symm y) * w (Φ.symm y)) :=
    fun hw => contMDiff_mul_C hsm1 (hw.comp Φ.symm.contMDiff)
  have hhsm : ContMDiff J C ∞ (fun y => σ (Φ.symm.symm y) * h₀ (Φ.symm.symm y)) :=
    contMDiff_mul_C (hσ.comp Φ.symm.symm.contMDiff) (hh₀.comp Φ.symm.symm.contMDiff)
  have hsupp : Supported (n := m + 1) Γ (fun y => σ (Φ.symm.symm y) * h₀ (Φ.symm.symm y)) :=
    supported_transport Φ.symm hΦsΓ hsupp₀ σ
  have hu : H2Trace (fun y => σ (Φ.symm.symm y) * u₀ (Φ.symm.symm y))
      (transportForm Φ.symm σ u₀ Du₀) (fun y => σ (Φ.symm.symm y) * h₀ (Φ.symm.symm y)) :=
    h2traceTransport Φ.symm σ hσ u₀ Du₀ h₀ hh₀ hu₀
  have FU : (fun y => (((c (Φ.symm y) : ℝ) : ℂ)⁻¹ * (κ (Φ.symm y))⁻¹) *
      (fun y => σ (Φ.symm.symm y) * u₀ (Φ.symm.symm y)) (Φ.symm y)) = u₀ := by
    funext y
    have e : Φ.symm.symm (Φ.symm y) = y := Φ.apply_symm_apply y
    show ρ (Φ.symm y) * (σ (Φ.symm.symm (Φ.symm y)) * u₀ (Φ.symm.symm (Φ.symm y))) = u₀ y
    rw [e, ← mul_assoc, hρσ y, one_mul]
  have FD : transportForm Φ (fun z => ((c z : ℝ) : ℂ)⁻¹ * (κ z)⁻¹)
      (fun y => σ (Φ.symm.symm y) * u₀ (Φ.symm.symm y)) (transportForm Φ.symm σ u₀ Du₀) =
      Du₀ := funext (round_trip Φ hρ hσ hρσ u₀ Du₀)
  have tr := fun {w' : M → ℂ} (hw' : ContMDiff J C ∞ w') =>
    greenPair_transfer hn g g₀ hμ hμ₀ Φ hc hκ hcpos hκne conf gA pq hflux hhsm hsupp hu hw'
  have tr' : ∀ {w' : M → ℂ}, ContMDiff J C ∞ w' →
      greenPair g₀ μ₀ A₀ q₀ u₀ Du₀ w' = greenPair g μ A q
        (fun y => σ (Φ.symm.symm y) * u₀ (Φ.symm.symm y)) (transportForm Φ.symm σ u₀ Du₀)
        (fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ * w' (Φ z)) := fun {w'} hw' => by
    have := tr hw'
    rw [FU, FD] at this
    exact this
  refine ⟨fun y => σ (Φ.symm.symm y) * u₀ (Φ.symm.symm y), transportForm Φ.symm σ u₀ Du₀,
    fun y => σ (Φ.symm.symm y) * h₀ (Φ.symm.symm y), ⟨⟨hhsm, hsupp⟩, hu, ?_⟩, ?_, ?_⟩
  · intro w hw hw0
    have hz := hsol₀ _ (hw'sm hw) (fun y hy => by
      have : w (Φ.symm y) = 0 := hw0 (hbds y hy)
      simp [this])
    rw [tr' (hw'sm hw)] at hz
    have e : (fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ *
        (((c (Φ.symm (Φ z)) : ℝ) : ℂ)⁻¹ * κ (Φ.symm (Φ z)) * w (Φ.symm (Φ z)))) = w := by
      funext z
      simp only [Φ.symm_apply_apply]
      have := hcne z; have := hκne z
      field_simp
    simp only [Φ.symm_apply_apply] at hz
    rw [show (fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ *
        (((c z : ℝ) : ℂ)⁻¹ * κ z * w z)) = w from by
      funext z
      have := hcne z; have := hκne z
      field_simp] at hz
    exact hz
  · intro x hx
    have h1 : Φ.symm.symm x = x := (hΦι hx : Φ x = x)
    have h2 : σ x = 1 := by
      have e : Φ.symm x = x := by
        have h2 : Φ x = x := hΦι hx
        have := Φ.symm_apply_apply x
        rwa [h2] at this
      simp only [hσdef, e, hc1 hx, hκ1 hx]; simp
    show h₀ x = σ (Φ.symm.symm x) * h₀ (Φ.symm.symm x)
    rw [h1, h2, one_mul]
  · intro a₀ ⟨ha₀, hasupp₀⟩
    have hasm : ContMDiff J C ∞ (fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ * a₀ (Φ z)) :=
      contMDiff_mul_C (contMDiff_mul_C hcC (contMDiff_inv_C hκ hκne)) (ha₀.comp Φ.contMDiff)
    refine ⟨fun z => ((c z : ℝ) : ℂ) * (κ z)⁻¹ * a₀ (Φ z), ⟨hasm, ?_⟩, ?_, tr' ha₀⟩
    · have := supported_transport Φ.symm hΦsΓ hasupp₀
        (fun w => ((c (Φ.symm w) : ℝ) : ℂ) * (κ (Φ.symm w))⁻¹)
      convert this using 2 with y
      have e : Φ.symm (Φ y) = y := Φ.symm_apply_apply y
      show _ = ((c (Φ.symm (Φ.symm.symm y)) : ℝ) : ℂ) * (κ (Φ.symm (Φ.symm.symm y)))⁻¹ *
        a₀ (Φ.symm.symm y)
      have e2 : Φ.symm (Φ.symm.symm y) = y := Φ.symm_apply_apply y
      rw [e2]
      rfl
    · intro x hx
      have h2 : Φ x = x := hΦι hx
      show a₀ x = ((c x : ℝ) : ℂ) * (κ x)⁻¹ * a₀ (Φ x)
      rw [h2, hc1 hx, hκ1 hx]; simp

end Lift

end LocalCalderon.GlobalN0

namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

/-- **N0 `dataInclusion_gauge_congr`.** -/
theorem dataInclusion_gauge_congr : dataInclusion_gauge_congrStmt n M N := by
  unfold dataInclusion_gauge_congrStmt
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A₀ A' A₀' q q₀ q' q₀'
    hA hA₀ hA' hA₀' hq hq₀ hq' hq₀' g₀ g₀' h₀ h₀' hD μ₀ ν₀ hμ₀ hν₀
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hid : PatchMap (m + 1) Δ Δ id :=
    ⟨Set.bijOn_id Δ, contMDiffOn_id, id, fun x hx => rfl, contMDiffOn_id⟩
  have hF : DataInclusion g' g₀' ν ν₀ Δ Δ id A' A₀' q' q₀' :=
    dataInclusion_of_gauges' (by omega) g' g₀' ν ν₀ hν hν₀ Δ Δ hΔ hΔ id hid A' A₀' hA' hA₀'
      q' q₀' hq' hq₀' h₀'
  intro u₀ Du₀ h₀t hs
  obtain ⟨u, Du, h, hu, hh, hpair⟩ := GlobalN0.gauge_lift (by omega) hμ hμ₀ h₀ hs
  obtain ⟨v, Dv, l, hv, hlv, hDI⟩ := hD u Du h hu
  obtain ⟨v₀, Dv₀, l₀, hv₀, hl, hpair'⟩ := hF v Dv l hv
  refine ⟨v₀, Dv₀, l₀, hv₀, fun x hx => ?_, ?_⟩
  · have e1 : h₀t x = h x := hh hx
    have e2 : h x = l (ι x) := hlv hx
    have e3 : l (ι x) = l₀ (ι x) := hl (hι.1.mapsTo hx)
    exact e1.trans (e2.trans e3)
  · intro a b ha hb hab
    obtain ⟨a', ha', haa', e1⟩ := hpair a ha
    have e2 := hDI a' b ha' hb (fun x hx => by rw [← haa' hx]; exact hab hx)
    have e3 := hpair' b b hb hb (fun x hx => rfl)
    rw [e1, e2, e3]

end LocalCalderon.Global
