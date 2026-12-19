module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN2RealizeData
import Proof.LocalCalderon.GlobalN2CoupledPotential
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalPatchBasic
import Mathlib

/-! # N2: attach the common cap and arrange invertible enlarged Dirichlet operators -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global

open Set MeasureTheory Cap N2
open scoped ContDiff Manifold Topology ENNReal

private theorem continuous_complex_memLp_top {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {q : M → ℂ} (hq : Continuous q) :
    MemLp q ⊤ μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  exact memLp_top_of_bound hq.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC x trivial)

set_option maxHeartbeats 1000000 in
/-- The common cap retains the gauged coefficients on each original manifold and has
pointwise matching coefficients under its identification. A common perturbation of the
extended potentials gives both injective Dirichlet realizations. -/
theorem exists_preEnlarged {n : ℕ} [NeZero n]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N] :
    exists_preEnlargedStmt n M N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ hΓ hΔ ι hι A A' q q'
    g₀ A₀ q₀ g₀' A₀' q₀' h₀ h₀' hs hj
  let J := 𝓡∂ (m + 1)
  obtain ⟨Θ, O, hO, hΓO, hΘ, hΘi, hΘo, hΘb, ⟨Ψ, hΨ, hInv⟩, hΘΓ, hJets⟩ := hj
  obtain ⟨p, hp⟩ := hΓ.1
  obtain ⟨D₀⟩ := exists_common_product_charts hΓ hι hp hO hΓO hΘ hΘi hΘo hΨ hInv hΘΓ
  obtain ⟨r, hr, hrU, ⟨F₀⟩⟩ := exists_signed_data D₀ hO hΘ g₀ g₀' hs.1 hs.2.1
    hs.2.2.1 hs.2.2.2 hJets
  let a := extChartAt J p p
  let W := (splitL (m + 1)).symm ⁻¹' Metric.ball a r
  have hW : IsOpen W := Metric.isOpen_ball.preimage (splitL (m + 1)).symm.continuous
  have hWD : W ⊆ D₀.D₁.ambient := by
    intro y hy
    have hh := hrU hy
    change splitL (m + 1) ((splitL (m + 1)).symm y) ∈ D₀.D₁.ambient at hh
    rwa [(splitL (m + 1)).apply_symm_apply] at hh
  have hpW : D₀.D₁.coord p ∈ W := show nativeRead D₀.D₁ p ∈ Metric.ball a r by
    rw [nativeRead_preferred D₀]
    exact Metric.mem_ball_self hr
  let D := D₀.restrict hW hWD hpW
  have hDom : coeffDomain D.D₁ = Metric.ball a r := by
    ext y
    change (splitL (m + 1)).symm (splitL (m + 1) y) ∈ Metric.ball a r ↔ y ∈ Metric.ball a r
    rw [(splitL (m + 1)).symm_apply_apply]
  have F : SignedData p Θ (coeffDomain D.D₁) g₀ g₀' A₀ A₀' q₀ q₀' := hDom.symm ▸ F₀
  let z₀ := (D.D₁.coord p).1
  have ha : (z₀, (0 : ℝ)) ∈ D.D₁.ambient := by
    have hzero := chart_height_at_boundary D.D₁ D.center_source (hΓ.2.1 hp)
    have he : (z₀, (0 : ℝ)) = D.D₁.coord p := Prod.ext rfl hzero.symm
    rw [he]
    exact (D.D₁.target_eq ▸ D.D₁.coord.map_source D.center_source :
      D.D₁.coord p ∈ D.D₁.ambient ∩ _).1
  obtain ⟨P⟩ := exists_pairedCaps D.D₁ D.D₂ ha (D.ambient_eq ▸ ha) D.footprint₁ D.footprint₂
  obtain ⟨S⟩ := exists_common_data D P hO hΘ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 F
  let c₁ := P.left.cap
  let c₂ := P.right.cap
  let θ := capMap D
  let θinv := capMapInv D
  have hθE := capMap_cap D P
  have hθm : MapsTo θ c₁.E c₂.E := fun _ hx => hθE ▸ mem_image_of_mem _ hx
  have hθinv_m : MapsTo θinv c₂.E c₁.E := by
    intro y hy
    have hy' : y ∈ θ '' c₁.E := hθE.symm ▸ hy
    obtain ⟨x, hx, rfl⟩ := hy'
    change capMapInv D (capMap D x) ∈ c₁.E
    rw [capMap_left D (P.left.closure_sub (subset_closure hx))]
    exact hx
  have hE₁ : c₁.E ⊆ D.D₁.coord.source := subset_closure.trans P.left.closure_sub
  have hE₂ : c₂.E ⊆ D.D₂.coord.source := subset_closure.trans P.right.closure_sub
  obtain ⟨μ₁, hμ₁⟩ := exists_metricVolume (m + 1) M S.metric₁
  obtain ⟨μ₂, hμ₂⟩ := exists_metricVolume (m + 1) N S.metric₂
  obtain ⟨η₁, η₂, hη₁, hη₁E, hη₂, hη₂E, hη, hi₁, hi₂⟩ :=
    exists_coupled_potential (show 2 ≤ m + 1 by omega)
      c₁.isOpen_E c₁.isConnected_E.nonempty c₁.E_interior c₂.isOpen_E c₂.isConnected_E.nonempty c₂.E_interior
      ((capMap_smooth D).mono hE₁) ((capMapInv_smooth D).mono hE₂) hθm hθinv_m
      ((capMap_left D).mono hE₁) ((capMap_right D).mono hE₂) hμ₁ hμ₂ S.form_smooth₁ S.form_smooth₂
      (continuous_complex_memLp_top S.pot_smooth₁.continuous)
      (continuous_complex_memLp_top S.pot_smooth₂.continuous)
  have hη₁zero (x : M) : η₁ (c₁.emb x) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    (Set.disjoint_left.mp (Cap.disjoint_range (m + 1) M c₁)) (mem_range_self x) (hη₁E h)
  have hη₂zero (y : N) : η₂ (c₂.emb y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
    (Set.disjoint_left.mp (Cap.disjoint_range (m + 1) N c₂)) (mem_range_self y) (hη₂E h)
  let S' : PreEnlarged (m + 1) g g' Γ Δ ι A A' q q' :=
    { g₀ := g₀, A₀ := A₀, q₀ := q₀, g₀' := g₀', A₀' := A₀', q₀' := q₀'
      gauge := h₀, gauge' := h₀', smooth₀ := hs, c₁ := c₁, c₂ := c₂
      g₁ := S.metric₁, g₂ := S.metric₂, A₁ := S.form₁, A₂ := S.form₂
      q₁ := fun x => S.potential₁ x + η₁ x
      q₂ := fun y => S.potential₂ y + η₂ y
      ext₁ := ⟨S.metric_ext₁, S.form_ext₁, fun x => by rw [S.pot_ext₁, hη₁zero, Complex.ofReal_zero, add_zero]⟩
      ext₂ := ⟨S.metric_ext₂, S.form_ext₂, fun y => by rw [S.pot_ext₂, hη₂zero, Complex.ofReal_zero, add_zero]⟩
      smooth := ⟨S.form_smooth₁, S.form_smooth₂, S.pot_smooth₁.add (Complex.ofRealCLM.contDiff.contMDiff.comp hη₁),
        S.pot_smooth₂.add (Complex.ofRealCLM.contDiff.contMDiff.comp hη₂)⟩
      μ₁ := μ₁, μ₂ := μ₂, vol₁ := hμ₁, vol₂ := hμ₂, inj₁ := hi₁, inj₂ := hi₂
      θ := θ, θinv := θinv
      θ_nbhd := by
        have hImg : θ '' D.D₁.coord.source = D.D₂.coord.source := capMap_image D
        have hOpen : IsOpen (θ '' D.D₁.coord.source) := by rw [hImg]; exact D.D₂.open_source
        have hInvSmooth : ContMDiffOn J J ∞ θinv (θ '' D.D₁.coord.source) := by
          rw [hImg]
          exact capMapInv_smooth D
        refine ⟨D.D₁.coord.source, D.D₁.open_source, P.left.closure_sub, capMap_smooth D,
          (capMap_left D).injOn, hOpen, hInvSmooth,
          capMap_left D, ?_, hθE⟩
        rintro _ ⟨x, hx, rfl⟩
        exact (capMap_range D P x hx.1).mp hx.2
      seam := capMap_patch D P hΘΓ
      cap_metric := S.metric_match
      cap_form := S.form_match
      cap_pot := fun x hx => by
        change S.potential₂ (θ x) + (η₂ (θ x) : ℂ) = S.potential₁ x + (η₁ x : ℂ)
        rw [S.pot_match x hx, hη x hx] }
  exact ⟨S', rfl, rfl, rfl, rfl, rfl, rfl⟩

end LocalCalderon.Global
