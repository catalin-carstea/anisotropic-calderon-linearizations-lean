module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN3CapSource
import Proof.LocalCalderon.GlobalN3CapGlue
import Proof.LocalCalderon.GlobalN3CapConormal
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG11Transpose
import Proof.LocalCalderon.GlobalG11RowUniqueness
import Proof.LocalCalderon.GlobalPatchG5
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

public section

noncomputable section
namespace LocalCalderon.Global.N3
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [ConnectedSpace M] [ConnectedSpace N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem integral_restrict_of_tsupport {P : Type*} [TopologicalSpace P]
    [MeasurableSpace P] {ρ : Measure P} {f : P → ℂ} {V : Set P}
    (h : tsupport f ⊆ V) (u : P → ℂ) :
    (∫ x in V, f x * u x ∂ρ) = ∫ x, f x * u x ∂ρ := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  exact Eventually.of_forall fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (h hx')), zero_mul]

omit [ConnectedSpace M] [ConnectedSpace N] [IsManifold (𝓡∂ n) ∞ M]
  [IsManifold (𝓡∂ n) ∞ N] [T2Space M] [T2Space N] in
private theorem integrable_weighted_kernel {ρ : Measure N} {σ : Measure M} {K : N × M → ℂ}
    (hK : Integrable K (ρ.prod σ)) {H : N → ℂ} {F : M → ℂ}
    (hH : Continuous H) (hF : Continuous F) :
    Integrable (fun z => H z.1 * K z * F z.2) (ρ.prod σ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact (hK.bdd_mul (hH.measurable.comp measurable_fst).aestronglyMeasurable
    (Eventually.of_forall fun x => hC x.1 (mem_univ _))).mul_bdd
      (hF.measurable.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun x => hD x.2 (mem_univ _))

private theorem ae_zero_of_smooth_tests {P : Type*} [TopologicalSpace P] [T2Space P]
    [CompactSpace P] [ChartedSpace (EuclideanHalfSpace n) P] [IsManifold J ∞ P]
    [MeasurableSpace P] [BorelSpace P] {ρ : Measure P} [IsFiniteMeasure ρ]
    {U : Set P} (hU : IsOpen U) {f : P → ℂ}
    (hf : Integrable f (ρ.restrict U))
    (h : ∀ H : P → ℂ, ContMDiff J Cc ∞ H → tsupport H ⊆ U →
      ∫ x in U, H x * f x ∂ρ = 0) :
    f =ᵐ[ρ.restrict U] 0 := by
  have he := hU.ae_eq_zero_of_integral_contMDiff_smul_eq_zero J (IntegrableOn.locallyIntegrableOn hf) ?_
  · exact (ae_restrict_iff' hU.measurableSet).mpr he
  · intro H hH _ hHS
    have hc : tsupport (fun x => (H x : ℂ)) ⊆ U :=
      (closure_mono (fun x hx => by simpa using hx)).trans hHS
    have hs : ContMDiff J Cc ∞ (fun x => (H x : ℂ)) :=
      Complex.ofRealCLM.contDiff.contMDiff.comp hH
    simp only [Complex.real_smul]
    rw [← integral_restrict_of_tsupport hc f]
    simpa only [Complex.real_smul] using h _ hs hc

private theorem kernel_eq_of_rectangle_tests {μ : Measure M} {ν : Measure N}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [MeasurableSpace.CountablyGenerated M]
    {U : Set N} {V : Set M} (hU : IsOpen U) (hV : IsOpen V) {G K : N × M → ℂ}
    (hG : Integrable G ((ν.restrict U).prod (μ.restrict V)))
    (hK : Integrable K ((ν.restrict U).prod (μ.restrict V)))
    (h : ∀ (H : N → ℂ) (F : M → ℂ), ContMDiff J Cc ∞ H → tsupport H ⊆ U →
      ContMDiff J Cc ∞ F → tsupport F ⊆ V →
      ∫ z, H z.1 * (G z - K z) * F z.2 ∂(ν.restrict U).prod (μ.restrict V) = 0) :
    G =ᵐ[(ν.restrict U).prod (μ.restrict V)] K := by
  let D : N × M → ℂ := G - K
  let ρ := ν.restrict U
  let σ := μ.restrict V
  have hD : Integrable D (ρ.prod σ) := hG.sub hK
  have hrow (F : M → ℂ) (hF : ContMDiff J Cc ∞ F) (hFV : tsupport F ⊆ V) :
      (fun x => ∫ y, D (x, y) * F y ∂σ) =ᵐ[ρ] 0 := by
    have hW : Integrable (fun z => D z * F z.2) (ρ.prod σ) := by
      simpa only [one_mul] using integrable_weighted_kernel hD (H := fun _ => 1)
        continuous_const hF.continuous
    apply ae_zero_of_smooth_tests (n := n) hU hW.integral_prod_left
    intro H hH hHU
    have he := h H F hH hHU hF hFV
    change (∫ z, H z.1 * D z * F z.2 ∂ρ.prod σ) = 0 at he
    rw [integral_prod _ (integrable_weighted_kernel hD hH.continuous hF.continuous)] at he
    simpa only [mul_assoc, integral_const_mul] using he
  have hcol (s : Set N) (hs : MeasurableSet s) :
      (fun y => ∫ x in s, D (x, y) ∂ρ) =ᵐ[σ] 0 := by
    have hDs : Integrable D ((ρ.restrict s).prod σ) :=
      hD.mono_measure (Measure.prod_mono (Measure.restrict_le_self) le_rfl)
    apply ae_zero_of_smooth_tests (n := n) hV hDs.integral_prod_right
    intro F hF hFV
    have hW : Integrable (fun z => D z * F z.2) ((ρ.restrict s).prod σ) := by
      simpa only [one_mul] using integrable_weighted_kernel hDs (H := fun _ => 1)
        continuous_const hF.continuous
    calc
      _ = ∫ y, ∫ x in s, D (x, y) * F y ∂ρ ∂σ := by
        simp_rw [mul_comm (F _), integral_mul_const]
        rfl
      _ = ∫ x in s, ∫ y, D (x, y) * F y ∂σ ∂ρ := (integral_integral_swap hW).symm
      _ = 0 := by
        rw [integral_congr_ae (ae_restrict_of_ae (hrow F hF hFV))]
        simp
  have hsets (t : Set M) (ht : MeasurableSet t) :
      (fun x => ∫ y in t, D (x, y) ∂σ) =ᵐ[ρ] 0 := by
    have hDt : Integrable D (ρ.prod (σ.restrict t)) :=
      hD.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    apply hDt.integral_prod_left.ae_eq_of_forall_setIntegral_eq _ _ (integrable_zero _ _ _)
    intro s hs _
    have hDst : Integrable D ((ρ.restrict s).prod (σ.restrict t)) :=
      hDt.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    simp only [Pi.zero_apply, integral_zero]
    rw [integral_integral_swap hDst,
      integral_congr_ae (ae_restrict_of_ae (hcol s hs))]
    simp
  apply G11.ae_eq_of_row_tests hG.aestronglyMeasurable hK.aestronglyMeasurable hG.prod_right_ae hK.prod_right_ae
  intro t ht
  filter_upwards [hsets t ht, hG.prod_right_ae, hK.prod_right_ae] with x hx h1 h2
  change (∫ y in t, G (x, y) - K (x, y) ∂σ) = 0 at hx
  rw [integral_sub h1.integrableOn h2.integrableOn, sub_eq_zero] at hx
  exact hx

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
  (S : PreEnlarged n g g' Γ Δ ι A A' q q')

private theorem cap_restrict_transport {W : Set M} (hW : IsOpen W) (hWE : W ⊆ S.c₁.E) :
    IsOpen (S.θ '' W) ∧
      AEMeasurable S.θ (S.μ₁.restrict W) ∧ AEMeasurable S.θinv (S.μ₂.restrict (S.θ '' W)) ∧
      (S.μ₁.restrict W).map S.θ = S.μ₂.restrict (S.θ '' W) ∧
      (S.μ₂.restrict (S.θ '' W)).map S.θinv = S.μ₁.restrict W := by
  obtain ⟨Ω, hΩ, hE, hθ, hinj, hΩ', hψ, hInv, _, _⟩ := S.θ_nbhd
  have hWΩ := hWE.trans (subset_closure.trans hE)
  let e := nbhdDiffeomorph hΩ hθ hΩ' hψ hInv
  have hW' : IsOpen (S.θ '' W) :=
    e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hW hWΩ
  have hm₁ := (hθ.mono hWΩ).continuousOn.aemeasurable (μ := S.μ₁) hW.measurableSet
  have hm₂ := (hψ.mono (image_mono hWΩ)).continuousOn.aemeasurable
    (μ := S.μ₂) hW'.measurableSet
  have hmap := volume_map_of_isometricOn S.vol₁ S.vol₂ hW (hθ.mono hWΩ)
    (hinj.mono hWΩ) (fun x hx => S.cap_metric x (hWE hx))
  refine ⟨hW', hm₁, hm₂, hmap, ?_⟩
  have hcomp : S.θinv ∘ S.θ =ᵐ[S.μ₁.restrict W] id := by
    filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    exact hInv (hWΩ hx)
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable (hmap.symm ▸ hm₂) hm₁,
    Measure.map_congr hcomp, Measure.map_id]

private theorem smoothForm_neg {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace n) P] [IsManifold J ∞ P] {B : Form n P}
    (hB : SmoothForm B) : SmoothForm (-B) := by
  intro p i
  exact (hB p i).neg

private theorem mixed_rectangle_pairing
    (hn : 3 ≤ n) (hΓ : Patch n Γ) (hΔ : Patch n Δ) (hι : PatchMap n Γ Δ ι)
    (hD : ∀ μ ν, MetricVolume S.g₀ μ → MetricVolume S.g₀' ν →
      DataInclusion S.g₀ S.g₀' μ ν Γ Δ ι S.A₀ S.A₀' S.q₀ S.q₀')
    {G₁ : M × M → ℂ} {G₂ : N × N → ℂ} (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁)
    (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUE : U ⊆ S.c₁.E) (hVE : V ⊆ S.c₁.E)
    (hG : Integrable (fun z : N × M => G₁ (S.θinv z.1, z.2))
      ((S.μ₂.restrict (S.θ '' U)).prod (S.μ₁.restrict V)))
    (hK : Integrable (fun z : N × M => G₂ (z.1, S.θ z.2))
      ((S.μ₂.restrict (S.θ '' U)).prod (S.μ₁.restrict V)))
    (H : N → ℂ) (F : M → ℂ) (hH : ContMDiff J Cc ∞ H) (hHU : tsupport H ⊆ S.θ '' U)
    (hF : ContMDiff J Cc ∞ F) (hFV : tsupport F ⊆ V) :
    ∫ z : N × M, H z.1 * (G₁ (S.θinv z.1, z.2) - G₂ (z.1, S.θ z.2)) * F z.2
      ∂(S.μ₂.restrict (S.θ '' U)).prod (S.μ₁.restrict V) = 0 := by
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  have hq₂ : MemLp S.q₂ ⊤ S.μ₂ :=
    S.smooth.2.2.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFLp : MemLp F 2 S.μ₁ :=
    hF.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHLp : MemLp H 2 S.μ₂ :=
    hH.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨u, hu, hu0, huW⟩ := exists_smooth_response S.vol₁ S.smooth.1 S.smooth.2.2.1 S.inj₁ hF
  obtain ⟨hi₂, _, _⟩ := dirichlet_solvable n N S.vol₂ S.smooth.2.1 hq₂ S.inj₂
  obtain ⟨v, hv, hv0, hvW⟩ := exists_smooth_response S.vol₂
    (smoothForm_neg S.smooth.2.1) S.smooth.2.2.2 hi₂ hH
  obtain ⟨hU', _, hψU, _, hUm⟩ := cap_restrict_transport S hU hUE
  obtain ⟨hV', hθV, _, hVm, _⟩ := cap_restrict_transport S hV hVE
  let ρ := S.μ₂.restrict (S.θ '' U)
  let σ := S.μ₁.restrict V
  have hUE' : S.θ '' U ⊆ S.c₂.E := by
    obtain ⟨_, _, _, _, _, _, _, _, _, he⟩ := S.θ_nbhd
    exact he ▸ image_mono hUE
  have hmain := smooth_response_pairing S hn hΓ hΔ hι hD hF (hFV.trans hVE) hH
    (hHU.trans hUE') hu hu0 hv hv0 huW hvW
  rw [← integral_restrict_of_tsupport hFV (fun y => v (S.θ y)),
    ← integral_restrict_of_tsupport hHU (fun x => u (S.θinv x))] at hmain
  change (∫ y, F y * v (S.θ y) ∂σ) = ∫ x, H x * u (S.θinv x) ∂ρ at hmain
  have huK : ∀ᵐ x ∂ρ, u (S.θinv x) = ∫ y, G₁ (S.θinv x, y) * F y ∂σ := by
    have he := h₁.forward F hFLp u (dform u) huW
    have ht : Tendsto S.θinv (ae ρ) (ae S.μ₁) :=
      (Measure.tendsto_ae_map hψU).mono_right (hUm.symm ▸ ae_mono Measure.restrict_le_self)
    filter_upwards [ht he] with x hx
    change u (S.θinv x) = ∫ y, G₁ (S.θinv x, y) * F y ∂S.μ₁ at hx
    rw [hx]
    simpa only [mul_comm] using (integral_restrict_of_tsupport hFV (fun y => G₁ (S.θinv x, y))).symm
  have hvK : ∀ᵐ y ∂σ, v (S.θ y) = ∫ x, H x * G₂ (x, S.θ y) ∂ρ := by
    have he := h₂.transpose H hHLp v (dform v) hvW
    have ht : Tendsto S.θ (ae σ) (ae S.μ₂) :=
      (Measure.tendsto_ae_map hθV).mono_right (hVm.symm ▸ ae_mono Measure.restrict_le_self)
    filter_upwards [ht he] with y hy
    change v (S.θ y) = ∫ x, G₂ (x, S.θ y) * H x ∂S.μ₂ at hy
    rw [hy]
    simpa only [mul_comm] using (integral_restrict_of_tsupport hHU (fun x => G₂ (x, S.θ y))).symm
  have hG' := integrable_weighted_kernel hG hH.continuous hF.continuous
  have hK' := integrable_weighted_kernel hK hH.continuous hF.continuous
  have hGeq : (∫ z : N × M, H z.1 * G₁ (S.θinv z.1, z.2) * F z.2 ∂ρ.prod σ) =
      ∫ x, H x * u (S.θinv x) ∂ρ := by
    rw [integral_prod _ hG']
    refine integral_congr_ae ?_
    filter_upwards [huK] with x hx
    rw [hx, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hKeq : (∫ z : N × M, H z.1 * G₂ (z.1, S.θ z.2) * F z.2 ∂ρ.prod σ) =
      ∫ y, F y * v (S.θ y) ∂σ := by
    rw [integral_prod_symm _ hK']
    refine integral_congr_ae ?_
    filter_upwards [hvK] with y hy
    rw [hy, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [mul_sub, sub_mul]
  rw [integral_sub hG' hK', hGeq, hKeq, hmain, sub_self]

private theorem kernel_eq_on_rectangle
    (hn : 3 ≤ n) (hΓ : Patch n Γ) (hΔ : Patch n Δ) (hι : PatchMap n Γ Δ ι)
    (hD : ∀ μ ν, MetricVolume S.g₀ μ → MetricVolume S.g₀' ν →
      DataInclusion S.g₀ S.g₀' μ ν Γ Δ ι S.A₀ S.A₀' S.q₀ S.q₀')
    {G₁ : M × M → ℂ} {G₂ : N × N → ℂ} (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁)
    (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUE : closure U ⊆ S.c₁.E)
    (hVE : closure V ⊆ S.c₁.E) (hd : Disjoint (closure U) (closure V)) :
    ∀ᵐ z ∂((S.μ₁.restrict U).prod (S.μ₁.restrict V)),
      G₁ z = G₂ (S.θ z.1, S.θ z.2) := by
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  let _ : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : E n // 0 ≤ x 0})
  let _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let _ : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) N
  have hUE' := subset_closure.trans hUE
  have hVE' := subset_closure.trans hVE
  obtain ⟨hU', hθU, hψU, hUm, hUim⟩ := cap_restrict_transport S hU hUE'
  obtain ⟨hV', hθV, _, hVm, _⟩ := cap_restrict_transport S hV hVE'
  let ρ := S.μ₂.restrict (S.θ '' U)
  let σ := S.μ₁.restrict V
  let τ := S.μ₁.restrict U
  let ρ' := S.μ₂.restrict (S.θ '' V)
  obtain ⟨Ω, _, hΩE, hθ, hθi, _, _, hInv, _, _⟩ := S.θ_nbhd
  have hUEΩ := hUE.trans (subset_closure.trans hΩE)
  have hVEΩ := hVE.trans (subset_closure.trans hΩE)
  have h₁i : Integrable G₁ (τ.prod σ) :=
    ((h₁.separated (closure U) (closure V) isClosed_closure.isCompact
      isClosed_closure.isCompact hd).mono_measure
      (Measure.prod_mono (Measure.restrict_mono subset_closure le_rfl)
        (Measure.restrict_mono subset_closure le_rfl))).integrable (by norm_num)
  have h₂i : Integrable G₂ (ρ.prod ρ') := by
    have hd' : Disjoint (S.θ '' closure U) (S.θ '' closure V) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have he := hθi (hVEΩ hy) (hUEΩ hx) hxy
      exact disjoint_left.1 hd hx (he ▸ hy)
    have hCU := isClosed_closure.isCompact.image_of_continuousOn (hθ.continuousOn.mono hUEΩ)
    have hCV := isClosed_closure.isCompact.image_of_continuousOn (hθ.continuousOn.mono hVEΩ)
    exact ((h₂.separated _ _ hCU hCV hd').mono_measure
      (Measure.prod_mono (Measure.restrict_mono (image_mono subset_closure) le_rfl)
        (Measure.restrict_mono (image_mono subset_closure) le_rfl))).integrable (by norm_num)
  have hm₁ : (ρ.prod σ).map (Prod.map S.θinv id) = τ.prod σ := by
    rw [← Measure.map_prod_map_of_aemeasurable _ _ hψU measurable_id.aemeasurable,
      hUim, Measure.map_id]
  have hm₂ : (ρ.prod σ).map (Prod.map id S.θ) = ρ.prod ρ' := by
    rw [← Measure.map_prod_map_of_aemeasurable _ _ measurable_id.aemeasurable hθV,
      hVm, Measure.map_id]
  have hGi : Integrable (fun z : N × M => G₁ (S.θinv z.1, z.2)) (ρ.prod σ) :=
    (hm₁.symm ▸ h₁i).comp_aemeasurable (hψU.prodMap measurable_id.aemeasurable)
  have hKi : Integrable (fun z : N × M => G₂ (z.1, S.θ z.2)) (ρ.prod σ) :=
    (hm₂.symm ▸ h₂i).comp_aemeasurable (measurable_id.aemeasurable.prodMap hθV)
  have he := kernel_eq_of_rectangle_tests (n := n) hU' hV hGi hKi
    (mixed_rectangle_pairing S hn hΓ hΔ hι hD h₁ h₂ hU hV hUE' hVE' hGi hKi)
  have hmap : (τ.prod σ).map (Prod.map S.θ id) = ρ.prod σ := by
    rw [← Measure.map_prod_map_of_aemeasurable _ _ hθU measurable_id.aemeasurable,
      hUm, Measure.map_id]
  have hT : Tendsto (Prod.map S.θ id) (ae (τ.prod σ)) (ae (ρ.prod σ)) := by
    rw [← hmap]
    exact Measure.tendsto_ae_map (hθU.prodMap measurable_id.aemeasurable)
  have he' := hT he
  have hUmem : ∀ᵐ z ∂τ.prod σ, z.1 ∈ U := by
    apply (Measure.ae_prod_iff_ae_ae (hU.measurableSet.preimage measurable_fst)).2
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact Eventually.of_forall fun _ => hx
  filter_upwards [he', hUmem] with z hz hzU
  change G₁ (S.θinv (S.θ z.1), z.2) = G₂ (S.θ z.1, S.θ z.2) at hz
  rw [hInv (hUEΩ (subset_closure hzU))] at hz
  exact hz

/-- Agreement on separated rectangles determines the full cap kernel modulo the
metric-volume null diagonal. -/
theorem kernel_on_cap
    (hn : 3 ≤ n) (hΓ : Patch n Γ) (hΔ : Patch n Δ) (hι : PatchMap n Γ Δ ι)
    (hD : ∀ μ ν, MetricVolume S.g₀ μ → MetricVolume S.g₀' ν →
      DataInclusion S.g₀ S.g₀' μ ν Γ Δ ι S.A₀ S.A₀' S.q₀ S.q₀')
    {G₁ : M × M → ℂ} {G₂ : N × N → ℂ} (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁)
    (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂) :
    ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E), G₁ z = G₂ (S.θ z.1, S.θ z.2) := by
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  let _ : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : E n // 0 ≤ x 0})
  let _ : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  let μ := S.μ₁.prod S.μ₁
  let C := S.c₁.E ×ˢ S.c₁.E
  let D := C ∩ (diagonal M)ᶜ
  let K : M × M → ℂ := fun z => G₁ z - G₂ (S.θ z.1, S.θ z.2)
  have he : K =ᵐ[μ.restrict D] 0 := by
    apply GP.ae_zero_of_local
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
    obtain ⟨U, hxU, hU, V, hyV, hV, hd⟩ := exists_open_nhds_disjoint_closure
      (show x ≠ y from hxy)
    obtain ⟨P, hP, hxP, hPC⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
      (S.c₁.isOpen_E.mem_nhdsSet.2 (singleton_subset_iff.2 hx))
    obtain ⟨Q, hQ, hyQ, hQC⟩ := (isCompact_singleton (x := y)).exists_isOpen_closure_subset
      (S.c₁.isOpen_E.mem_nhdsSet.2 (singleton_subset_iff.2 hy))
    have hU' := hU.inter hP
    have hV' := hV.inter hQ
    have hUE := (closure_mono (inter_subset_right : U ∩ P ⊆ P)).trans hPC
    have hVE := (closure_mono (inter_subset_right : V ∩ Q ⊆ Q)).trans hQC
    have hd' := hd.mono (closure_mono (inter_subset_left : U ∩ P ⊆ U))
      (closure_mono (inter_subset_left : V ∩ Q ⊆ V))
    refine ⟨(U ∩ P) ×ˢ (V ∩ Q), hU'.prod hV',
      ⟨⟨hxU, hxP (mem_singleton x)⟩, ⟨hyV, hyQ (mem_singleton y)⟩⟩, ?_⟩
    have hre := kernel_eq_on_rectangle S hn hΓ hΔ hι hD h₁ h₂ hU' hV' hUE hVE hd'
    rw [Measure.prod_restrict] at hre
    exact hre.mono fun z hz => sub_eq_zero.mpr hz
  have hr : μ.restrict C = μ.restrict D := by
    apply Measure.restrict_congr_set
    filter_upwards [G11.metricVolume_prod_offDiag S.vol₁] with z hz
    simp [D, hz]
  change ∀ᵐ z ∂μ.restrict C, _
  rw [hr]
  exact he.mono fun z hz => sub_eq_zero.mp hz

end LocalCalderon.Global.N3
