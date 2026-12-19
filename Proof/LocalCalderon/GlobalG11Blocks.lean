module

public import Proof.LocalCalderon.GlobalG11Far
import Mathlib
import Proof.LocalCalderon.GreenBdRepresentative
import Proof.LocalCalderon.GlobalG10

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology ContDiff Manifold
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem exists_measurable_greenBlock (hn : 2 ≤ n) {L : Thm21.Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {G : Thm21.P n → ℂ} (hG : Thm21.GreenKernel L U G) :
    ∃ H : Thm21.P n → ℂ, Measurable H ∧
      ContinuousOn H (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ Thm21.offDiag) ∧
      H =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G ∧
      Thm21.GreenKernel L U H := by
  classical
  obtain ⟨G', he, hreg⟩ := Thm21.GB.green_contDiffOn hn hL hG
  let X := ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ Thm21.offDiag
  have hXm : MeasurableSet X := ((U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl).measurableSet
  let H := X.indicator G'
  have hHm : Measurable H := by
    have hEq : H = X.piecewise G' (fun _ => (0 : ℂ)) := by
      funext z
      by_cases h : z ∈ X <;> simp [H, h]
    rw [hEq]
    exact hreg.continuousOn.measurable_piecewise continuous_const.continuousOn hXm
  have hHe : H =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G' := by
    rw [← Thm21.GB.restrict_inter_offDiag (by omega)]
    exact ae_restrict_of_forall_mem hXm fun z hz => indicator_of_mem hz _
  have hHc : ContinuousOn H X := hreg.continuousOn.congr
    (fun z hz => indicator_of_mem hz G')
  exact ⟨H, hHm, hHc, hHe.trans he, greenKernel_congr_ae hG (hHe.trans he).symm⟩

theorem integrable_patch_pullback {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n)))
    {f : M → ℂ} (hfm : AEStronglyMeasurable f (μ.restrict (c.φ '' K)))
    (hi : Integrable (fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y))
      (volume.restrict K)) :
    Integrable f (μ.restrict (c.φ '' K)) := by
  rw [← patchMeasure_restrict_map hμ c hK hKU] at hfm ⊢
  refine (integrable_map_measure hfm ((GP.aemeasurable_phi g c).mono_measure
    Measure.restrict_le_self)).2 ?_
  rw [GP.patchMeasure, restrict_withDensity hK.measurableSet,
    Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKU]
  refine (integrable_withDensity_iff_integrable_smul₀'
    ((GP.aemeasurable_density g c).mono_measure (Measure.restrict_mono hKU le_rfl))
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2 ?_
  exact hi.congr (Eventually.of_forall fun x => by
    change (Thm21.Jg (pullMetric g c.φ) x : ℂ) * f (c.φ x) =
      (ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) x)).toReal • f (c.φ x)
    have hJ : 0 ≤ Thm21.Jg (pullMetric g c.φ) x := Real.sqrt_nonneg _
    rw [ENNReal.toReal_ofReal hJ, Complex.real_smul])

theorem exists_near_measurable_block (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q) (c : CoordPatch n M)
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n))) :
    ∃ G : Thm21.P n → ℂ, Measurable G ∧
      ContinuousOn G (((c.U : Set (E n)) ×ˢ (c.U : Set (E n))) ∩ Thm21.offDiag) ∧
      Thm21.GreenKernel (patchOp c g A q) c.U G ∧
      ∀ (F : M → ℂ), MemLp F 2 μ → ∀ u Du,
      WeakDirichlet g μ A q u Du ((c.φ '' K).indicator F) →
      ∀ᵐ x ∂μ.restrict (c.φ '' K),
        Integrable (fun y => G (c.ψ x, c.ψ y) * F y) (μ.restrict (c.φ '' K)) ∧
        u x = ∫ y in c.φ '' K, G (c.ψ x, c.ψ y) * F y ∂μ := by
  obtain ⟨G₀, hG₀, hRep⟩ := exists_near_block hμ hA hq hn hinj c
  obtain ⟨G, hGm, hGc, he, hG⟩ := exists_measurable_greenBlock hn (patchOp_admissible hμ c hA hq) hG₀
  have he' : G =ᵐ[(volume.restrict (c.U : Set (E n))).prod
      (volume.restrict (c.U : Set (E n)))] G₀ := by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hslice := Measure.ae_ae_of_ae_prod he'
  refine ⟨G, hGm, hGc, hG, fun F hF u Du hu => ?_⟩
  let f := patchSource g c K F
  obtain ⟨hf, hfc, hfs⟩ := patchSource_memLp hμ c hK hKU hF
  obtain ⟨C, hC⟩ := hG.bounded K hKU hK
  have hzero : ∀ y ∉ K, f y = 0 := fun _ hy => indicator_of_notMem hy _
  have hcoord := (hC f hf hzero).1
  have hrep : ∀ᵐ x ∂volume.restrict K,
      u (c.φ x) = ∫ y in c.φ '' K, G₀ (x, c.ψ y) * F y ∂μ := by
    have h1 := (ae_patch n M hμ c _).mp (hRep K hK hKU F hF u Du hu)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU h1, ae_restrict_mem hK.measurableSet] with x hx hxK
    simpa only [c.left_inv x (hKU hxK)] using hx
  have hKimg := (hK.image_of_continuousOn (c.smooth.continuousOn.mono hKU)).measurableSet
  have hψm : AEMeasurable c.ψ (μ.restrict (c.φ '' K)) :=
    (c.inv_smooth.continuousOn.mono (image_mono hKU)).aemeasurable hKimg
  let ρ := (GP.patchMeasure g c).restrict K
  have hmap : ρ.map c.φ = μ.restrict (c.φ '' K) := patchMeasure_restrict_map hμ c hK hKU
  have hφ : AEMeasurable c.φ ρ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  have hρ : ρ ≪ volume.restrict K := by
    change (GP.patchMeasure g c).restrict K ≪ _
    rw [GP.patchMeasure, restrict_withDensity hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKU]
    exact withDensity_absolutelyContinuous _ _
  have hx (x : E n) (hxK : x ∈ K) :
      Integrable (fun y => G (x, y) * f y) (volume.restrict (c.U : Set (E n))) →
      Integrable (fun y => G (c.ψ (c.φ x), c.ψ y) * F y) (μ.restrict (c.φ '' K)) := by
    intro hi
    rw [c.left_inv x (hKU hxK)]
    have hmg : AEStronglyMeasurable (fun y => G (x, c.ψ y)) (μ.restrict (c.φ '' K)) :=
      (hGm.comp_aemeasurable (aemeasurable_const.prodMk hψm)).aestronglyMeasurable
    apply integrable_patch_pullback hμ c hK hKU (hmg.mul hF.aestronglyMeasurable.restrict)
    refine (hi.mono_measure (Measure.restrict_mono hKU le_rfl)).congr ?_
    exact ae_restrict_of_forall_mem hK.measurableSet fun y hy => by
      change G (x, y) * patchSource g c K F y =
        (Thm21.Jg (pullMetric g c.φ) y : ℂ) * (G (x, c.ψ (c.φ y)) * F (c.φ y))
      rw [c.left_inv y (hKU hy), patchSource, indicator_of_mem hy]
      ring
  have hfinal : ∀ᵐ x ∂ρ, Integrable (fun y => G (c.ψ (c.φ x), c.ψ y) * F y) (μ.restrict (c.φ '' K)) ∧
      u (c.φ x) = ∫ y in c.φ '' K, G (c.ψ (c.φ x), c.ψ y) * F y ∂μ := by
    apply hρ.ae_le
    filter_upwards [hrep, hcoord, ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hKU hslice] with x hrep' hi hxK he'
    refine ⟨hx x hxK hi, ?_⟩
    rw [c.left_inv x (hKU hxK), hrep', ← patchKernel_block_apply hμ c hK hKU G₀ F x,
      ← patchKernel_block_apply hμ c hK hKU G F x]
    exact integral_congr_ae (he'.mono fun y hy => congrArg (· * f y) hy.symm)
  -- Transfer the a.e. statement through the actual chart embedding; the assertion
  -- itself contains an integrability predicate, so no measurability test is needed.
  have hψleft : ∀ᵐ x ∂ρ, c.ψ (c.φ x) = x :=
    hρ.ae_le (ae_restrict_of_forall_mem hK.measurableSet fun x hx => c.left_inv x (hKU hx))
  have hψright : ∀ᵐ x ∂(ρ.map c.φ), c.φ (c.ψ x) = x := by
    rw [hmap]
    filter_upwards [ae_restrict_mem hKimg] with x hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [c.left_inv y (hKU hy)]
  have hψae : AEMeasurable c.ψ (ρ.map c.φ) := by rw [hmap]; exact hψm
  have hmψ : (ρ.map c.φ).map c.ψ = ρ := by
    rw [AEMeasurable.map_map_of_aemeasurable hψae hφ]
    exact (Measure.map_congr (show c.ψ ∘ c.φ =ᵐ[ρ] id from hψleft)).trans Measure.map_id
  have hρae := Measure.tendsto_ae_map hψae
  rw [hmψ] at hρae
  have hz := hρae.eventually hfinal
  have hfin : ∀ᵐ x ∂ρ.map c.φ,
      Integrable (fun y => G (c.ψ x, c.ψ y) * F y) (μ.restrict (c.φ '' K)) ∧
        u x = ∫ y in c.φ '' K, G (c.ψ x, c.ψ y) * F y ∂μ := by
    filter_upwards [hz, hψright] with x hh hx
    simpa only [hx] using hh
  exact hmap ▸ hfin

end LocalCalderon.Global.G11
