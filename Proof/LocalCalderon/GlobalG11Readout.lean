module

public import Proof.LocalCalderon.GlobalG11Local
public import Proof.LocalCalderon.GlobalG11Uniq
import Proof.LocalCalderon.GlobalG11Inverse
import Proof.LocalCalderon.GreenBdRepresentative
import Proof.LocalCalderon.GlobalG10

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem patchMeasure_restrict_map {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n))) :
    (GP.patchMeasure g c |>.restrict K).map c.φ = μ.restrict (c.φ '' K) := by
  have hm := (hK.image_of_continuousOn (c.smooth.continuousOn.mono hKU)).measurableSet
  have he : (GP.patchMeasure g c).restrict (c.φ ⁻¹' (c.φ '' K)) =
      (GP.patchMeasure g c).restrict K := by
    apply Measure.restrict_congr_set
    have hu : ∀ᵐ y ∂(GP.patchMeasure g c), y ∈ (c.U : Set (E n)) :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem c.U.isOpen.measurableSet)
    filter_upwards [hu] with y hy
    constructor
    · rintro ⟨z, hz, he⟩
      have eq : y = z := by rw [← c.left_inv y hy, ← c.left_inv z (hKU hz), he]
      simpa [eq] using hz
    · intro hyK
      exact mem_image_of_mem _ hyK
  rw [← he, ← Measure.restrict_map_of_aemeasurable (GP.aemeasurable_phi g c) hm,
    ← GP.restrict_eq_map hμ c, Measure.restrict_restrict hm,
    inter_eq_left.2 (image_mono hKU)]

theorem restrict_le_smul_patchMeasure (g : Metric n M) (c : CoordPatch n M)
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n))) :
    ∃ b : ℝ≥0∞, b ≠ ⊤ ∧ volume.restrict K ≤ b • (GP.patchMeasure g c).restrict K := by
  obtain ⟨m, hm, hbound⟩ := exists_min_jg g c hK hKU
  let m' := ENNReal.ofReal m
  have hm0 : m' ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hmt : m' ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨m'⁻¹, ENNReal.inv_ne_top.2 hm0, ?_⟩
  have hsm : m' • volume.restrict K ≤ (GP.patchMeasure g c).restrict K := by
    rw [GP.patchMeasure, restrict_withDensity hK.measurableSet,
      Measure.restrict_restrict hK.measurableSet, inter_eq_left.2 hKU, ← withDensity_const]
    exact withDensity_mono (ae_restrict_of_forall_mem hK.measurableSet fun y hy =>
      ENNReal.ofReal_le_ofReal (hbound y hy))
  have hle : m'⁻¹ • (m' • volume.restrict K) ≤ m'⁻¹ • (GP.patchMeasure g c).restrict K := by
    gcongr
  rwa [smul_smul, ENNReal.inv_mul_cancel hm0 hmt, one_smul] at hle

theorem memLp_patchKernel_rect {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K T : Set (E n)} (hK : IsCompact K) (hT : IsCompact T)
    (hKU : K ⊆ (c.U : Set (E n))) (hTU : T ⊆ (c.U : Set (E n)))
    {G : M × M → ℂ} (hG : MemLp G 2 ((μ.restrict (c.φ '' K)).prod (μ.restrict (c.φ '' T)))) :
    MemLp (patchKernel c G) 2 ((volume.restrict K).prod (volume.restrict T)) := by
  let ρ := (GP.patchMeasure g c).restrict K
  let σ := (GP.patchMeasure g c).restrict T
  have hr : ρ.map c.φ = μ.restrict (c.φ '' K) := patchMeasure_restrict_map hμ c hK hKU
  have hs : σ.map c.φ = μ.restrict (c.φ '' T) := patchMeasure_restrict_map hμ c hT hTU
  have hφr : AEMeasurable c.φ ρ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  have hφs : AEMeasurable c.φ σ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : IsFiniteMeasure σ := ⟨by
    have hh : σ.map c.φ univ < ⊤ := by rw [hs]; exact measure_lt_top _ _
    rwa [Measure.map_apply_of_aemeasurable hφs MeasurableSet.univ, preimage_univ] at hh⟩
  rw [← hr, ← hs, Measure.map_prod_map_of_aemeasurable ρ σ hφr hφs] at hG
  have hprod : AEMeasurable (Prod.map c.φ c.φ) (ρ.prod σ) := by fun_prop
  have hL : MemLp (patchKernel c G) 2 (ρ.prod σ) := hG.comp_of_map hprod
  obtain ⟨a, ha, hK'⟩ := restrict_le_smul_patchMeasure g c hK hKU
  obtain ⟨b, hb, hT'⟩ := restrict_le_smul_patchMeasure g c hT hTU
  have hle := Measure.prod_mono hK' hT'
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hle
  exact (hL.smul_measure (ENNReal.mul_ne_top ha hb)).mono_measure hle

theorem patchKernel_offDiag_l2 {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {G : M × M → ℂ}
    (hG : ∀ K ⊆ (𝓡∂ n).interior M, IsCompact K → ∀ T : Set M, IsCompact T → Disjoint K T →
      MemLp G 2 ((μ.restrict K).prod (μ.restrict T))) :
    Thm21.L2LocOn (((c.U : Set (E n)) ×ˢ (c.U : Set (E n))) ∩ Thm21.offDiag) (patchKernel c G) := by
  let X := ((c.U : Set (E n)) ×ˢ (c.U : Set (E n))) ∩ Thm21.offDiag
  have hX : IsOpen X := (c.U.isOpen.prod c.U.isOpen).inter isClosed_diagonal.isOpen_compl
  intro Q hQ hQc
  have rect : ∀ z ∈ Q, ∃ K T : Set (E n), K ∈ 𝓝 z.1 ∧ T ∈ 𝓝 z.2 ∧ IsCompact K ∧
      IsCompact T ∧ K ×ˢ T ⊆ X := by
    intro z hz
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hX.mem_nhds (hQ hz))
    obtain ⟨K, hKn, hKA, hKc⟩ := local_compact_nhds hA
    obtain ⟨T, hTn, hTB, hTc⟩ := local_compact_nhds hB
    exact ⟨K, T, hKn, hTn, hKc, hTc, (prod_mono hKA hTB).trans hAB⟩
  choose! K T hKn hTn hKc hTc hrect using rect
  have hlocal (p : Q) : MemLp (patchKernel c G) 2
      (volume.restrict (K p ×ˢ T p) : Measure (Thm21.P n)) := by
    have hpK := mem_of_mem_nhds (hKn p p.2)
    have hpT := mem_of_mem_nhds (hTn p p.2)
    have hKU : K p ⊆ (c.U : Set (E n)) := fun x hx => (hrect p p.2 (show (x, p.1.2) ∈ K p ×ˢ T p from ⟨hx, hpT⟩)).1.1
    have hTU : T p ⊆ (c.U : Set (E n)) := fun x hx => (hrect p p.2 (show (p.1.1, x) ∈ K p ×ˢ T p from ⟨hpK, hx⟩)).1.2
    have hdisj : Disjoint (c.φ '' K p) (c.φ '' T p) := by
      rw [Set.disjoint_left]
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      have he : a = b := by rw [← c.left_inv a (hKU ha), ← c.left_inv b (hTU hb), hab]
      exact (hrect p p.2 (show (a, b) ∈ K p ×ˢ T p from ⟨ha, hb⟩)).2 he
    have hm := hG _ ((image_mono hKU).trans c.image_interior)
      ((hKc p p.2).image_of_continuousOn (c.smooth.continuousOn.mono hKU)) _
      ((hTc p p.2).image_of_continuousOn (c.smooth.continuousOn.mono hTU)) hdisj
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact memLp_patchKernel_rect hμ c (hKc p p.2) (hTc p p.2) hKU hTU hm
  obtain ⟨s, hs⟩ := hQc.elim_nhds_subcover' (fun z _ => K z ×ˢ T z)
    (fun z hz => prod_mem_nhds (hKn z hz) (hTn z hz))
  exact (memLp_biUnion (fun z : Q => K z ×ˢ T z) hlocal s).mono_measure
    (Measure.restrict_mono hs le_rfl)

theorem greenKernel_congr_ae {L : Thm21.Op n} {U : Opens (E n)} {G G' : Thm21.P n → ℂ}
    (h : Thm21.GreenKernel L U G)
    (he : G =ᵐ[volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))] G') :
    Thm21.GreenKernel L U G' := by
  have he' : G =ᵐ[(volume.restrict (U : Set (E n))).prod (volume.restrict (U : Set (E n)))] G' := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hs := Measure.ae_ae_of_ae_prod he'
  have hk (f : E n → ℂ) : Thm21.kernelOp (U : Set (E n)) G f =ᵐ[volume.restrict (U : Set (E n))]
      Thm21.kernelOp (U : Set (E n)) G' f := by
    filter_upwards [hs] with x hx
    exact integral_congr_ae (hx.mono fun y hy => congrArg (· * f y) hy)
  refine ⟨fun K hK hKc => ?_, fun f hf hfc hfs ψ hψ hψc hψs => ?_,
    fun u Du D2u hH huc hus => ?_, fun K hK hKc => ?_⟩
  · obtain ⟨C, hC⟩ := h.bounded K hK hKc
    refine ⟨C, fun f hf hf0 => ?_⟩
    obtain ⟨hi, hb⟩ := hC f hf hf0
    refine ⟨?_, ?_⟩
    · filter_upwards [hi, ae_restrict_of_ae_restrict_of_subset hK hs] with x hix hx
      exact hix.congr (hx.mono fun y hy => congrArg (· * f y) hy)
    · rw [← eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hK (hk f))]
      exact hb
  · refine Eq.trans (integral_congr_ae ?_) (h.right_inv f hf hfc hfs ψ hψ hψc hψs)
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).1 (hk f)] with x hx
    by_cases hxU : x ∈ (U : Set (E n))
    · rw [hx hxU]
    · rw [Thm21.appT_eq_zero_of_not_mem_tsupport L (fun h => hxU (hψs h)), mul_zero, mul_zero]
  · exact (hk _).symm.trans (h.left_inv u Du D2u hH huc hus)
  · exact (h.offDiag_l2 K hK hKc).ae_eq (ae_restrict_of_ae_restrict_of_subset
      (hK.trans inter_subset_left) he)

theorem patchKernel_kernelOp (g : Metric n M) {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) (G : M × M → ℂ) (f : E n → ℂ) (x : E n) :
    Thm21.kernelOp (c.U : Set (E n)) (patchKernel c G) f x =
      ∫ y, G (c.φ x, y) * Fsrc g c f y ∂μ := by
  have hzero : ∀ y ∉ c.φ '' (c.U : Set (E n)), G (c.φ x, y) * Fsrc g c f y = 0 :=
    fun y hy => by rw [Fsrc_of_notMem g c f hy, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_patch n M hμ c]
  refine setIntegral_congr_fun c.U.isOpen.measurableSet fun y hy => ?_
  rw [Fsrc_apply g c f hy]
  have hJ := Complex.ofReal_ne_zero.2 (GP.jg_pos g c hy).ne'
  change G (c.φ x, c.φ y) * f y = _
  field_simp

theorem patchKernel_of_forward {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) (hn : 2 ≤ n)
    (hinj : DirichletInjective g μ A q) {G : M × M → ℂ}
    (hfwd : ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ A q u Du F →
      u =ᵐ[μ] fun x => ∫ y, G (x, y) * F y ∂μ)
    (hsep : ∀ K ⊆ (𝓡∂ n).interior M, IsCompact K → ∀ T : Set M, IsCompact T → Disjoint K T →
      MemLp G 2 ((μ.restrict K).prod (μ.restrict T))) (c : CoordPatch n M) :
    Thm21.GreenKernel (patchOp c g A q) c.U (patchKernel c G) := by
  obtain ⟨_, hsolv, _⟩ := dirichlet_solvable (n := n) (M := M) hμ hA hq hinj
  obtain ⟨G', hG', hRep⟩ := patch_green_exists_current hn hμ hA hq hinj hsolv c
  have he : patchKernel c G =ᵐ[((volume : Measure (Thm21.P n)).restrict
      (((c.U : Set (E n)) ×ˢ (c.U : Set (E n))) ∩ Thm21.offDiag))] G' := by
    refine kernel_ae_unique c.U.isOpen (patchKernel_offDiag_l2 hμ c hsep) hG'.offDiag_l2 ?_
    intro f hf hfc hfs
    have hF := Fsrc_memLp hμ c hf hfc hfs
    obtain ⟨u, Du, hu⟩ := hsolv _ hF
    have e1 := hRep f hf hfc hfs u Du hu
    have e2 := (ae_patch n M hμ c (fun x => u x = ∫ y, G (x, y) * Fsrc g c f y ∂μ)).mp
      (ae_restrict_of_ae (hfwd _ hF u Du hu))
    filter_upwards [e1, e2] with x hx hxx
    rw [patchKernel_kernelOp g hμ c G f x, ← hxx, hx]
  rw [Thm21.GB.restrict_inter_offDiag (by omega)] at he
  exact greenKernel_congr_ae hG' he.symm

end LocalCalderon.Global.G11
