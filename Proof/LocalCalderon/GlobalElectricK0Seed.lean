module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalG11K0Patch
import Proof.LocalCalderon.GlobalPatchVolume
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalPatchG3Ibp
import Proof.LocalCalderon.GlobalG11Patch
import Proof.LocalCalderon.Thm21CrossFibre
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.ElectricK0

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

private theorem patchMeasure_ac (g : Metric n M) (c : CoordPatch n M) :
    GP.patchMeasure g c ≪ volume.restrict (c.U : Set (E n)) :=
  fun _ hs => (GP.patchMeasure_eq_zero_iff g c _).2
    (by rwa [Measure.restrict_apply' c.U.isOpen.measurableSet] at hs)

private theorem ac_patchMeasure (g : Metric n M) (c : CoordPatch n M) :
    volume.restrict (c.U : Set (E n)) ≪ GP.patchMeasure g c :=
  fun _ hs => by
    rw [Measure.restrict_apply' c.U.isOpen.measurableSet]
    exact (GP.patchMeasure_eq_zero_iff g c _).1 hs

/-- Product coordinate transport for arbitrary a.e. predicates, including ones defined
using a chosen representative of a kernel. -/
theorem ae_patch_prod {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c d : CoordPatch n M) (P : M × M → Prop) :
    (∀ᵐ z ∂(μ.prod μ).restrict ((c.φ '' (c.U : Set (E n))) ×ˢ (d.φ '' (d.U : Set (E n)))), P z) ↔
      ∀ᵐ z ∂(volume.restrict ((c.U : Set (E n)) ×ˢ (d.U : Set (E n)))), P (c.φ z.1, d.φ z.2) := by
  let r := GP.patchMeasure g c
  let s := GP.patchMeasure g d
  let F := Prod.map c.φ d.φ
  have hc := GP.aemeasurable_phi g c
  have hd := GP.aemeasurable_phi g d
  have hr := GP.restrict_eq_map hμ c
  have hs := GP.restrict_eq_map hμ d
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : IsFiniteMeasure r := ⟨by
    have hh : r.map c.φ univ < ⊤ := hr ▸ measure_lt_top _ _
    rwa [Measure.map_apply_of_aemeasurable hc MeasurableSet.univ, preimage_univ] at hh⟩
  letI : IsFiniteMeasure s := ⟨by
    have hh : s.map d.φ univ < ⊤ := hs ▸ measure_lt_top _ _
    rwa [Measure.map_apply_of_aemeasurable hd MeasurableSet.univ, preimage_univ] at hh⟩
  have hF : AEMeasurable F (r.prod s) := by
    dsimp [F]
    fun_prop
  rw [← Measure.prod_restrict, hr, hs, Measure.map_prod_map_of_aemeasurable r s hc hd,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  constructor
  · intro h
    exact (ae_of_ae_map hF h).filter_mono (((ac_patchMeasure g c).prod (ac_patchMeasure g d)).ae_le)
  · intro h
    have h' := h.filter_mono (((patchMeasure_ac g c).prod (patchMeasure_ac g d)).ae_le)
    let G := Prod.map c.ψ d.ψ
    have hGc : AEMeasurable c.ψ (μ.restrict (c.φ '' (c.U : Set (E n)))) :=
      c.inv_smooth.continuousOn.aemeasurable c.isOpen_image.measurableSet
    have hGd : AEMeasurable d.ψ (μ.restrict (d.φ '' (d.U : Set (E n)))) :=
      d.inv_smooth.continuousOn.aemeasurable d.isOpen_image.measurableSet
    have hG : AEMeasurable G ((r.prod s).map F) := by
      rw [← Measure.map_prod_map_of_aemeasurable r s hc hd, ← hr, ← hs]
      dsimp [G]
      fun_prop
    have hcoord : ∀ᵐ z ∂r.prod s, z ∈ (c.U : Set (E n)) ×ˢ (d.U : Set (E n)) :=
      ((patchMeasure_ac g c).prod (patchMeasure_ac g d)).ae_le (by
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (c.U.isOpen.measurableSet.prod d.U.isOpen.measurableSet))
    have hGF : G ∘ F =ᵐ[r.prod s] id :=
      hcoord.mono fun z hz => Prod.ext (c.left_inv z.1 hz.1) (d.left_inv z.2 hz.2)
    have hmap : ((r.prod s).map F).map G = r.prod s := by
      rw [AEMeasurable.map_map_of_aemeasurable hG hF, Measure.map_congr hGF, Measure.map_id]
    have hp : ∀ᵐ z ∂((r.prod s).map F).map G, P (F z) := by rw [hmap]; exact h'
    have hi : ∀ᵐ z ∂(r.prod s).map F, F (G z) = z := by
      rw [← Measure.map_prod_map_of_aemeasurable r s hc hd, ← hr, ← hs, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (c.isOpen_image.measurableSet.prod d.isOpen_image.measurableSet)] with z hz
      obtain ⟨x, hx, hxe⟩ := hz.1
      obtain ⟨y, hy, hye⟩ := hz.2
      exact Prod.ext (by change c.φ (c.ψ z.1) = z.1; rw [← hxe, c.left_inv x hx])
        (by change d.φ (d.ψ z.2) = z.2; rw [← hye, d.left_inv y hy])
    filter_upwards [ae_of_ae_map hG hp, hi] with z hP hz
    exact hz ▸ hP


open LocalCalderon.Thm21 LocalCalderon.Thm21.Cross in
private theorem tensor_zero {V : Set (E n)} (hV : IsOpen V) (hfin : volume V ≠ ⊤)
    {F : P n → ℂ} (hF : MemLp F 2 (volume.restrict (V ×ˢ V)))
    (hpair : ∀ a b, TestFn V a → TestFn V b → ∫ p in V ×ˢ V, F p * (a p.1 * b p.2) = 0) :
    F =ᵐ[volume.restrict (V ×ˢ V)] 0 := by
  have hgood : GoodOp (fun (f : E n → ℂ) => f) V :=
    ⟨fun _ _ _ => rfl, fun _ hf => hf.1.continuous.aestronglyMeasurable,
      fun f hf => let ⟨C, hC⟩ := hf.1.continuous.bounded_above_of_compact_support hf.2.1
        ⟨C, ae_of_all _ hC⟩, fun _ _ _ hx => image_eq_zero_of_notMem_tsupport hx⟩
  letI : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hfin
  have hslice : ∀ᵐ x ∂volume.restrict V, ∀ᵐ y ∂volume.restrict V, F (x,y) = 0 := by
    filter_upwards [ae_fibre_y hgood hV hfin hfin hF hpair] with x hx
    refine (ae_restrict_iff' hV.measurableSet).2
      (hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((show IntegrableOn (fun y => F (x,y)) V volume from hx.1.integrable (by norm_num))).locallyIntegrableOn fun a ha hac haV => ?_)
    have he := hx.2 _ (testFn_ofReal ha hac haV).1 (testFn_ofReal ha hac haV).2.1
      (testFn_ofReal ha hac haV).2.2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)]
    · simpa only [Complex.real_smul, mul_comm] using he
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport (fun h => hy (haV h))]
  rw [volume_restrict_rect] at hF ⊢
  let H := hF.aestronglyMeasurable.mk F
  have hFH : F =ᵐ[(volume.restrict V).prod (volume.restrict V)] H :=
    hF.aestronglyMeasurable.ae_eq_mk
  apply hFH.trans
  refine (Measure.ae_prod_iff_ae_ae (p := fun p => H p = 0)
    (hF.aestronglyMeasurable.stronglyMeasurable_mk.measurableSet_eq_fun stronglyMeasurable_const)).2 ?_
  filter_upwards [hslice, Measure.ae_ae_of_ae_prod hFH] with x hx he
  filter_upwards [hx, he] with y hy hey
  exact hey.symm.trans hy

private theorem smooth_Fsrc (g : Metric n M) (c : CoordPatch n M) {a : E n → ℂ}
    (ha : Thm21.Cross.TestFn (c.U : Set (E n)) a) :
    ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ (G11.Fsrc g c a) ∧
      tsupport (G11.Fsrc g c a) ⊆ c.φ '' tsupport a := by
  let j := fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ)
  have hg : SmoothElliptic (c.U : Set (E n)) (pullMetric g c.φ) :=
    ⟨fun i k => GP.pullMetric_contDiffOn g c i k, fun y hy => GP.pullMetric_posDef g c hy⟩
  have hj : ContDiffOn ℝ ∞ (fun y => a y / j y) (c.U : Set (E n)) := by
    have hr := (Thm21.contDiffOn_Jg hg).inv fun y hy => (GP.jg_pos g c hy).ne'
    have hi : ContDiffOn ℝ ∞ (fun y => ((Thm21.Jg (pullMetric g c.φ) y)⁻¹ : ℝ) |> Complex.ofReal)
        (c.U : Set (E n)) := Complex.ofRealCLM.contDiff.comp_contDiffOn hr
    simpa only [j, Complex.ofReal_inv, div_eq_mul_inv] using ha.1.contDiffOn.mul hi
  let ψ := (c.U : Set (E n)).indicator (fun y => a y / j y)
  have hψ0 : ∀ y ∉ tsupport a, a y / j y = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_div]
  obtain ⟨hs, hc, ht⟩ := GP.contDiff_indicator c.U.isOpen ha.2.1.isCompact ha.2.2
    hj hψ0
  have he : G11.Fsrc g c a = GP.testFn c ψ := by
    funext x
    by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [G11.Fsrc_apply g c a hy, GP.testFn_apply c ψ hy]
      simp [ψ, j, hy]
    · rw [G11.Fsrc_of_notMem g c a hx, GP.testFn, indicator_of_notMem hx]
  rw [he]
  exact ⟨GP.contMDiff_testFn c hs hc (ht.trans ha.2.2),
    (GP.tsupport_testFn c hc (ht.trans ha.2.2)).trans (image_mono ht)⟩

/-- The seed pairings force the kernel to vanish on an open product in the cap. -/
theorem seed_open {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {O S : Set M} (hOi : O ⊆ (𝓡∂ n).interior M)
    (hS : IsOpen S) (hne : S.Nonempty) (hSO : S ⊆ O) {K₀ : M × M → ℂ}
    (hL2 : ∀ K ⊆ O, IsCompact K → MemLp K₀ 2 ((μ.restrict K).prod μ))
    (hS0 : ∀ α ζ : M → ℂ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ α → tsupport α ⊆ S →
      ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ ζ → tsupport ζ ⊆ S →
        ∫ z, K₀ z * (α z.1 * ζ z.2) ∂(μ.prod μ) = 0) :
    ∃ T : Set (M × M), IsOpen T ∧ T.Nonempty ∧ T ⊆ O ×ˢ O ∧
      K₀ =ᵐ[(μ.prod μ).restrict T] 0 := by
  obtain ⟨x, hx⟩ := hne
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨c, hc0, -, hcS⟩ := GP.exists_patch (hOi (hSO hx)) hS hx
  obtain ⟨R, hR, hRU⟩ := _root_.Metric.isOpen_iff.1 c.U.isOpen 0 c.zero_mem
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hrc : _root_.Metric.closedBall (0 : E n) r ⊆ (c.U : Set (E n)) :=
    (_root_.Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
  let V := _root_.Metric.ball (0 : E n) r
  let B := _root_.Metric.closedBall (0 : E n) r
  have hV : IsOpen V := _root_.Metric.isOpen_ball
  have hVB : V ⊆ B := _root_.Metric.ball_subset_closedBall
  have hVU : V ⊆ (c.U : Set (E n)) := hVB.trans hrc
  have hB : IsCompact B := isCompact_closedBall _ _
  have hfin : volume V ≠ ⊤ := ((measure_mono hVB).trans_lt hB.measure_lt_top).ne
  have hL (K L : Set (E n)) (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n))) :
      MemLp K₀ 2 ((μ.restrict (c.φ '' K)).prod (μ.restrict (c.φ '' L))) :=
    (hL2 _ ((image_mono hKU).trans (hcS.trans hSO))
      (hK.image_of_continuousOn (c.smooth.continuousOn.mono hKU))).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let F : Thm21.P n → ℂ := fun p => K₀ (c.φ p.1, c.φ p.2)
  have hFB := G11.memLp_read_rect hμ c c hB hB hrc hrc (hL B B hB hrc)
  have hFV : MemLp F 2 (volume.restrict (V ×ˢ V)) := by
    rw [Thm21.Cross.volume_restrict_rect]
    exact hFB.mono_measure (Measure.prod_mono
      (Measure.restrict_mono hVB le_rfl) (Measure.restrict_mono hVB le_rfl))
  have hF0 := tensor_zero hV hfin hFV (by
    intro a b ha hb
    have haq : Thm21.Cross.TestFn (c.U : Set (E n)) a := ⟨ha.1, ha.2.1, ha.2.2.trans hVU⟩
    have hbq : Thm21.Cross.TestFn (c.U : Set (E n)) b := ⟨hb.1, hb.2.1, hb.2.2.trans hVU⟩
    obtain ⟨has, haS⟩ := smooth_Fsrc g c haq
    obtain ⟨hbs, hbS⟩ := smooth_Fsrc g c hbq
    have h0 := hS0 _ _ has (haS.trans ((image_mono haq.2.2).trans hcS))
      hbs (hbS.trans ((image_mono hbq.2.2).trans hcS))
    have haL : MemLp a 2 volume := ha.1.continuous.memLp_of_hasCompactSupport ha.2.1 (p := (2 : ℝ≥0∞))
    have hbL : MemLp b 2 volume := hb.1.continuous.memLp_of_hasCompactSupport hb.2.1 (p := (2 : ℝ≥0∞))
    rw [G11.integral_tensor_Fsrc hμ c c ha.2.1.isCompact hb.2.1.isCompact
      haq.2.2 hbq.2.2 (fun _ => image_eq_zero_of_notMem_tsupport)
      (fun _ => image_eq_zero_of_notMem_tsupport) haL hbL
      (hL (tsupport a) (tsupport b) ha.2.1.isCompact haq.2.2)] at h0
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact h0
    · intro p hp
      by_cases hpa : p.1 ∈ V
      · simp [image_eq_zero_of_notMem_tsupport (fun hy => hp ⟨hpa, hb.2.2 hy⟩)]
      · simp [image_eq_zero_of_notMem_tsupport (fun hy => hpa (ha.2.2 hy))])
  let W := c.φ '' V
  let U := c.φ '' (c.U : Set (E n))
  have hW : IsOpen W := by
    have he : W = U ∩ c.ψ ⁻¹' V := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hVU hy, rfl⟩, by simpa [c.left_inv y (hVU hy)] using hy⟩
      · rintro ⟨⟨y, hy, rfl⟩, h⟩
        exact ⟨y, by simpa [c.left_inv y hy] using h, rfl⟩
    rw [he]
    exact c.inv_smooth.continuousOn.isOpen_inter_preimage c.isOpen_image hV
  refine ⟨W ×ˢ W, hW.prod hW, ⟨(x,x), ⟨0, _root_.Metric.mem_ball_self hr, hc0⟩,
    ⟨0, _root_.Metric.mem_ball_self hr, hc0⟩⟩, prod_mono ((image_mono hVU).trans (hcS.trans hSO))
    ((image_mono hVU).trans (hcS.trans hSO)), ?_⟩
  have hz : ∀ᵐ p ∂volume.restrict ((c.U : Set (E n)) ×ˢ (c.U : Set (E n))),
      (c.φ p.1, c.φ p.2) ∈ W ×ˢ W → F p = 0 := by
    filter_upwards [ae_restrict_of_ae (ae_imp_of_ae_restrict hF0),
      ae_restrict_mem (c.U.isOpen.measurableSet.prod c.U.isOpen.measurableSet)] with p hp hpU hpW
    obtain ⟨y, hy, hye⟩ := hpW.1
    obtain ⟨z, hz, hze⟩ := hpW.2
    have hxy := congrArg c.ψ hye
    have hxz := congrArg c.ψ hze
    rw [c.left_inv y (hVU hy), c.left_inv p.1 hpU.1] at hxy
    rw [c.left_inv z (hVU hz), c.left_inv p.2 hpU.2] at hxz
    exact hp ⟨hxy ▸ hy, hxz ▸ hz⟩
  have hr0 := (ae_patch_prod hμ c c fun p => p ∈ W ×ˢ W → K₀ p = 0).2 hz
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono (image_mono hVU) (image_mono hVU)) hr0,
    ae_restrict_mem (hW.measurableSet.prod hW.measurableSet)] with p hp hmem
  exact hp hmem

end LocalCalderon.Global.ElectricK0
