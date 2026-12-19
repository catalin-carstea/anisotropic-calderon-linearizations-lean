module


public import Proof.LocalCalderon.GlobalG11K0Pair
import Proof.LocalCalderon.GlobalG11Readout
import Proof.LocalCalderon.GlobalG11Local
import Proof.LocalCalderon.GlobalG11Adm
import Proof.LocalCalderon.GlobalPatchG3
import Proof.LocalCalderon.GlobalG11K0Rows
import Proof.LocalCalderon.GlobalPatchG3Alg
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.InhomCurry
import Mathlib
 
/-! The coordinate readout and tensor integration start from the draft by the
Leanflow G11 writer (/root/codex_g11). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal ContDiff Manifold
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem memLp_read_rect {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c d : CoordPatch n M) {K T : Set (E n)} (hK : IsCompact K) (hT : IsCompact T)
    (hKU : K ⊆ (c.U : Set (E n))) (hTU : T ⊆ (d.U : Set (E n)))
    {G : M × M → ℂ} (hG : MemLp G 2 ((μ.restrict (c.φ '' K)).prod (μ.restrict (d.φ '' T)))) :
    MemLp (fun z => G (c.φ z.1, d.φ z.2)) 2 ((volume.restrict K).prod (volume.restrict T)) := by
  let ρ := (GP.patchMeasure g c).restrict K
  let σ := (GP.patchMeasure g d).restrict T
  have hr : ρ.map c.φ = μ.restrict (c.φ '' K) := patchMeasure_restrict_map hμ c hK hKU
  have hs : σ.map d.φ = μ.restrict (d.φ '' T) := patchMeasure_restrict_map hμ d hT hTU
  have hφr : AEMeasurable c.φ ρ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  have hφs : AEMeasurable d.φ σ := (GP.aemeasurable_phi g d).mono_measure Measure.restrict_le_self
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  letI : IsFiniteMeasure σ := ⟨by
    have hh : σ.map d.φ univ < ⊤ := by rw [hs]; exact measure_lt_top _ _
    rwa [Measure.map_apply_of_aemeasurable hφs MeasurableSet.univ, preimage_univ] at hh⟩
  rw [← hr, ← hs, Measure.map_prod_map_of_aemeasurable ρ σ hφr hφs] at hG
  have hprod : AEMeasurable (Prod.map c.φ d.φ) (ρ.prod σ) := by fun_prop
  have hL : MemLp (fun z => G (c.φ z.1, d.φ z.2)) 2 (ρ.prod σ) := hG.comp_of_map hprod
  obtain ⟨a, ha, hK'⟩ := restrict_le_smul_patchMeasure g c hK hKU
  obtain ⟨b, hb, hT'⟩ := restrict_le_smul_patchMeasure g d hT hTU
  have hle := Measure.prod_mono hK' hT'
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hle
  exact (hL.smul_measure (ENNReal.mul_ne_top ha hb)).mono_measure hle

theorem integral_Fsrc {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) (u : M → ℂ) (a : E n → ℂ) :
    ∫ x, u x * Fsrc g c a x ∂μ = ∫ x in (c.U : Set (E n)), u (c.φ x) * a x := by
  exact (patchKernel_kernelOp g hμ c (fun z => u z.2) a 0).symm

theorem integral_Fsrc_compact {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (_hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n)))
    (u : M → ℂ) {a : E n → ℂ} (ha : ∀ x ∉ K, a x = 0) :
    ∫ x in c.φ '' K, u x * Fsrc g c a x ∂μ = ∫ x in K, u (c.φ x) * a x := by
  have hzero : ∀ x ∉ c.φ '' K, Fsrc g c a x = 0 := by
    intro x hx
    by_cases hxu : x ∈ c.φ '' (c.U : Set (E n))
    · obtain ⟨z, hz, rfl⟩ := hxu
      rw [Fsrc_apply g c a hz, ha z (fun h => hx (mem_image_of_mem _ h)), zero_div]
    · exact Fsrc_of_notMem g c a hxu
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzero x hx, mul_zero]),
    integral_Fsrc hμ c]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [ha x hx, mul_zero])).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [ha x (fun h => hx (hKU h)), mul_zero])).symm |>.symm

theorem Fsrc_zero_off_image {g : Metric n M} (c : CoordPatch n M) {a : E n → ℂ} {K : Set (E n)}
    (ha : ∀ y ∉ K, a y = 0) : ∀ x ∉ c.φ '' K, Fsrc g c a x = 0 := by
  intro x hx
  by_cases hxu : x ∈ c.φ '' (c.U : Set (E n))
  · obtain ⟨z, hz, rfl⟩ := hxu
    rw [Fsrc_apply g c a hz, ha z (fun h => hx (mem_image_of_mem _ h)), zero_div]
  · exact Fsrc_of_notMem g c a hxu

/-- The two coordinate Jacobians cancel against the two lifted source weights. -/
theorem integral_tensor_Fsrc {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c d : CoordPatch n M) {K T : Set (E n)} (hK : IsCompact K) (hT : IsCompact T)
    (hKU : K ⊆ (c.U : Set (E n))) (hTU : T ⊆ (d.U : Set (E n)))
    {a b : E n → ℂ} (ha0 : ∀ x ∉ K, a x = 0) (hb0 : ∀ y ∉ T, b y = 0)
    (ha : MemLp a 2 volume) (hb : MemLp b 2 volume)
    {H : M × M → ℂ} (hH : MemLp H 2 ((μ.restrict (c.φ '' K)).prod (μ.restrict (d.φ '' T)))) :
    ∫ z, H z * (Fsrc g c a z.1 * Fsrc g d b z.2) ∂(μ.prod μ) =
      ∫ z : E n × E n, H (c.φ z.1, d.φ z.2) * (a z.1 * b z.2) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have ha' : MemLp (Fsrc g c a) 2 μ := Fsrc_memLp hμ c ha
    (HasCompactSupport.intro hK ha0) ((closure_minimal (fun x hx => by
      by_contra hn; exact hx (ha0 x hn)) hK.isClosed).trans hKU)
  have hb' : MemLp (Fsrc g d b) 2 μ := Fsrc_memLp hμ d hb
    (HasCompactSupport.intro hT hb0) ((closure_minimal (fun y hy => by
      by_contra hn; exact hy (hb0 y hn)) hT.isClosed).trans hTU)
  have hI : Integrable (fun z => H z * (Fsrc g c a z.1 * Fsrc g d b z.2))
      ((μ.restrict (c.φ '' K)).prod (μ.restrict (d.φ '' T))) :=
    hH.integrable_mul (memLp_tensor_two (ha'.restrict _) (hb'.restrict _))
  have hJ : Integrable (fun z : E n × E n => H (c.φ z.1, d.φ z.2) * (a z.1 * b z.2))
      ((volume.restrict K).prod (volume.restrict T)) :=
    (memLp_read_rect hμ c d hK hT hKU hTU hH).integrable_mul
    (memLp_tensor_two (ha.restrict K) (hb.restrict T))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (c.φ '' K) ×ˢ (d.φ '' T))]
  · rw [← Measure.prod_restrict, integral_prod _ hI,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K ×ˢ T)]
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hJ]
      calc
        _ = ∫ x in c.φ '' K, (∫ y in T, H (x, d.φ y) * b y) * Fsrc g c a x ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            dsimp only
            rw [← integral_Fsrc_compact hμ d hT hTU (fun y => H (x, y)) hb0,
              ← integral_mul_const]
            exact integral_congr_ae (Eventually.of_forall fun y => by ring)
        _ = _ := by
          rw [integral_Fsrc_compact hμ c hK hKU (fun x => ∫ y in T, H (x, d.φ y) * b y) ha0]
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            dsimp only
            rw [← integral_mul_const]
            exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    · intro z hz
      by_cases hx : z.1 ∈ K
      · simp [hb0 z.2 (fun hy => hz ⟨hx, hy⟩)]
      · simp [ha0 z.1 hx]
  · intro z hz
    by_cases hx : z.1 ∈ c.φ '' K
    · simp [Fsrc_zero_off_image d hb0 z.2 (fun hy => hz ⟨hx, hy⟩)]
    · simp [Fsrc_zero_off_image c ha0 z.1 hx]


theorem patch_appT_eq {g : Metric n M} (c : CoordPatch n M) {A : Form n M}
    (hA : SmoothForm A) (q : M → ℂ) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    {x : E n} (hx : x ∈ (c.U : Set (E n))) :
    (patchOp c g A q).appT ψ x = (patchOp c g (-A) q).app ψ x := by
  have hg : SmoothElliptic (c.U : Set (E n)) (pullMetric g c.φ) :=
    ⟨fun i k => GP.pullMetric_contDiffOn g c i k, fun y hy => GP.pullMetric_posDef g c hy⟩
  exact GP.appT_magOp c.U.isOpen hg (GP.pullForm_contDiffOn c hA) (q ∘ c.φ) hψ hx

theorem patch_smooth_test_lift {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (c : CoordPatch n M) {ψ : E n → ℂ} (hψ : Thm21.Cross.TestFn c.U ψ) :
    MemLp ((patchOp c g A q).appT ψ) 2 volume ∧
    MemLp (Fsrc g c ((patchOp c g A q).appT ψ)) 2 μ ∧
    ∃ D, WeakDirichlet g μ (-A) q (patchExt c ψ) D (Fsrc g c ((patchOp c g A q).appT ψ)) := by
  have hneg : SmoothForm (-A) := fun p i => (hA p i).neg
  have hgood := Thm21.Cross.goodOp_appT (patchOp_admissible hμ c hA hq) c.U.isOpen
  have hL : MemLp ((patchOp c g A q).appT ψ) 2 volume := by
    have hs := hgood.memLp hψ hψ.2.1.measure_lt_top.ne
    have hind := (memLp_indicator_iff_restrict (isClosed_tsupport ψ).measurableSet.nullMeasurableSet).2 hs
    refine hind.ae_eq (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport ψ
    · simp [hx]
    · simp [hx, hgood.zero ψ hψ x hx]
  let L := patchOp c g (-A) q
  let a := L.jet ψ ((tsupport ψ).indicator (fderiv ℝ ψ))
    ((tsupport ψ).indicator (fderiv ℝ (fderiv ℝ ψ)))
  obtain ⟨-, hjet, hzero, -⟩ := Thm21.GK0.jet_trunc (L := L) (patchOp_admissible hμ c hneg hq)
    (Thm21.GK.h2Loc_smooth c.U hψ.1 hψ.2.1) hψ.2.1 hψ.2.2
  obtain ⟨ha, D, hD⟩ := greenConverse (n := n) (M := M) hμ hneg hq c ψ
    (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ)) (Thm21.GK.h2Loc_smooth c.U hψ.1 hψ.2.1)
    hψ.2.1 hψ.2.2
  have he : a =ᵐ[volume.restrict c.U] (patchOp c g A q).appT ψ := by
    filter_upwards [hjet, ae_restrict_mem c.U.isOpen.measurableSet] with x hx hxU
    rw [show a x = L.jet ψ (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ)) x from hx.symm,
      patch_appT_eq c hA q hψ.1 hxU]
    rfl
  have hF := Fsrc_ae_congr hμ c he
  change MemLp (Fsrc g c a) 2 μ at ha
  change WeakDirichlet g μ (-A) q (patchExt c ψ) D (Fsrc g c a) at hD
  exact ⟨hL, MemLp.ae_eq hF ha, D, hD.1, fun v hv hvs => (hD.2 v hv hvs).trans
    (integral_congr_ae (hF.mono fun x hx => congrArg (· * v x) hx))⟩


open LocalCalderon.Thm21 LocalCalderon.Thm21.Cross in
theorem k0_patch_x {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A₁ A₂ : Form n M} {q₁ q₂ : M → ℂ} (h₁ : SmoothForm A₁)
    (hq₁ : MemLp q₁ ⊤ μ) {f : M → ℂ} {O : Set M} (hfO : f =ᵐ[μ.restrict O] 0)
    {K₀ : M × M → ℂ}
    (hK₀ : ∀ K ⊆ O, IsCompact K → MemLp K₀ 2 ((μ.restrict K).prod μ))
    (hp : ∀ α ζ : M → ℂ, MemLp α 2 μ → (∃ K ⊆ O, IsCompact K ∧ ∀ x ∉ K, α x = 0) →
        MemLp ζ 2 μ → ∀ u Du v Dv, WeakDirichlet g μ (-A₁) q₁ u Du α →
          WeakDirichlet g μ A₂ q₂ v Dv ζ →
            ∫ z, K₀ z * (α z.1 * ζ z.2) ∂(μ.prod μ) = ∫ x, f x * u x * v x ∂μ)
    (h₂ : SmoothForm A₂) (hq₂ : MemLp q₂ ⊤ μ) (hi₂ : DirichletInjective g μ A₂ q₂)
    (c d : CoordPatch n M) {V W : Set (E n)}
    (hW : IsOpen W)
    (hVc : IsCompact (closure V)) (hWc : IsCompact (closure W))
    (hVU : closure V ⊆ (c.U : Set (E n))) (hWU : closure W ⊆ (d.U : Set (E n)))
    (hVO : c.φ '' closure V ⊆ O)
    {φ : P n → ℂ} (hφ : TestOn (V ×ˢ W) φ) :
    ∫ p, K₀ (c.φ p.1, d.φ p.2) * inX (patchOp c g A₁ q₁).appT φ p = 0 := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let T := (patchOp c g A₁ q₁).appT
  let H : P n → ℂ := fun p => K₀ (c.φ p.1, d.φ p.2)
  have hKU := hK₀ _ hVO (hVc.image_of_continuousOn (c.smooth.continuousOn.mono hVU))
  have hrect := memLp_read_rect hμ c d hVc hWc hVU hWU
    (hKU.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  have hL : MemLp H 2 (volume.restrict (V ×ˢ W)) := by
    rw [volume_restrict_rect]
    exact hrect.mono_measure (Measure.prod_mono (Measure.restrict_mono subset_closure le_rfl)
      (Measure.restrict_mono subset_closure le_rfl))
  have hTf := goodOp_appT (patchOp_admissible hμ c h₁ hq₁) c.U.isOpen
  have hT := GK.goodOp_mono hTf (subset_closure.trans hVU)
  have hTX := GK.goodX_mono (goodX_appT (patchOp_admissible hμ c h₁ hq₁) c.U.isOpen)
    (subset_closure.trans hVU)
  have hVf : volume V ≠ ⊤ := ne_top_of_le_ne_top hVc.measure_lt_top.ne (measure_mono subset_closure)
  have hWf : volume W ≠ ⊤ := ne_top_of_le_ne_top hWc.measure_lt_top.ne (measure_mono subset_closure)
  rw [integral_inX_eq hTX (prod_mono le_rfl (subset_univ _)) hφ]
  apply prod_of_fibre_x hTX hVf hWf hL _ hφ
  apply ae_fibre_x hT hW hVf hWf hL
  intro ψ χ hψ hχ
  have hψU : TestFn c.U ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans (subset_closure.trans hVU)⟩
  have hχU : tsupport χ ⊆ (d.U : Set (E n)) := hχ.2.2.trans (subset_closure.trans hWU)
  let a := T ψ
  let b := χ
  have ha0 : ∀ x ∉ V, a x = 0 := fun x hx => hT.zero ψ hψ x (fun ht => hx (hψ.2.2 ht))
  have hb0 : ∀ y ∉ W, b y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport (fun ht => hy (hχ.2.2 ht))
  obtain ⟨ha, ha', Du, hu⟩ := patch_smooth_test_lift hμ h₁ hq₁ c hψU
  have hb := GK.memLp_two_cont hχ.1 hχ.2.1
  have hb' := Fsrc_memLp hμ d hb hχ.2.1 hχU
  obtain ⟨_, hsol, _⟩ := dirichlet_solvable (n := n) (M := M) hμ h₂ hq₂ hi₂
  obtain ⟨v, Dv, hv⟩ := hsol (Fsrc g d b) hb'
  have hzero : ∀ x ∉ c.φ '' closure V, patchExt c ψ x = 0 := by
    intro x hx
    by_cases hxU : x ∈ c.φ '' (c.U : Set (E n))
    · obtain ⟨y, hy, rfl⟩ := hxU
      rw [patchExt_apply c ψ hy]
      exact image_eq_zero_of_notMem_tsupport (fun ht => hx (mem_image_of_mem _ (subset_closure (hψ.2.2 ht))))
    · simp [patchExt, indicator_of_notMem hxU]
  have hzero' : ∀ x ∉ O, patchExt c ψ x = 0 := fun x hx => hzero x (fun ht => hx (hVO ht))
  have hp' := hp (Fsrc g c a) (Fsrc g d b) ha'
    ⟨c.φ '' closure V, hVO, hVc.image_of_continuousOn (c.smooth.continuousOn.mono hVU),
      Fsrc_zero_off_image c (fun x hx => ha0 x (fun ht => hx (subset_closure ht)))⟩ hb' _ _ _ _ hu hv
  have hrhs : ∫ x, f x * patchExt c ψ x * v x ∂μ = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O)]
    · apply integral_eq_zero_of_ae
      filter_upwards [hfO] with x hx
      simp [hx]
    · intro x hx
      simp [hzero' x hx]
  have hfull := (integral_tensor_Fsrc hμ c d hVc hWc hVU hWU
    (fun x hx => ha0 x (fun ht => hx (subset_closure ht))) (fun y hy => hb0 y (fun ht => hy (subset_closure ht))) ha hb
    (hKU.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))).symm.trans (hp'.trans hrhs)
  calc
    _ = ∫ p in V ×ˢ W, H p * (a p.1 * b p.2) := by simp only [H, T, a, b, mul_comm (χ _)]
    _ = ∫ p, H p * (a p.1 * b p.2) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      by_cases hx : p.1 ∈ V
      · simp [hb0 p.2 (fun hy => hp ⟨hx, hy⟩)]
      · simp [ha0 p.1 hx]
    _ = 0 := hfull


theorem ae_read_compact {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n)))
    {P : M → Prop} (h : ∀ᵐ x ∂μ.restrict (c.φ '' K), P x) :
    ∀ᵐ x ∂(volume.restrict K), P (c.φ x) := by
  let ρ := (GP.patchMeasure g c).restrict K
  have hm : AEMeasurable c.φ ρ := (GP.aemeasurable_phi g c).mono_measure Measure.restrict_le_self
  rw [← patchMeasure_restrict_map hμ c hK hKU] at h
  have hf := ae_of_ae_map hm h
  obtain ⟨C, _, hC⟩ := restrict_le_smul_patchMeasure g c hK hKU
  exact hf.filter_mono (ae_mono hC |>.trans (Measure.ae_smul_measure_le C))

open LocalCalderon.Thm21 LocalCalderon.Thm21.Cross in
theorem k0_patch_y {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} {q : M → ℂ} (hA : SmoothForm A) (hq : MemLp q ⊤ μ)
    (hsol : ∀ F, MemLp F 2 μ → ∃ u Du, WeakDirichlet g μ (-A) q u Du F)
    {R : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hR : ∀ F (hF : MemLp F 2 μ) u Du, WeakDirichlet g μ (-A) q u Du F →
      (R (hF.toLp F) : M → ℂ) =ᵐ[μ] u)
    {S K₀ : M × M → ℂ} {O : Set M}
    (hsrc : ∀ K ⊆ O, IsCompact K → MemLp S 2 ((μ.restrict K).prod μ))
    (hK₀ : ∀ K ⊆ O, IsCompact K → MemLp K₀ 2 ((μ.restrict K).prod μ))
    (hrow : ∀ᵐ x ∂μ.restrict O, (fun y => K₀ (x, y)) =ᵐ[μ] R (inhomCurryLp 2 μ S x))
    (c d : CoordPatch n M) {V W : Set (E n)}
    (hVc : IsCompact (closure V)) (hWc : IsCompact (closure W))
    (hVU : closure V ⊆ (c.U : Set (E n))) (hWU : closure W ⊆ (d.U : Set (E n)))
    (hVO : c.φ '' closure V ⊆ O)
    {φ : P n → ℂ} (hφ : TestOn (V ×ˢ W) φ) :
    ∫ p, K₀ (c.φ p.1, d.φ p.2) * inY (patchOp d g A q).app φ p =
      ∫ p : P n, ((Jg (pullMetric g d.φ) p.2 : ℝ) : ℂ) * S (c.φ p.1, d.φ p.2) * φ p := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let L := patchOp d g A q
  let H : P n → ℂ := fun p => K₀ (c.φ p.1, d.φ p.2)
  let B : P n → ℂ := fun p => S (c.φ p.1, d.φ p.2)
  let j : E n → ℂ := fun y => (Jg (pullMetric g d.φ) y : ℂ)
  let ρ := volume.restrict (closure V)
  let σ := volume.restrict (closure W)
  letI : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hVc.measure_lt_top.ne
  letI : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hWc.measure_lt_top.ne
  have hcV := hVc.image_of_continuousOn (c.smooth.continuousOn.mono hVU)
  have hSrc := hsrc _ hVO hcV
  have hH : MemLp H 2 (ρ.prod σ) := memLp_read_rect hμ c d hVc hWc hVU hWU
    ((hK₀ _ hVO hcV).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  have hB : MemLp B 2 (ρ.prod σ) := memLp_read_rect hμ c d hVc hWc hVU hWU
    (hSrc.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  have hgood := goodY_app (patchOp_admissible hμ d hA hq) d.U.isOpen
  have hφU : tsupport φ ⊆ univ ×ˢ (d.U : Set (E n)) :=
    hφ.2.2.trans (prod_mono (subset_univ _) (subset_closure.trans hWU))
  obtain ⟨hym, hyb, hy0⟩ := hgood φ hφ.1 hφ.2.1 hφU
  have hprod : (volume : Measure (P n)).restrict (closure V ×ˢ closure W) = ρ.prod σ :=
    volume_restrict_rect _ _
  letI : IsFiniteMeasure ((volume : Measure (P n)).restrict (closure V ×ˢ closure W)) :=
    hprod ▸ inferInstanceAs (IsFiniteMeasure (ρ.prod σ))
  have hleft : Integrable (fun p => H p * inY L.app φ p) (ρ.prod σ) := by
    rw [← hprod]
    exact integrable_mul_bdd (by simpa only [hprod] using hH) hym.restrict (ae_restrict_of_ae hyb.choose_spec)
  have hg : SmoothElliptic (d.U : Set (E n)) (pullMetric g d.φ) :=
    ⟨fun i k => GP.pullMetric_contDiffOn g d i k, fun y hy => GP.pullMetric_posDef g d hy⟩
  have hj : ContinuousOn j (closure W) :=
    (Complex.continuous_ofReal.comp_continuousOn (contDiffOn_Jg hg).continuousOn).mono hWU
  obtain ⟨C, hC⟩ := hWc.exists_bound_of_continuousOn hj
  obtain ⟨D, hD⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hjφ : MemLp (fun p : P n => j p.2 * φ p) ⊤ (ρ.prod σ) := by
    have hm : AEStronglyMeasurable φ (ρ.prod σ) := hφ.1.continuous.aestronglyMeasurable
    apply memLp_top_of_bound ((hj.aestronglyMeasurable hWc.measurableSet).comp_snd.mul hm) (C * D) ?_
    · have hw := ae_restrict_mem (μ := volume) hWc.measurableSet
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw] with p hp
      exact (norm_mul_le _ _).trans (mul_le_mul (hC _ hp) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC _ hp)))
  have hright : Integrable (fun p => j p.2 * B p * φ p) (ρ.prod σ) := by
    refine (hB.integrable_mul ((hjφ.mono_exponent le_top) : MemLp _ 2 (ρ.prod σ))).congr ?_
    exact Eventually.of_forall fun p => by change B p * (j p.2 * φ p) = j p.2 * B p * φ p; ring
  have hzl : ∀ p ∉ closure V ×ˢ closure W, H p * inY L.app φ p = 0 := by
    intro p hp
    rw [hy0 p (fun ht => hp (prod_mono subset_closure subset_closure (hφ.2.2 ht))), mul_zero]
  have hzr : ∀ p ∉ closure V ×ˢ closure W, j p.2 * B p * φ p = 0 := by
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun ht =>
      hp (prod_mono subset_closure subset_closure (hφ.2.2 ht))), mul_zero]
  change ∫ p, H p * inY L.app φ p = ∫ p, j p.2 * B p * φ p
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzl,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzr]
  · change ∫ p in closure V ×ˢ closure W, H p * inY L.app φ p =
      ∫ p in closure V ×ˢ closure W, j p.2 * B p * φ p
    rw [hprod, integral_prod _ hleft, integral_prod _ hright]
    apply integral_congr_ae
    have hgoodrow := ae_read_compact hμ c hVc hVU
      ((ae_restrict_of_ae_restrict_of_subset hVO hrow).and hSrc.ae_memLp_prod_right)
    filter_upwards [hgoodrow] with x hx
    let F : M → ℂ := fun y => S (c.φ x, y)
    obtain ⟨u, Du, hu⟩ := hsol F hx.2
    have hr := hx.1
    rw [inhomCurryLp_of_memLp (x := c.φ x) hx.2] at hr
    have heq : (fun y => K₀ (c.φ x, y)) =ᵐ[μ] u := hr.trans (hR F hx.2 u Du hu)
    have heq' := ae_read_compact hμ d hWc hWU (ae_restrict_of_ae heq)
    have hψ := testFn_slice_y hφ x
    have hψU := hψ.2.2.trans (subset_closure.trans hWU)
    have hweak := (veryWeakSol_patch (n := n) (M := M) hμ (fun p i => (hA p i).neg) hq
      (weakEqOn_univ hu) d (subset_univ _)).2 _ hψ.1 hψ.2.1 hψU
    have ht : ∀ y ∈ closure W, (patchOp d g (-A) q).appT (fun y => φ (x, y)) y =
        L.app (fun y => φ (x, y)) y := by
      intro y hy
      simpa only [neg_neg] using patch_appT_eq d (A := -A) (fun p i => (hA p i).neg)
        q hψ.1 (hWU hy)
    have hz₁ : ∀ y ∉ closure W, u (d.φ y) * (patchOp d g (-A) q).appT (fun y => φ (x, y)) y = 0 := by
      intro y hy
      rw [LocalCalderon.Global.Thm21.appT_eq_zero_of_not_mem_tsupport _
        (fun hs => hy (subset_closure (hψ.2.2 hs))), mul_zero]
    have hz₂ : ∀ y ∉ closure W, j y * F (d.φ y) * φ (x, y) = 0 := by
      intro y hy
      simp [image_eq_zero_of_notMem_tsupport (f := fun y => φ (x, y))
        (fun hs => hy (subset_closure (hψ.2.2 hs)))]
    change (∫ y, u (d.φ y) * (patchOp d g (-A) q).appT (fun y => φ (x, y)) y) =
      ∫ y, j y * F (d.φ y) * φ (x, y) at hweak
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz₁,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hz₂] at hweak
    refine (integral_congr_ae ?_).trans hweak
    filter_upwards [heq', ae_restrict_mem hWc.measurableSet] with y hy hyW
    change K₀ (c.φ x, d.φ y) * L.app (fun y => φ (x, y)) y =
      u (d.φ y) * (patchOp d g (-A) q).appT (fun y => φ (x, y)) y
    rw [ht y hyW]
    exact congrArg (· * L.app (fun y => φ (x, y)) y) hy

end LocalCalderon.Global.G11
