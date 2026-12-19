module

public import Proof.LocalCalderon.GlobalG11Trace
public import Proof.LocalCalderon.GlobalG11JetIBP
public import Proof.LocalCalderon.GlobalPatchG3Test
import Proof.LocalCalderon.GlobalPatchG3Green
import Proof.LocalCalderon.GlobalPatchG3
import Proof.LocalCalderon.GlobalPatchG3IbpMag
import Proof.LocalCalderon.GreenB0

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem exists_patch_test (c : CoordPatch n M) (v : M → ℂ) (hv : ContMDiff J Cc ∞ v)
    {K : Set (E n)} (hK : IsCompact K) (hs : K ⊆ (c.U : Set (E n))) :
    ∃ ψ : E n → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ (c.U : Set (E n)) ∧
      ∀ y ∈ K, GP.testFn c ψ =ᶠ[𝓝 (c.φ y)] v := by
  obtain ⟨χ, hχ, -, hχ1, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one c.U.isOpen hs
  let t := fun y => (χ y : ℂ) * v (c.φ y)
  have ht := (Complex.ofRealCLM.contDiff.comp hχ).contDiffOn.mul
    (contMDiffOn_iff_contDiffOn.mp (hv.comp_contMDiffOn c.smooth))
  obtain ⟨hst, hsc, hss⟩ := GP.contDiff_indicator c.U.isOpen hχc hχU ht fun y hy => by
    simp [t, image_eq_zero_of_notMem_tsupport hy]
  let ψ := (c.U : Set (E n)).indicator t
  refine ⟨ψ, hst, hsc, hss.trans hχU, fun y hy => ?_⟩
  have hyU := hs hy
  have hyI : c.φ y ∈ c.φ '' (c.U : Set (E n)) := ⟨y, hyU, rfl⟩
  have hcont : ContinuousAt c.ψ (c.φ y) :=
    (c.inv_smooth.contMDiffAt (c.isOpen_image.mem_nhds hyI)).continuousAt
  have hχy : χ =ᶠ[𝓝 y] 1 := hχ1 y hy
  have hχz : ∀ᶠ z in 𝓝 (c.φ y), χ (c.ψ z) = 1 := by
    have hmap := hcont
    rw [ContinuousAt, c.left_inv y hyU] at hmap
    exact hmap.eventually hχy
  filter_upwards [c.isOpen_image.mem_nhds hyI, hχz] with x hxI hxχ
  obtain ⟨z, hz, rfl⟩ := hxI
  rw [GP.testFn_apply c ψ hz, show ψ z = t z from indicator_of_mem hz t]
  rw [c.left_inv z hz] at hxχ
  simp [t, hxχ]

theorem greenConverse : greenConverseStmt n M := by
  intro g μ hμ A hA q hq c u Du D2u hH hc hs
  let D := (tsupport u).indicator Du
  let D₂ := (tsupport u).indicator D2u
  let L := patchOp c g A q
  let f := L.jet u D D₂
  let F := Fsrc g c f
  let w := patchExt c u
  let Dw := patchForm c D
  have hL := patchOp_admissible hμ c hA hq
  obtain ⟨hH', -, hf0', -⟩ := Thm21.GK0.jet_trunc hL hH hc hs
  have hf0 : ∀ y ∉ tsupport u, f y = 0 := hf0'
  have hD0 : ∀ y ∉ tsupport u, D y = 0 := fun y hy => indicator_of_notMem hy Du
  refine ⟨compact_jet_memLp hμ hA hq c hH hc hs, Dw,
    patchExt_h1Zero c hH'.1 hc hs hD0, fun v hv _ => ?_⟩
  obtain ⟨ψ, hψ, hψc, hψU, hψv⟩ := exists_patch_test c v hv hc hs
  let v' := GP.testFn c ψ
  have hw0 : ∀ x ∉ c.φ '' tsupport u, w x = 0 := fun _ hx => GP.testFn_eq_zero c u hx
  have hDw0 : ∀ x ∉ c.φ '' tsupport u, Dw x = 0 := fun _ hx =>
    patchForm_indicator_eq_zero c Du _ hx
  have hF0 : ∀ x ∉ c.φ '' tsupport u, F x = 0 := by
    intro x hx
    by_cases hxU : x ∈ c.φ '' (c.U : Set (E n))
    · obtain ⟨y, hy, rfl⟩ := hxU
      rw [show F (c.φ y) = Fsrc g c f (c.φ y) from rfl, Fsrc_apply g c f hy,
        hf0 y (fun hyT => hx ⟨y, hyT, rfl⟩), zero_div]
    · exact Fsrc_of_notMem g c f hxU
  have hcut : greenPair g μ A q w Dw v = greenPair g μ A q w Dw v' := by
    rw [GP.greenPair_eq, GP.greenPair_eq]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ c.φ '' tsupport u
    · obtain ⟨y, hy, rfl⟩ := hx
      have he := hψv y hy
      simp only [v', GP.greenIntegrand, he.eq_of_nhds, he.mfderiv_eq (I := J) (I' := Cc)]
      rfl
    · simp [GP.greenIntegrand, hw0 x hx, hDw0 x hx]
  have hcutF : ∫ x, F x * v x ∂μ = ∫ x, F x * v' x ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ c.φ '' tsupport u
    · obtain ⟨y, hy, rfl⟩ := hx
      simp only [v', (hψv y hy).eq_of_nhds]
    · simp [hF0 x hx]
  rw [hcut, hcutF]
  have hfR : ∫ x, F x * v' x ∂μ = ∫ y, f y * ψ y := by
    have hg0 : ∀ x ∉ c.φ '' (c.U : Set (E n)), F x * v' x = 0 :=
      fun x hx => by rw [hF0 x (fun h => hx (image_mono hs h)), zero_mul]
    have hfU0 : ∀ y ∉ (c.U : Set (E n)), f y * ψ y = 0 := fun y hy => by
      rw [hf0 y (fun h => hy (hs h)), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0,
      integral_patch n M hμ c (fun x => F x * v' x),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hfU0]
    refine setIntegral_congr_fun c.U.isOpen.measurableSet fun y hy => ?_
    change _ * (Fsrc g c f (c.φ y) * GP.testFn c ψ (c.φ y)) = _
    rw [Fsrc_apply g c f hy, GP.testFn_apply c ψ hy]
    have hJ := Complex.ofReal_ne_zero.2 (GP.jg_pos g c hy).ne'
    field_simp
  let d := fun k y => D y (axis k)
  let expr := fun y => (∑ j, ∑ k, ((Thm21.Dg (pullMetric g c.φ) y j k : ℝ) : ℂ) *
      (d j y + Complex.I * pullForm A c.φ y j * u y) *
      (fderiv ℝ ψ y (axis k) - Complex.I * pullForm A c.φ y k * ψ y)) +
    (Thm21.Jg (pullMetric g c.φ) y : ℂ) * (q ∘ c.φ) y * u y * ψ y
  have hgL : greenPair g μ A q w Dw v' = ∫ y, expr y := by
    have hg0 : ∀ x ∉ c.φ '' (c.U : Set (E n)), GP.greenIntegrand g A q w Dw v' x = 0 := by
      intro x hx
      have hx' : x ∉ c.φ '' tsupport u := fun h => hx (image_mono hs h)
      simp [GP.greenIntegrand, hw0 x hx', hDw0 x hx']
    have he0 : ∀ y ∉ (c.U : Set (E n)), expr y = 0 := by
      intro y hy
      have h := fun h => hy (hs h)
      simp [expr, d, hD0 y h, image_eq_zero_of_notMem_tsupport h]
    rw [GP.greenPair_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hg0,
      integral_patch n M hμ c (GP.greenIntegrand g A q w Dw v'),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero he0]
    refine setIntegral_congr_fun c.U.isOpen.measurableSet fun y hy => ?_
    rw [show v' = GP.testFn c ψ from rfl, GP.greenIntegrand_patch g c A q w Dw hψ hψc hψU hy]
    have hDpull : ∀ j : Fin n, Dw (c.φ y) (mfderiv Ie J c.φ y (axis j)) = d j y :=
      fun j => patchForm_pull c D hy (axis j)
    simp only [show w (c.φ y) = patchExt c u (c.φ y) from rfl, patchExt_apply c u hy,
      hDpull, expr, Function.comp_apply]
  have hAc : ∀ i, ContDiffOn ℝ ∞ (fun x => pullForm A c.φ x i) (c.U : Set (E n)) :=
    fun i => GP.pullForm_contDiffOn c hA i
  have hg : SmoothElliptic (c.U : Set (E n)) (pullMetric g c.φ) :=
    ⟨fun i k => GP.pullMetric_contDiffOn g c i k, fun y hy => GP.pullMetric_posDef g c hy⟩
  have hd : ∀ k, TauCeti.HasWeakLineDerivOn volume c.U u (d k) (axis k) :=
    fun k => hH'.1.2.2.hasWeakLineDerivOn (axis k)
  have eq := GP.ibp_magOp c.U hg hAc (q := q ∘ c.φ) (w := u) hd
    (hd 0).locallyIntegrableOn (local_integrable_mul_of_top hH'.1.1 (GP.lInfLoc hμ c hq))
    hψ hψc hψU
  rw [hgL, hfR]
  exact eq.symm.trans (ibp_jet_appT hL hH' hψ hψc hψU)

theorem patch_green_exists_current (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q)
    (hsolv : ∀ F : M → ℂ, MemLp F 2 μ → ∃ u Du, WeakDirichlet g μ A q u Du F)
    (c : CoordPatch n M) :
    ∃ G : Thm21.P n → ℂ, Thm21.GreenKernel (patchOp c g A q) c.U G ∧
      ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f →
        tsupport f ⊆ (c.U : Set (E n)) → ∀ u Du, WeakDirichlet g μ A q u Du (Fsrc g c f) →
          Thm21.kernelOp (c.U : Set (E n)) G f =ᵐ[volume.restrict (c.U : Set (E n))]
            fun y => u (c.φ y) :=
  patch_green_exists' hn (veryWeakSol_patch (n := n) (M := M)) greenConverse hμ hA hq hinj hsolv c

end LocalCalderon.Global.G11
