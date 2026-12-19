module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalT11Residual
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.GlobalPatchMetric
import Proof.LocalCalderon.GlobalPatchG3Green
import Proof.LocalCalderon.GlobalPatchG3Ibp
public import Proof.LocalCalderon.GlobalT7FieldKernel
import Proof.LocalCalderon.GlobalT1Split
import Proof.LocalCalderon.GlobalT1SplitAux
import Proof.LocalCalderon.GlobalCapTensorMain
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.Lp.BilinearMap
import Proof.LocalCalderon.ENodeE2CodexGerms
import Proof.LocalCalderon.Thm21CrossStep
import Proof.LocalCalderon.ENodeC6Glue
import Proof.LocalCalderon.Thm21LeavesMag
import Proof.LocalCalderon.GlobalG6Forcing
import Proof.LocalCalderon.GlobalG7Main
import Proof.LocalCalderon.TransportMult
import Proof.LocalCalderon.GlobalT1DivXuTrace
import Proof.LocalCalderon.GlobalG11Interior
import Proof.LocalCalderon.GlobalG11Abstract
import Proof.LocalCalderon.GlobalG11Adm
import Proof.LocalCalderon.GlobalG11K0Patch
public import Proof.LocalCalderon.GlobalG11Patch
import Proof.LocalCalderon.H10Inject
import Proof.LocalCalderon.H10Smooth
import Proof.LocalCalderon.H10Compact
import Proof.LocalCalderon.DirichletFredholm
import Proof.LocalCalderon.GlobalG11Riesz
import Proof.LocalCalderon.GreenBdSmoothBounds
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.E2Codex
open scoped ContDiff Topology ENNReal Manifold

variable {n : ℕ}

/-- The chart cross uses the corrected kernel on the part with first variable
on the touching side and zero on the part with second variable on that side. -/
theorem contact_cross_of_correctedKernel
    (I : Interface n) (L₁ L₂ : Op n) (C : E n → Matrix (Fin n) (Fin n) ℂ) (G K : P n → ℂ)
    (hC : ∀ i j, (fun y => C y i j) =ᵐ[volume.restrict I.W] 0)
    (hK : K =ᵐ[volume.restrict ((I.W ×ˢ I.W) ∩ offDiag)] 0)
    (hmix : WeakMixed L₁ L₂ (fun φ y => -(∑ i, ∑ j, C y i j * d2 φ i j y))
      ((I.W ×ˢ (I.U : Set (E n))) ∩ offDiag) G K) :
    ∃ H : P n → ℂ, WeakMixed L₁ L₂
      (fun φ y => -(∑ i, ∑ j, C y i j * d2 φ i j y)) I.X G H ∧ I.Vanishes H := by
  let U := (I.U : Set (E n))
  let A := (I.W ×ˢ U) ∩ (offDiag : Set (P n))
  let B := (U ×ˢ I.W) ∩ (offDiag : Set (P n))
  let T := fun (φ : E n → ℂ) y => -(∑ i, ∑ j, C y i j * d2 φ i j y)
  let H : P n → ℂ := Bᶜ.indicator K
  have hWo : IsOpen I.W := I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
  have hAo : IsOpen A := (hWo.prod I.U.isOpen).inter isClosed_diagonal.isOpen_compl
  have hBo : IsOpen B := (I.U.isOpen.prod hWo).inter isClosed_diagonal.isOpen_compl
  have hX : I.X = A ∪ B := union_inter_distrib_right _ _ _
  have hA : WeakMixed L₁ L₂ T A G K := hmix
  have hJs : ∀ᵐ p ∂volume.restrict B, ∀ i j, C p.2 i j = 0 := by
    have hs : ∀ᵐ p ∂((volume.restrict U).prod (volume.restrict I.W)), ∀ i j, C p.2 i j = 0 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.2 fun i => ae_all_iff.2 (hC i))
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hs
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left hs
  have hAB : A ∩ B ⊆ ((I.W ×ˢ I.W) ∩ offDiag) :=
    fun _ hp => ⟨⟨hp.1.1.1, hp.2.1.2⟩, hp.1.2⟩
  have hABzero := ae_restrict_of_ae_restrict_of_subset hAB hK
  have hHA : H =ᵐ[volume.restrict A] K := by
    filter_upwards [ae_restrict_of_ae (ae_imp_of_ae_restrict hABzero),
      ae_restrict_mem hAo.measurableSet] with p hp hpA
    by_cases hpB : p ∈ B
    · simp [H, hpB, hp ⟨hpA, hpB⟩]
    · simp [H, hpB]
  have hHB : EqOn H 0 B := fun p hp => by simp [H, hp]
  refine ⟨H, ⟨?_, ?_⟩, ae_restrict_mem hBo.measurableSet |>.mono hHB⟩
  · intro C hC hc
    let D := C \ B
    have hD : IsCompact D := hc.diff hBo
    have hDA : D ⊆ A := fun p hp => ((hX ▸ hC hp.1).resolve_right hp.2)
    have hL := (memLp_indicator_iff_restrict hD.isClosed.measurableSet.nullMeasurableSet).2 (hA.1 D hDA hD)
    apply (hL.restrict C).ae_eq
    filter_upwards [ae_restrict_mem hc.isClosed.measurableSet] with p hp
    by_cases hpB : p ∈ B <;> simp [D, H, hp, hpB]
  · intro φ hφ
    let D := tsupport φ \ B
    have hD : IsCompact D := hφ.2.1.isCompact.diff hBo
    have hDA : D ⊆ A := fun p hp => ((hX ▸ hφ.2.2 hp.1).resolve_right hp.2)
    obtain ⟨χ, hχ, -, hχone, -, hχA⟩ := hD.exists_contDiff_cutoff_eventuallyEq_one hAo hDA
    let ψ : P n → ℂ := fun p => (χ p : ℂ) * φ p
    have hψs : tsupport ψ ⊆ tsupport φ := by
      refine closure_minimal (fun p hp => subset_tsupport φ (right_ne_zero_of_mul hp)) (isClosed_tsupport φ)
    have hψA : tsupport ψ ⊆ A :=
      (closure_minimal (fun p hp => subset_tsupport χ
        (fun he => (show ψ p ≠ 0 from hp) (by simp [ψ, he]))) (isClosed_tsupport χ)).trans hχA
    have hψ : TestOn A ψ :=
      ⟨(Complex.ofRealCLM.contDiff.comp hχ).mul hφ.1,
        hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport ψ) hψs, hψA⟩
    have hgerm : ∀ p ∉ B, ψ =ᶠ[𝓝 p] φ := by
      intro p hpB
      by_cases hp : p ∈ tsupport φ
      · have hχp := hχone p (show p ∈ D from ⟨hp, hpB⟩)
        filter_upwards [hχp] with q hq
        simp [ψ, hq]
      · have hφ0 := notMem_tsupport_iff_eventuallyEq.mp hp
        filter_upwards [hφ0] with q hq
        simp [ψ, hq]
    have hx_germ : ∀ p ∉ B, inX L₁.appT ψ p = inX L₁.appT φ p :=
      fun p hp => (inX_germ (appT_germ L₁) (hgerm p hp)).self_of_nhds
    have hy_germ : ∀ p ∉ B, inY L₂.app ψ p = inY L₂.app φ p :=
      fun p hp => (inY_germ (app_germ L₂) (hgerm p hp)).self_of_nhds
    have hzero : ∀ p ∉ tsupport ψ, inX L₁.appT ψ p = 0 ∧ inY L₂.app ψ p = 0 := by
      intro p hp
      have hz := notMem_tsupport_iff_eventuallyEq.mp hp
      exact ⟨(inX_germ (appT_germ L₁) hz).self_of_nhds.trans (by simp [inX, Op.appT, d1, d2]),
        (inY_germ (app_germ L₂) hz).self_of_nhds.trans (by simp [inY, Op.app, Op.jet])⟩
    have hIntX : (fun p => H p * inX L₁.appT φ p) =ᵐ[volume]
        (fun p => K p * inX L₁.appT ψ p) := by
      filter_upwards [ae_imp_of_ae_restrict hHA] with p h
      by_cases hpB : p ∈ B
      · rw [show H p = 0 from hHB hpB]; simp only [zero_mul]
        by_cases hpA : p ∈ A
        · have hk : K p = 0 := (h hpA).symm.trans (hHB hpB)
          simp [hk]
        · rw [(hzero p (fun hs => hpA (hψA hs))).1, mul_zero]
      · simp [H, hpB, hx_germ p hpB]
    have hIntY : (fun p => H p * inY L₂.app φ p) =ᵐ[volume]
        (fun p => K p * inY L₂.app ψ p) := by
      filter_upwards [ae_imp_of_ae_restrict hHA] with p h
      by_cases hpB : p ∈ B
      · rw [show H p = 0 from hHB hpB]; simp only [zero_mul]
        by_cases hpA : p ∈ A
        · have hk : K p = 0 := (h hpA).symm.trans (hHB hpB)
          simp [hk]
        · rw [(hzero p (fun hs => hpA (hψA hs))).2, mul_zero]
      · simp [H, hpB, hy_germ p hpB]
    have hIntG : (fun p => G p * inY T φ p) =ᵐ[volume]
        (fun p => G p * inY T ψ p) := by
      filter_upwards [ae_imp_of_ae_restrict hJs] with p hp
      by_cases hpB : p ∈ B
      · have hc := hp hpB
        simp [inY, T, hc]
      · have heq : (fun y => φ (p.1, y)) =ᶠ[𝓝 p.2] (fun y => ψ (p.1, y)) :=
          (hgerm p hpB).symm.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
        unfold inY T
        congr 1
        refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
        rw [Thm21.d2_congr_eventually heq i j]
    exact ⟨(integral_congr_ae hIntX).trans (hA.2 ψ hψ).1,
      (integral_congr_ae hIntY).trans ((hA.2 ψ hψ).2.trans (integral_congr_ae hIntG).symm)⟩

section ProductTests

open Thm21.Cross

/-- On a finite-measure rectangle, a finite sum of weak equations with possibly
different kernels and test operators extends from tensors to arbitrary tests. -/
theorem contact_rect_sum_inY {ι : Type*} [Fintype ι] {A B : Set (E n)}
    (hA : IsOpen A) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    (T : ι → (E n → ℂ) → E n → ℂ) (hT : ∀ i, GoodOp (T i) B)
    (hTY : ∀ i, GoodY (T i) B)
    {F : ι → P n → ℂ} (hF : ∀ i, MemLp (F i) 2 (volume.restrict (A ×ˢ B)))
    (htensor : ∀ ψ χ, TestFn A ψ → TestFn B χ →
      (∑ i, ∫ p in A ×ˢ B, F i p * (ψ p.1 * T i χ p.2)) = 0)
    {φ : P n → ℂ} (hφ : TestOn (A ×ˢ B) φ) :
    (∑ i, ∫ p in A ×ˢ B, F i p * inY (T i) φ p) = 0 := by
  let ρ := volume.restrict A
  let ν := volume.restrict B
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr hAf
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hBf
  have : IsFiniteMeasure (volume.restrict (A ×ˢ B)) := finite_rect hAf hBf
  have hsum (χ : E n → ℂ) (hχ : TestFn B χ) :
      ∀ᵐ x ∂ρ, (∑ i, ∫ y in B, F i (x, y) * T i χ y) = 0 := by
    let Z (x : E n) := ∑ i, ∫ y in B, F i (x, y) * T i χ y
    have hterm (i : ι) : MemLp (fun x => ∫ y in B, F i (x, y) * T i χ y) 2 ρ := by
      obtain ⟨C, hC⟩ := (hT i).bdd _ hχ
      exact memLp_fibre_integral hBf (memLp_mul_snd (hF i) ((hT i).meas _ hχ) hC)
    have hZ : MemLp Z 2 ρ := memLp_finsetSum _ (fun i _ => hterm i)
    have hIZ : IntegrableOn Z A volume := hZ.integrable one_le_two
    refine (ae_restrict_iff' hA.measurableSet).2
      (hA.ae_eq_zero_of_integral_contDiff_smul_eq_zero hIZ.locallyIntegrableOn fun ψ hψ hc hs => ?_)
    have hψT := testFn_ofReal hψ hc hs
    have hψLp := memLp_of_testFn hψT hAf
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))])]
    simp only [Complex.real_smul, Finset.mul_sum]
    have hi (i : ι) : Integrable (fun x => (ψ x : ℂ) * ∫ y in B, F i (x, y) * T i χ y) ρ :=
      hψLp.integrable_mul (hterm i)
    rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
    have he (i : ι) := (integral_fac hBf (hF i) hψLp ((hT i).meas _ hχ) ((hT i).bdd _ hχ).choose_spec).2
    refine (Finset.sum_congr rfl (fun i _ => (he i).symm)).trans ?_
    exact htensor _ _ hψT hχ
  let S := {χ : E n → ℂ // TestFn B χ}
  have hTmem (i : ι) (χ : S) : MemLp (T i χ.1) 2 ν := (hT i).memLp χ.2 hBf
  let jet (χ : S) (i : ι) : Lp ℂ 2 ν := (hTmem i χ).toLp _
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨s, hstep, hsc, hdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range jet)).exists_countable_dense_subset
  choose χs hχs using fun a : s => hstep a.2
  let : Countable s := hsc.to_subtype
  have hcount : ∀ᵐ x ∂ρ, ∀ a : s, (∑ i, ∫ y in B, F i (x, y) * T i (χs a).1 y) = 0 :=
    ae_all_iff.2 fun a => hsum _ (χs a).2
  have hrows : ∀ᵐ x ∂ρ, ∀ i, MemLp (fun y => F i (x, y)) 2 ν :=
    ae_all_iff.2 fun i => ae_memLp_fibre_y (hF i)
  have hfib : ∀ᵐ x ∂ρ, ∀ χ, TestFn B χ →
      (∑ i, ∫ y in B, F i (x, y) * T i χ y) = 0 := by
    filter_upwards [hrows, hcount] with x hx hzero
    let g (i : ι) : Lp ℂ 2 ν := (memLp_conj (hx i)).toLp _
    let eval (a : ι → Lp ℂ 2 ν) : ℂ := ∑ i, inner ℂ (g i) (a i)
    have hev (χ : S) : eval (jet χ) = ∑ i, ∫ y in B, F i (x, y) * T i χ.1 y := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_conj_toLp (hx i)]
      exact integral_congr_ae ((hTmem i χ).coeFn_toLp.mono fun y hy => by
        change (hTmem i χ).toLp (T i χ.1) y * F i (x, y) = _
        rw [hy, mul_comm])
    have hcl : IsClosed {a | eval a = 0} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_const.inner (continuous_apply i)) continuous_const
    have hs : s ⊆ {a | eval a = 0} := fun a ha => by
      have hh : jet (χs ⟨a, ha⟩) = a := hχs ⟨a, ha⟩
      change eval a = 0
      rw [← hh, hev]
      exact hzero ⟨a, ha⟩
    intro χ hχ
    rw [← hev ⟨χ, hχ⟩]
    exact closure_minimal hs hcl (hdense (mem_range_self (f := jet) (⟨χ, hχ⟩ : S)))
  have hInt (i : ι) : Integrable (fun p => F i p * inY (T i) φ p) (volume.restrict (A ×ˢ B)) := by
    obtain ⟨hm, ⟨C, hC⟩, _⟩ :=
      hTY i φ hφ.1 hφ.2.1 (hφ.2.2.trans (prod_mono (subset_univ _) le_rfl))
    exact integrable_mul_bdd (hF i) hm.restrict (ae_restrict_of_ae hC)
  have hIt (i : ι) : Integrable (fun x => ∫ y in B, F i (x, y) * inY (T i) φ (x, y)) ρ := by
    have hi := hInt i
    rw [volume_restrict_rect] at hi
    exact hi.integral_prod_left
  have he (i : ι) : (∫ p in A ×ˢ B, F i p * inY (T i) φ p) =
      ∫ x in A, ∫ y in B, F i (x, y) * inY (T i) φ (x, y) := by
    have hi := hInt i
    rw [volume_restrict_rect] at hi ⊢
    exact integral_prod _ hi
  simp only [he]
  rw [← integral_finsetSum _ (fun i _ => hIt i)]
  apply integral_eq_zero_of_ae
  filter_upwards [hfib] with x hx
  exact hx _ (testFn_slice_y hφ x)

theorem contact_good_d2 (B : Set (E n)) (i j : Fin n) :
    GoodOp (fun ψ => d2 ψ i j) B := by
  refine ⟨fun c ψ y => d2_cmul c ψ i j y,
    fun ψ hψ => (continuous_d2 hψ.1 i j).aestronglyMeasurable, ?_, ?_⟩
  · intro ψ hψ
    have hs : tsupport (d2 ψ i j) ⊆ tsupport ψ :=
      (tsupport_fderiv_apply_subset ℝ (axis i)).trans (tsupport_fderiv_apply_subset ℝ (axis j))
    obtain ⟨C, hC⟩ := (continuous_d2 hψ.1 i j).bounded_above_of_compact_support
      (hψ.2.1.of_isClosed_subset (isClosed_tsupport _) hs)
    exact ⟨C, .of_forall hC⟩
  · intro ψ _ y hy
    exact image_eq_zero_of_notMem_tsupport (fun h => hy
      ((tsupport_fderiv_apply_subset ℝ (axis i)).trans (tsupport_fderiv_apply_subset ℝ (axis j)) h))

theorem contact_goodY_d2 (B : Set (E n)) (i j : Fin n) :
    GoodY (fun ψ => d2 ψ i j) B := by
  intro φ hφ hc hs
  have hswap : ContDiff ℝ ∞ (fun p : P n => φ p.swap) :=
    hφ.comp (contDiff_snd.prodMk contDiff_fst)
  have hcont : Continuous (inY (fun ψ => d2 ψ i j) φ) :=
    (continuous_d2x hswap i j).comp continuous_swap
  have hz (p : P n) (hp : p ∉ tsupport φ) : inY (fun ψ => d2 ψ i j) φ p = 0 := by
    change d2 (fun y => φ (p.1, y)) i j p.2 = 0
    rw [Thm21.d2_congr_eventually (ev_slice_y hp)]
    simp [d2]
  have hcs : HasCompactSupport (inY (fun ψ => d2 ψ i j) φ) :=
    hc.mono' fun p hp => by_contra fun hn => hp (hz p hn)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  exact ⟨hcont.aestronglyMeasurable, ⟨C, .of_forall hC⟩, hz⟩

set_option backward.isDefEq.respectTransparency false in
/-- The corrected mixed equations on a separated rectangle follow from their
readings on tensor tests. The Green term needs only the square-integrable
products of its representative with the entries of the density. -/
theorem contact_rect_mixed_of_tensors {A B : Set (E n)} (hA : IsOpen A) (hB : IsOpen B)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    (L : Op n) (hLA : L.Admissible A) (hLB : L.Admissible B)
    (C : E n → Matrix (Fin n) (Fin n) ℂ) (G K : P n → ℂ)
    (hK : MemLp K 2 (volume.restrict (A ×ˢ B)))
    (hGC : ∀ i j, MemLp (fun p : P n => G p * C p.2 i j) 2 (volume.restrict (A ×ˢ B)))
    (hx : ∀ ψ χ, TestFn A ψ → TestFn B χ →
      (∫ p in A ×ˢ B, K p * (L.appT ψ p.1 * χ p.2)) = 0)
    (hy : ∀ ψ χ, TestFn A ψ → TestFn B χ →
      (∫ p in A ×ˢ B, K p * (ψ p.1 * L.app χ p.2)) +
        (∑ i, ∑ j, ∫ p in A ×ˢ B, (G p * C p.2 i j) * (ψ p.1 * d2 χ i j p.2)) = 0) :
    WeakMixed L L (fun ψ y => -(∑ i, ∑ j, C y i j * d2 ψ i j y)) (A ×ˢ B) G K := by
  let J := Option (Fin n × Fin n)
  let T : J → (E n → ℂ) → E n → ℂ
    | none => L.app
    | some (i, j) => fun ψ => d2 ψ i j
  let Φ : J → P n → ℂ
    | none => K
    | some (i, j) => fun p => G p * C p.2 i j
  have hT (i : J) : GoodOp (T i) B := by
    cases i with
    | none => exact goodOp_app hLB hB
    | some ij => exact contact_good_d2 B ij.1 ij.2
  have hTY (i : J) : GoodY (T i) B := by
    cases i with
    | none => exact goodY_app hLB hB
    | some ij => exact contact_goodY_d2 B ij.1 ij.2
  have hΦ (i : J) : MemLp (Φ i) 2 (volume.restrict (A ×ˢ B)) := by
    cases i with
    | none => exact hK
    | some ij => exact hGC ij.1 ij.2
  have hty ψ χ (hψ : TestFn A ψ) (hχ : TestFn B χ) :
      (∑ i, ∫ p in A ×ˢ B, Φ i p * (ψ p.1 * T i χ p.2)) = 0 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    exact hy ψ χ hψ hχ
  refine ⟨fun D hD _ => hK.mono_measure (Measure.restrict_mono hD le_rfl), fun φ hφ => ⟨?_, ?_⟩⟩
  · rw [integral_inX_eq (goodX_appT hLA hA) (prod_mono le_rfl (subset_univ _)) hφ]
    exact prod_of_fibre_x (goodX_appT hLA hA) hAf hBf hK
      (ae_fibre_x (goodOp_appT hLA hA) hB hAf hBf hK
        (fun ψ χ hp hq => by simpa only [mul_comm (χ _) (L.appT ψ _)] using hx ψ χ hp hq)) hφ
  · have hs := contact_rect_sum_inY hA hAf hBf T hT hTY hΦ hty hφ
    rw [Fintype.sum_option, Fintype.sum_prod_type] at hs
    change (∫ p in A ×ˢ B, K p * inY L.app φ p) +
      (∑ i, ∑ j, ∫ p in A ×ˢ B, (G p * C p.2 i j) * inY (fun ψ => d2 ψ i j) φ p) = 0 at hs
    have hint (i j : Fin n) : Integrable
        (fun p => (G p * C p.2 i j) * inY (fun ψ => d2 ψ i j) φ p)
        (volume.restrict (A ×ˢ B)) := by
      have : IsFiniteMeasure (volume.restrict (A ×ˢ B)) := finite_rect hAf hBf
      obtain ⟨hm, ⟨D, hD⟩, _⟩ := contact_goodY_d2 B i j φ hφ.1 hφ.2.1
        (hφ.2.2.trans (prod_mono (subset_univ _) le_rfl))
      exact integrable_mul_bdd (hGC i j) hm.restrict (ae_restrict_of_ae hD)
    have heq : (∑ i, ∑ j, ∫ p in A ×ˢ B,
        (G p * C p.2 i j) * inY (fun ψ => d2 ψ i j) φ p) =
        ∫ p in A ×ˢ B, ∑ i, ∑ j, (G p * C p.2 i j) * inY (fun ψ => d2 ψ i j) φ p :=
      (Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hint i j)).symm)).trans
        (integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))).symm
    rw [heq] at hs
    rw [integral_inY_eq (goodY_app hLB hB) (prod_mono (subset_univ _) le_rfl) hφ]
    have hSet : (∫ p in A ×ˢ B, G p * inY (fun ψ y => -∑ i, ∑ j, C y i j * d2 ψ i j y) φ p) =
        ∫ p, G p * inY (fun ψ y => -∑ i, ∑ j, C y i j * d2 ψ i j y) φ p := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
      have hnot : p ∉ tsupport φ := fun h => hp (hφ.2.2 h)
      have hd (i j : Fin n) := (contact_goodY_d2 B i j φ hφ.1 hφ.2.1
        (hφ.2.2.trans (prod_mono (subset_univ _) le_rfl))).2.2 p hnot
      simp only [inY] at hd ⊢
      simp only [hd, mul_zero, Finset.sum_const_zero, neg_zero]
    rw [← hSet, eq_neg_of_add_eq_zero_left hs, ← integral_neg]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [inY, mul_neg, Finset.mul_sum, mul_assoc]

/-- The locally square-integrable kernel of the zero pairing vanishes almost
everywhere on a finite rectangle. -/
theorem contact_rect_zero_of_tensors {A B : Set (E n)} (hA : IsOpen A) (hB : IsOpen B)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    {K : P n → ℂ} (hK : MemLp K 2 (volume.restrict (A ×ˢ B)))
    (hzero : ∀ ψ χ, TestFn A ψ → TestFn B χ →
      (∫ p in A ×ˢ B, K p * (ψ p.1 * χ p.2)) = 0) :
    K =ᵐ[volume.restrict (A ×ˢ B)] 0 := by
  have : IsFiniteMeasure (volume.restrict (A ×ˢ B)) := finite_rect hAf hBf
  let T : Unit → (E n → ℂ) → E n → ℂ := fun _ => id
  have hT (i : Unit) : GoodOp (T i) B := by
    refine ⟨fun _ _ _ => rfl, fun _ hψ => hψ.1.continuous.aestronglyMeasurable,
      fun ψ hψ => ?_, fun _ _ _ h => image_eq_zero_of_notMem_tsupport h⟩
    obtain ⟨C, hC⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
    exact ⟨C, .of_forall hC⟩
  have hTY (i : Unit) : GoodY (T i) B := by
    intro φ hφ hc _
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hc
    exact ⟨hφ.continuous.aestronglyMeasurable, ⟨C, .of_forall hC⟩,
      fun p hp => image_eq_zero_of_notMem_tsupport hp⟩
  have hall {φ : P n → ℂ} (hφ : TestOn (A ×ˢ B) φ) : ∫ p in A ×ˢ B, K p * φ p = 0 := by
    have ht ψ χ (hψ : TestFn A ψ) (hχ : TestFn B χ) :
        (∑ i : Unit, ∫ p in A ×ˢ B, K p * (ψ p.1 * T i χ p.2)) = 0 := by
      simpa [T] using hzero ψ χ hψ hχ
    have h := contact_rect_sum_inY hA hAf hBf T hT hTY (fun _ : Unit => hK) ht hφ
    simpa [T, inY] using h
  have hKI : IntegrableOn K (A ×ˢ B) volume := hK.integrable one_le_two
  refine (ae_restrict_iff' (hA.prod hB).measurableSet).2
    ((hA.prod hB).ae_eq_zero_of_integral_contDiff_smul_eq_zero hKI.locallyIntegrableOn ?_)
  intro φ hφ hc hs
  let ψ (p : P n) : ℂ := (φ p : ℂ)
  have hp : tsupport ψ = tsupport φ := by
    unfold tsupport
    congr 1
    ext p
    simp [ψ]
  have hz := hall (φ := ψ) ⟨Complex.ofRealCLM.contDiff.comp hφ,
    by rwa [HasCompactSupport, hp], hp ▸ hs⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A ×ˢ B)
    (fun p hp => by simp [image_eq_zero_of_notMem_tsupport (fun h => hp (hs h))])]
  simpa only [ψ, Complex.real_smul, mul_comm] using hz

set_option backward.isDefEq.respectTransparency false in
/-- Test a divergence-free density column on a product to put the perturbed
operator in the second-derivative normalization used by T11. -/
theorem contact_residual_test_ibp [NeZero n] {U : Set (E n)}
    {C : E n → Matrix (Fin n) (Fin n) ℂ}
    (hC : ∀ i j, L2Loc U (fun y => C y i j))
    (hdiv : ∀ j χ, TestFn U χ → (∑ i, ∫ y, C y i j * d1 χ i y) = 0)
    {u φ : E n → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : TestFn U φ) :
    (∫ y, ∑ i, ∑ j, C y i j * d1 u i y * d1 φ j y) =
      ∫ y, u y * -(∑ i, ∑ j, C y i j * d2 φ i j y) := by
  have hs1 (j : Fin n) : tsupport (d1 φ j) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (axis j)
  have hs2 (i j : Fin n) : tsupport (d2 φ i j) ⊆ tsupport φ :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans (hs1 j)
  let χ (j : Fin n) (y : E n) := u y * d1 φ j y
  have hc (j : Fin n) : ContDiff ℝ ∞ (d1 φ j) :=
    (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have ht (j : Fin n) : TestFn U (χ j) := by
    have hs : tsupport (χ j) ⊆ tsupport φ := tsupport_mul_subset_right.trans (hs1 j)
    exact ⟨hu.mul (hc j), hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hφ.2.2⟩
  have hcont {i j : Fin n} {f : E n → ℂ} (hf : Continuous f) (hs : tsupport f ⊆ tsupport φ) :
      Integrable (fun y => C y i j * f y) := by
    have hL : LocalL2 U (fun y => C y i j) := hC i j
    have hL' := LocalL2.smul_continuousOn hf.continuousOn hL
    have hh := G6.integrable_of_memLp_compact hφ.2.1.isCompact
      (hL' _ hφ.2.2 hφ.2.1.isCompact) (fun y hy => by
        simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))])
    simpa only [smul_eq_mul, mul_comm] using hh
  have hI₁ (i j : Fin n) : Integrable (fun y => C y i j * d1 u i y * d1 φ j y) := by
    have h : Integrable (fun y => C y i j * (d1 u i y * d1 φ j y)) :=
      hcont ((continuous_d1 hu i).mul (continuous_d1 hφ.1 j))
        (tsupport_mul_subset_right.trans (hs1 j))
    simpa only [mul_assoc] using h
  have hI₂ (i j : Fin n) : Integrable (fun y => C y i j * (u y * d2 φ i j y)) :=
    hcont (hu.continuous.mul (continuous_d2 hφ.1 i j))
      (tsupport_mul_subset_right.trans (hs2 i j))
  have he (i j : Fin n) :
      (∫ y, C y i j * d1 (χ j) i y) =
        (∫ y, C y i j * d1 u i y * d1 φ j y) + ∫ y, C y i j * (u y * d2 φ i j y) := by
    have hp (y : E n) : d1 (χ j) i y = d1 u i y * d1 φ j y + u y * d2 φ i j y := by
      rw [d1_mul (hu.differentiable (by simp) y) ((hc j).differentiable (by simp) y)]
      unfold d2
      rfl
    simp_rw [hp, mul_add, ← mul_assoc (C _ _ _) (d1 u _ _)]
    exact integral_add (hI₁ i j) (hI₂ i j)
  have hsum : (∑ j, ∑ i, ∫ y, C y i j * d1 (χ j) i y) = 0 :=
    Finset.sum_eq_zero fun j _ => hdiv j (χ j) (ht j)
  simp only [he, Finset.sum_add_distrib] at hsum
  have hX : (∑ j, ∑ i, ∫ y, C y i j * d1 u i y * d1 φ j y) =
      ∫ y, ∑ i, ∑ j, C y i j * d1 u i y * d1 φ j y := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hI₁ i j)).symm)).trans
      (integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI₁ i j))).symm
  have hY : (∑ j, ∑ i, ∫ y, C y i j * (u y * d2 φ i j y)) =
      ∫ y, ∑ i, ∑ j, C y i j * (u y * d2 φ i j y) := by
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hI₂ i j)).symm)).trans
      (integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI₂ i j))).symm
  rw [hX, hY] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [mul_neg, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A bounded operator whose output solves the homogeneous equation on an open
rectangle factor has an L² kernel after restricting that factor to a compact subset. -/
theorem contact_l2_kernel_of_bounded_homogeneous [NeZero n] (hn : 2 ≤ n)
    {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {R : Set (E n)} (hR : IsCompact R) (hRU : R ⊆ (U : Set (E n)))
    (ν : Measure (E n)) [SigmaFinite ν] [SeparableSpace (Lp ℂ 2 ν)]
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (volume.restrict (U : Set (E n))))
    (hT : ∀ f : Lp ℂ 2 ν, VeryWeakSol L U (T f : E n → ℂ) 0) :
    ∃ K : P n → ℂ, MemLp K 2 ((volume.restrict R).prod ν) ∧
      ∀ f : Lp ℂ 2 ν, (fun x => T f x) =ᵐ[volume.restrict R] (fun x => ∫ y, K (x, y) * f y ∂ν) := by
  have : IsFiniteMeasure (volume.restrict R) := isFiniteMeasure_restrict.mpr hR.measure_lt_top.ne
  let P := LpToLpRestrictCLM (E n) ℂ ℂ (volume.restrict (U : Set (E n))) 2 R
  have hμ : (volume.restrict (U : Set (E n))).restrict R = volume.restrict R := by
    rw [Measure.restrict_restrict hR.measurableSet, inter_eq_left.2 hRU]
  let T' := P.comp T
  have hT' (f : Lp ℂ 2 ν) : ∀ᵐ x ∂volume.restrict R, T' f x = T f x := by
    rw [← hμ]
    exact LpToLpRestrictCLM_coeFn ℂ R (T f)
  obtain ⟨S, hS, hSU, B, hB, hest⟩ := G11.interior_homogeneous_bound hn hL hR hRU
  have hbd (f : Lp ℂ 2 ν) : ∀ᵐ x ∂volume.restrict R, ‖T' f x‖ ≤ (B * ‖T‖) * ‖f‖ := by
    have he : (eLpNorm (T f : E n → ℂ) 2 (volume.restrict S)).toReal ≤ ‖T f‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _
        (Measure.restrict_mono hSU le_rfl))
    filter_upwards [hest _ (hT f), hT' f] with x hx hxe
    rw [hxe]
    exact (hx.trans (mul_le_mul_of_nonneg_left (he.trans (T.le_opNorm f)) hB)).trans_eq (by ring)
  have : IsFiniteMeasure ((volume.restrict (U : Set (E n))).restrict R) := hμ.symm ▸ inferInstance
  have hb' : ∀ f, ∀ᵐ x ∂(volume.restrict (U : Set (E n))).restrict R, ‖T' f x‖ ≤ (B * ‖T‖) * ‖f‖ :=
    fun f => ae_mono (le_of_eq hμ) (hbd f)
  obtain ⟨K, hK, hrepr⟩ := G11.exists_l2_kernel_of_ae_bound T' (mul_nonneg hB (norm_nonneg _)) hb'
  refine ⟨K, hK.mono_measure (Measure.prod_mono (le_of_eq hμ.symm) le_rfl),
    fun f => ?_⟩
  have hr : (fun x => T' f x) =ᵐ[volume.restrict R] (fun x => ∫ y, K (x, y) * f y ∂ν) :=
    ae_mono (le_of_eq hμ.symm) (hrepr f)
  filter_upwards [hT' f, hr] with x hx hxr
  exact hx.symm.trans hxr

end ProductTests

section Pairing

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
  [IsManifold (𝓡∂ (m + 1)) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Rr" => 𝓘(ℝ, ℝ)

omit [IsManifold (𝓡∂ (m + 1)) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
set_option backward.isDefEq.respectTransparency false in
/-- Extend the gauge pairing on the cap to all pairs of sources supported in the
current Lie domain. A cutoff field furnishes the Dirichlet correction in a single
variable, so this continuation does not require a joint kernel. -/
theorem contact_KX_vanish_succ : KX_vanishStmt (m + 1) M := by
  intro _ _ _ _ _ _ hn Γ hΓ c g g' μ μ' hμ hμ' hg k k' hk hck hinv O hO hOc hOi hEO
    X hX hXE β α u v hβ hβO hα hαO hu hv
  let : IsFiniteMeasure μ' := hμ'.isFiniteMeasure
  have hb := hΓ.1.mono hΓ.2.1
  obtain ⟨χ, hχ, hχone, _, hχO, _⟩ := (HasCompactSupport.of_compactSpace β).isCompact
    |>.exists_contMDiff_one_nhds_tsupport_subset J hO hβO
  let Y (x : M) := χ x • X x
  let kχ := cutoffTensor g' k' χ X
  let B := (J).boundary M
  have hB : Patch (m + 1) B := ⟨hb, Subset.rfl, by
    rw [show (Subtype.val : B → M) ⁻¹' B = univ from eq_univ_of_forall Subtype.property]
    exact isOpen_univ⟩
  have hBm : MeasurableSet B := ((J).isClosed_boundary (n := ∞) (by simp)).measurableSet
  have hY : WeakGaugeBy g' B kχ Y := cutoffTensor_weakGaugeBy hO hOi hX hχ hχO hBm
  obtain ⟨k₀, hck₀, hk₀⟩ := exists_capTensor (m + 1) M c hk
  have hk' : SymmetricL2 k' := capTensor_eq c hck hck₀ ▸ hk₀
  have hkχ : SymmetricL2 kχ := symmetricL2_of_weakGaugeBy hY (cutoffTensor_symm g' hk' χ X)
  obtain ⟨w, Dw, hw⟩ := exists_BSol_succ hμ' hb hk' hu.1
  obtain ⟨wχ, Dwχ, hwχ⟩ := exists_BSol_succ hμ' hb hkχ hu.1
  let Xu (x : M) := T1Div.dr m u x (X x)
  let Yu (x : M) := T1Div.dr m u x (Y x)
  let f (x : M) : ℂ := (w x - wχ x) + ((Xu x : ℂ) - (Yu x : ℂ))
  have hχβ (z : M → ℝ) (x : M) : β x * T1Div.dr m z x (Y x) = β x * T1Div.dr m z x (X x) := by
    by_cases hx : x ∈ tsupport β
    · have he : χ x = 1 := mem_of_mem_nhds (hχone.filter_mono (nhds_le_nhdsSet hx))
      simp [Y, he]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hYβ (x : M) : Yu x = χ x * Xu x := by
    change (show ℝ from T1Div.dr m u x (χ x • X x)) = _
    exact map_smul (T1Div.dr m u x) _ _
  have hLocW (p : M) : LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O)
      (fun y => w ((extChartAt J p).symm y)) :=
    fun K hK hKc => (hw.1 p).1 K (hK.trans inter_subset_left) hKc
  have hLocWχ (p : M) : LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O)
      (fun y => wχ ((extChartAt J p).symm y)) :=
    fun K hK hKc => (hwχ.1 p).1 K (hK.trans inter_subset_left) hKc
  have hLocX := localL2_field_observation hO hOi hX hu.1
  have hLocY (p : M) : LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O)
      (fun y => (Yu ((extChartAt J p).symm y) : ℂ)) := by
    have hχc : ContinuousOn (fun y => χ ((extChartAt J p).symm y))
        ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O) := (hχ.continuous.comp_continuousOn (continuousOn_extChartAt_symm (I := J) p)).mono inter_subset_left
    simpa only [hYβ, Complex.ofReal_mul, Complex.real_smul] using LocalL2.smul_continuousOn hχc (hLocX p)
  have hLocF (p : M) : LocalL2 ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' O)
      (fun y => f ((extChartAt J p).symm y)) :=
    ((hLocW p).sub (hLocWχ p)).add ((hLocX p).sub (hLocY p))
  have hpair {η z : M → ℝ} (hη : ContMDiff J Rr ∞ η) (hηO : tsupport η ⊆ O)
      (hz : LaplaceSol g' μ' η z) :
      (∫ x, (η x : ℂ) * f x ∂μ') =
        ((∫ x, variation g' k' u z x ∂μ') +
          (∫ x, η x * Xu x ∂μ') + (∫ x, β x * T1Div.dr m z x (X x) ∂μ') : ℝ) := by
    have hsup (v : M → ℝ) : Supported (n := m + 1) B v := fun x _ => x.property
    obtain ⟨Du, Dz, hDu, hDz, hsplit⟩ := variation_split_field_aux hμ' hB hkχ hY hu.1 hz.1
      (hsup u) (hsup z)
    rw [laplaceSol_pairing_H1Zero hμ' hη hz hDu,
      laplaceSol_pairing_H1Zero hμ' hβ hu hDz] at hsplit
    change ((∫ x, variation g' kχ u z x ∂μ' : ℝ) : ℂ) =
      -(∫ x, (η x : ℂ) * (Yu x : ℂ) ∂μ') -
      (∫ x, (β x : ℂ) * (T1Div.dr m z x (Y x) : ℂ) ∂μ') at hsplit
    simp only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_neg,
      ← Complex.ofReal_sub] at hsplit
    have hsplit' := Complex.ofReal_injective hsplit
    have hχβ' : (∫ x, β x * T1Div.dr m z x (Y x) ∂μ') =
        ∫ x, β x * T1Div.dr m z x (X x) ∂μ' :=
      integral_congr_ae (.of_forall (hχβ z))
    change (∫ x, variation g' kχ u z x ∂μ') =
      -(∫ x, η x * Yu x ∂μ') - (∫ x, β x * T1Div.dr m z x (Y x) ∂μ') at hsplit'
    rw [hχβ'] at hsplit'
    have hW := integrable_manifold_test_mul hμ' hLocW hη.continuous hηO
    have hWχ := integrable_manifold_test_mul hμ' hLocWχ hη.continuous hηO
    have hX' := integrable_manifold_test_mul hμ' (F := fun x => (Xu x : ℂ)) hLocX hη.continuous hηO
    have hY' := integrable_manifold_test_mul hμ' (F := fun x => (Yu x : ℂ)) hLocY hη.continuous hηO
    simp only [f, mul_add, mul_sub]
    calc
      _ = ((∫ x, (η x : ℂ) * w x ∂μ') - ∫ x, (η x : ℂ) * wχ x ∂μ') +
          ((∫ x, (η x : ℂ) * (Xu x : ℂ) ∂μ') - ∫ x, (η x : ℂ) * (Yu x : ℂ) ∂μ') :=
        (integral_add (hW.sub hWχ) (hX'.sub hY')).trans
          (congrArg₂ (· + ·) (integral_sub hW hWχ) (integral_sub hX' hY'))
      _ = _ := by
        rw [← laplaceSol_pairing_H1Zero hμ' hη hz hw.1, ← laplaceSol_pairing_H1Zero hμ' hη hz hwχ.1,
          hw.2 _ hz.1 hz.2.1, hwχ.2 _ hz.1 hz.2.1]
        simp only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_add]
        rw [hsplit']
        ring
  have hfEq : ∀ z : M → ℝ, ContMDiff J Rr ∞ z → tsupport z ⊆ O →
      ∫ x, ((-T6.lap g' z x : ℝ) : ℂ) * f x ∂μ' = 0 := by
    intro z hz hzO
    have hz0 : EqOn z 0 ((J).boundary M) := fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => disjoint_left.mp (J).disjoint_interior_boundary (hOi (hzO h)) hx)
    rw [hpair (contMDiff_model_lap g' hz).neg ((tsupport_neg_lap_subset g' z).trans hzO)
      (laplaceSol_neg_lap hμ' hz hz0)]
    exact congrArg Complex.ofReal (corrected_pair_on_laplace_test hμ' hb hk' hO hOi hX hβ hu hz hzO)
  have symmVar (z : M → ℝ) : ∫ x, variation g' k' u z x ∂μ' = ∫ x, variation g' k' z u x ∂μ' := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      unfold variation
      rw [g'.symm x (grad g' u x), hk'.1 x (grad g' u x)]
  have hfCap : f =ᵐ[μ'.restrict c.E] 0 := by
    refine ae_zero_of_manifold_tests hμ' c.isOpen_E c.E_interior
      (fun p K hK hKc => hLocF p K (hK.trans (inter_subset_inter_right _ (preimage_mono hEO))) hKc) ?_
    intro η hη hηE
    obtain ⟨z, hz⟩ := T5.exists_sol hμ' hb hη
    obtain ⟨zB, DzB, hzB⟩ := exists_BSol_succ hμ' hb hk' hz.1
    -- Use a smaller source neighborhood with closure contained in the cap.
    have hηC : IsCompact (tsupport η) := (HasCompactSupport.of_compactSpace η).isCompact
    obtain ⟨Q, hQo, hηQ, hQE⟩ := normal_exists_closure_subset (s := tsupport η) (t := c.E)
      (isClosed_tsupport η) c.isOpen_E hηE
    have hObs := field_identity_from_cap hn hΓ c hμ hμ' hg hk hck hinv hO hOc hOi hEO hX hXE
      hQo hQE hη hηQ hz hzB
    have hZ : (∫ x, (β x : ℂ) * zB x ∂μ') =
        -((∫ x, β x * T1Div.dr m z x (X x) ∂μ' : ℝ) : ℂ) := by
      simp only [← integral_neg, ← integral_complex_ofReal, Complex.ofReal_mul]
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' hO.measurableSet).1 hObs] with x hx
      by_cases hxO : x ∈ O
      · have he := hx hxO
        change ((T1Div.dr m z x (X x) : ℝ) : ℂ) = -zB x at he
        rw [he]
        ring
      · simp [image_eq_zero_of_notMem_tsupport (fun h => hxO (hβO h))]
    have hV := laplaceSol_pairing_H1Zero hμ' hβ hu hzB.1
    rw [hzB.2 u hu.1 hu.2.1, integral_complex_ofReal, hZ] at hV
    have hzX : (∫ x, η x * Xu x ∂μ') = 0 := integral_eq_zero_of_ae (.of_forall fun x => by
      by_cases hx : x ∈ c.E
      · simp [Xu, hXE x hx]
      · simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hηE h))])
    rw [hpair hη (hηE.trans hEO) hz, symmVar, hzX, add_zero,
      Complex.ofReal_add, hV, neg_add_cancel]
  have hvan := ucp_manifold_laplace_tests hμ' hO hOc hOi c.isOpen_E c.isConnected_E.nonempty hEO hLocF hfEq hfCap
  have hvanPair : (∫ x, (α x : ℂ) * f x ∂μ') = 0 := integral_eq_zero_of_ae (by
    filter_upwards [(ae_restrict_iff' hO.measurableSet).1 hvan] with x hx
    by_cases hxO : x ∈ O
    · simp [hx hxO]
    · simp [image_eq_zero_of_notMem_tsupport (fun h => hxO (hαO h))])
  rw [hpair hα hαO hv] at hvanPair
  have h₁ := (integrable_manifold_test_mul hμ' (F := fun x => (Xu x : ℂ)) hLocX hα.continuous hαO).re
  have h₂ := (integrable_manifold_test_mul hμ' (F := fun x => ((T1Div.dr m v x (X x) : ℝ) : ℂ))
    (localL2_field_observation hO hOi hX hv.1)
    hβ.continuous hβO).re
  change Integrable (fun x => ((α x : ℂ) * (Xu x : ℂ)).re) μ' at h₁
  change Integrable (fun x => ((β x : ℂ) * (T1Div.dr m v x (X x) : ℂ)).re) μ' at h₂
  simp only [← Complex.ofReal_mul, Complex.ofReal_re] at h₁ h₂
  change (∫ x, variation g' k' u v x ∂μ') +
    (∫ x, β x * T1Div.dr m v x (X x) + α x * Xu x ∂μ') = 0
  rw [integral_add h₂ h₁]
  have hreal := Complex.ofReal_injective (hvanPair.trans Complex.ofReal_zero.symm)
  linarith only [hreal]

set_option backward.isDefEq.respectTransparency false in
/-- Cut off the harmonic field without changing the corrected pairing for sources
supported where the cutoff is one. The corrected pairing then is an ordinary
variation pairing for a globally square-integrable tensor. -/
theorem contact_pair_cutoff
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) (hb : ((J).boundary M).Nonempty)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k) (c : CoordPatch (m + 1) M)
    {w : Fin (m + 1) → M → ℂ} {Dw : Fin (m + 1) → Form (m + 1) M}
    (hw : ∀ a, H1Zero (w a) (Dw a))
    {χ : M → ℝ} (hχ : ContMDiff J Rr ∞ χ) (hχU : tsupport χ ⊆ c.φ '' (c.U : Set (E (m + 1))))
    {η β u v : M → ℝ} (hη : ContMDiff J Rr ∞ η) (hβ : ContMDiff J Rr ∞ β)
    (hη1 : EqOn χ 1 (tsupport η)) (hβ1 : EqOn χ 1 (tsupport β))
    (hu : LaplaceSol g μ η u) (hv : LaplaceSol g μ β v) :
    let X := contactField c w
    let K := cutoffTensor g (contactLieTensor g c w Dw) χ X
    SymmetricL2 (fun x => k x - K x) ∧
    (∫ x, variation g (fun x => k x - K x) u v x ∂μ) =
      (∫ x, variation g k u v x ∂μ) +
      (∫ x, η x * (show ℝ from mfderiv J Rr v x (X x)) +
        β x * (show ℝ from mfderiv J Rr u x (X x)) ∂μ) := by
  dsimp only
  let : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let X := contactField c w
  let Y (x : M) := χ x • X x
  let kL := contactLieTensor g c w Dw
  let K := cutoffTensor g kL χ X
  have hK : WeakGaugeBy g ((J).boundary M) K Y := cutoffTensor_weakGaugeBy c.isOpen_image
    c.image_interior (contactLieOn g c hw) hχ hχU
      ((J).isClosed_boundary (n := ∞) (by simp)).measurableSet
  have hKs (x : M) (a b : TangentSpace J x) : K x a b = K x b a := by
    simp only [K, cutoffTensor, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, kL]
    rw [contactLieTensor_symm g c w Dw x a b]
    ring
  have hKL : SymmetricL2 K := symmetricL2_of_weakGaugeBy hK hKs
  refine ⟨⟨fun x a b => ?_, fun p i j => ?_⟩, ?_⟩
  · change (k x - K x) a b = (k x - K x) b a
    rw [show (k x - K x) a b = k x a b - K x a b by rfl,
      show (k x - K x) b a = k x b a - K x b a by rfl, hk.1 x a b, hKL.1 x a b]
  · exact (hk.2 p i j).sub (hKL.2 p i j)
  · have hpatch : Patch (m + 1) ((J).boundary M) := ⟨hb, Subset.rfl, by
      rw [show (Subtype.val : (J).boundary M → M) ⁻¹' ((J).boundary M) = univ from
        eq_univ_of_forall Subtype.property]
      exact isOpen_univ⟩
    have hsup (u : M → ℝ) : Supported (n := m + 1) ((J).boundary M) u := fun x _ => x.property
    obtain ⟨Du, Dv, hDu, hDv, hs⟩ := variation_split_field_aux hμ hpatch hKL hK hu.1 hv.1
      (hsup _) (hsup _)
    rw [laplaceSol_pairing_H1Zero hμ hβ hv hDu, laplaceSol_pairing_H1Zero hμ hη hu hDv] at hs
    have hy (x : M) (u : M → ℝ) : T1Form.Xu u Y x = χ x * T1Form.Xu u X x := by
      unfold T1Form.Xu Y
      exact map_smul (mfderiv J Rr u x) _ _
    have hE : ∀ x, η x * T1Form.Xu v Y x = η x * T1Form.Xu v X x := by
      intro x
      by_cases hx : x ∈ tsupport η
      · rw [hy, hη1 hx, Pi.one_apply, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hB : ∀ x, β x * T1Form.Xu u Y x = β x * T1Form.Xu u X x := by
      intro x
      by_cases hx : x ∈ tsupport β
      · rw [hy, hβ1 hx, Pi.one_apply, one_mul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_neg,
      ← Complex.ofReal_sub] at hs
    have hE' := integral_congr_ae (μ := μ) (.of_forall hE)
    have hB' := integral_congr_ae (μ := μ) (.of_forall hB)
    have hp := Complex.ofReal_injective hs
    rw [hB', hE'] at hp
    have hint (L : Tensor (m + 1) M) (hL : SymmetricL2 L) :
        Integrable (fun x => variation g L u v x) μ :=
      (hμ.memLp_two_of_localL2 (fun p => T1Form.localL2_variation g hL hu.1 hv.1 p)).integrable (by norm_num)
    have hvar (x : M) :
        variation g (fun x => k x - K x) u v x = variation g k u v x - variation g K u v x := by
      unfold variation
      simp only [_root_.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have hηL : MemLp η 2 μ := hη.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace η)
    have hβL : MemLp β 2 μ := hβ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace β)
    have huL : MemLp (fun x => (T1Form.Xu u Y x : ℂ)) 2 μ :=
      hμ.memLp_two_of_localL2 fun p => (hDu p).1
    have hvL : MemLp (fun x => (T1Form.Xu v Y x : ℂ)) 2 μ :=
      hμ.memLp_two_of_localL2 fun p => (hDv p).1
    have hDuL : MemLp (T1Form.Xu u Y) 2 μ := huL.re
    have hDvL : MemLp (T1Form.Xu v Y) 2 μ := hvL.re
    have hηI : Integrable (fun x => η x * T1Form.Xu v X x) μ :=
      (hηL.integrable_mul hDvL).congr (.of_forall hE)
    have hβI : Integrable (fun x => β x * T1Form.Xu u X x) μ :=
      (hβL.integrable_mul hDuL).congr (.of_forall hB)
    change (∫ x, variation g (fun x => k x - K x) u v x ∂μ) =
      (∫ x, variation g k u v x ∂μ) +
        ∫ x, η x * T1Form.Xu v X x + β x * T1Form.Xu u X x ∂μ
    rw [integral_add hηI hβI]
    simp only [hvar, integral_sub (hint k hk) (hint K hKL)]
    rw [hp]
    ring

end Pairing

section BoundaryRegularity

open LocalCalderon.G6 LocalCalderon.G7

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

private theorem contact_partialD_zero_off_support {φ : E (m + 1) → ℝ} {y : E (m + 1)}
    (hy : y ∉ tsupport φ) (i : Fin (m + 1)) : partialD i φ y = 0 := by
  have hh : φ =ᶠ[𝓝 y] (0 : E (m + 1) → ℝ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  unfold partialD
  rw [hh.fderiv_eq]
  simp

/-- Weak Dirichlet solutions are smooth up to the boundary wherever their source
vanishes almost everywhere. The original source need only be locally integrable. -/
theorem contact_homogeneous_chart {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u F : M → ℂ} {Du : Form (m + 1) M}
    (hu : WeakDirichlet g μ 0 0 u Du F)
    {V : Set M} (hV : IsOpen V) (hF : F =ᵐ[μ.restrict V] 0) (p : M) {z : E (m + 1)}
    (hz : z ∈ (extChartAt J p).target) (hzV : (extChartAt J p).symm z ∈ V) :
    ∃ r > 0, Metric.ball z r ∩ range J ⊆
        (extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' V ∧
      ∃ w : E (m + 1) → ℂ,
        ContDiffOn ℝ ∞ w (Metric.ball z r ∩ range J) ∧
        (∀ᵐ y ∂volume.restrict (Metric.ball z r ∩ range J),
          u ((extChartAt J p).symm y) = w y) ∧
        ∀ i : Fin (m + 1), ∀ᵐ y ∂volume.restrict (Metric.ball z r ∩ range J),
          Du ((extChartAt J p).symm y) (frame p y i) = dpart i w y := by
  set e := extChartAt J p
  have heR : e.target ⊆ range J := extChartAt_target_subset_range (I := J) p
  have heT : RelOpen e.target := by
    obtain ⟨O, hO, he⟩ := extChartAt_target_eq_inter (m := m) p
    exact ⟨O, hO, he⟩
  have hrel : RelOpen (e.target ∩ e.symm ⁻¹' V) := by
    simpa only [union_empty] using T1Div.relOpen_inter_preimage heT (continuousOn_extChartAt_symm (I := J) p)
      hV (X := ∅) isOpen_empty
  obtain ⟨O, hO, heO⟩ := hrel
  have hs : O ∩ range J ⊆ e.target := fun y hy => (heO.symm ▸ hy).1
  have hyV : ∀ y ∈ O ∩ range J, e.symm y ∈ V := fun y hy => (heO.symm ▸ hy).2
  have hp0 : z ∈ O ∩ range J := by
    rw [← heO]
    exact ⟨hz, hzV⟩
  have hm : MeasurableSet (O ∩ range J) :=
    hO.measurableSet.inter (ModelWithCorners.isClosed_range J).measurableSet
  have hFc : ∀ᵐ y ∂volume.restrict (O ∩ range J), F (e.symm y) = 0 := by
    have hh := (hμ.ae_iff_chart p (fun x => x ∈ V → F x = 0)).1
      (ae_restrict_of_ae ((ae_restrict_iff' hV.measurableSet).1 hF))
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hh, ae_restrict_mem hm] with y hy hy'
    exact hy (hyV y hy')
  obtain ⟨hU₀, hD₀, hb₀⟩ := hu.1 p
  let U := fun y => u (e.symm y)
  let D := fun i y => Du (e.symm y) (frame p y i)
  have hU : LocalL2 (O ∩ range J) U := T1Div.localL2_mono hU₀ hs
  have hD : ∀ i, WeakPartial (O ∩ range J) i U (D i) := fun i =>
    ⟨T1Div.localL2_mono (hD₀ i).1 hs, (hD₀ i).2.mono (interior_mono hs)⟩
  have hb : ByParts (O ∩ range J) 0 U (D 0) := by
    intro φ hφ hφc hφs
    have hEq := hb₀ φ hφ hφc (hφs.trans hs)
    change (∫ y in e.target, partialD 0 φ y • U y) = -(∫ y in e.target, φ y • D 0 y) at hEq
    have hv (y : E (m + 1)) (hy : y ∈ e.target) (hy' : y ∉ O ∩ range J) :
        y ∉ tsupport φ := fun h => hy' (hφs ⟨h, heR hy⟩)
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun y => partialD 0 φ y • U y) (measurableSet_extChartAt_target p) hs
      (fun y hy => by rw [contact_partialD_zero_off_support (hv y hy.1 hy.2), zero_smul]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun y => φ y • D 0 y) (measurableSet_extChartAt_target p) hs
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (hv y hy.1 hy.2), zero_smul])] at hEq
    exact hEq
  let Jd := fun y => Real.sqrt (coeff g p y).det
  let gi := fun y => (coeff g p y)⁻¹
  have hJd : ContDiffOn ℝ ∞ Jd (O ∩ range J) := (sqrtDet_contDiffOn g p).mono hs
  have hgi : ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) (O ∩ range J) :=
    fun i j => (coeffInv_contDiffOn g p i j).mono hs
  have heq : ∀ φ : E (m + 1) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O ∩ range J → (∀ y ∈ tsupport φ, 0 < y 0) →
      ∫ y in O ∩ range J, (Jd y : ℂ) *
        (∑ i, ∑ j, (gi y i j : ℂ) * D i y * fderiv ℝ φ y (axis j)) = 0 := by
    intro φ hφ hc hφs hP
    have h := chart_weakEq hμ hu.2 p hφ hc (hφs.trans hs) hP
    have ht (y : E (m + 1)) (_ : y ∈ e.target) (hy : y ∉ O ∩ range J) :
        y ∉ tsupport φ := fun hh => hy (hφs hh)
    have hd (y : E (m + 1)) (hy : y ∉ tsupport φ) : fderiv ℝ φ y = 0 := by
      have hh : φ =ᶠ[𝓝 y] (0 : E (m + 1) → ℂ) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hy] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      rw [hh.fderiv_eq]
      simp
    change ∫ y in e.target, chartInt g 0 0 u Du p φ y =
      ∫ y in e.target, (Jd y : ℂ) * (F (e.symm y) * φ y) at h
    have hl : ∀ y, chartInt g 0 0 u Du p φ y =
        (Jd y : ℂ) * (∑ i, ∑ j, (gi y i j : ℂ) * D i y * fderiv ℝ φ y (axis j)) := by
      intro y
      have hzero (i : Fin (m + 1)) : (0 : Form (m + 1) M) (e.symm y) (frame p y i) = 0 := rfl
      unfold chartInt
      simp only [Pi.zero_apply, zero_mul, add_zero]
      apply congrArg (fun t : ℂ => (Jd y : ℂ) * t)
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      erw [hzero i]
      simp only [mul_zero, zero_mul, add_zero, sub_zero]
      rfl
    simp_rw [hl] at h
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target p) hs
      (fun y hy => by rw [hd y (ht y hy.1 hy.2)]; simp),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_extChartAt_target p) hs
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (ht y hy.1 hy.2), mul_zero, mul_zero])] at h
    rw [h]
    trans ∫ _ : E (m + 1) in O ∩ range J, (0 : ℂ)
    · apply integral_congr_ae
      filter_upwards [hFc] with y hy
      simp [hy]
    · simp
  have hz : LocalL2 (O ∩ range J) (0 : E (m + 1) → ℂ) := fun K _ _ => MemLp.zero
  have hcco (j : Fin (m + 1)) : cco Jd gi 0 j = 0 := by
    funext y
    simp [cco]
  have hf := (forcing_eq hO hU hD (Jd := Jd) (gi := gi)
    (α := 0) (Q := 0) (Fc := 0) hJd hgi (fun _ => contDiffOn_const)
    (by
      intro K hK hc
      have hh : (fun y => (0 : E (m + 1) → ℂ) y * U y) = 0 := by funext y; simp
      rw [hh]
      exact hz K hK hc)
    hz (by simpa using heq)).2
  obtain ⟨r, hr, hrO, w, hw, huW⟩ := core_smooth hO hU hD hb
    (a := fun y => Jd y • Matrix.transpose (gi y))
    (fun i j => by simpa [Matrix.smul_apply, Matrix.transpose_apply] using hJd.mul (hgi j i))
    (fun y hy => ((coeff_posDef g p (hs hy)).inv.transpose).smul
      (Real.sqrt_pos.2 (coeff_det_pos g p (hs hy))))
    (f := 0) (β := 0) (c := 0) contDiffOn_const (fun _ => contDiffOn_const) contDiffOn_const
    (by
      intro φ hφ hc hsφ
      have he := hf φ hφ hc hsφ
      simpa [forcing, zco, hcco, dpart, fderivWithin_zero, Matrix.smul_apply, Matrix.transpose_apply] using he)
    hp0
  refine ⟨r, hr, ?_, w, hw, huW, fun i => deriv_ae_eq hD hrO hw huW i⟩
  rw [heO]
  exact inter_subset_inter hrO Subset.rfl

/-- Essential boundedness of the jet in a neighborhood within a fixed chart. -/
private theorem contact_chart_jet_locally_bounded
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u F : M → ℂ} {Du : Form (m + 1) M} (hu : WeakDirichlet g μ 0 0 u Du F)
    {V : Set M} (hV : IsOpen V) (hF : F =ᵐ[μ.restrict V] 0) (p : M)
    {x : M} (hx : x ∈ (extChartAt J p).source) (hxV : x ∈ V) :
    ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ ∃ C : ℝ,
      ∀ᵐ y ∂μ.restrict N, ‖jetAt p u Du y‖ ≤ C := by
  set e := extChartAt J p
  obtain ⟨r, hr, hrT, w, hw, huw, hdw⟩ :=
    contact_homogeneous_chart hμ hu hV hF p (e.map_source hx)
      (by rwa [e.left_inv hx])
  let T := Metric.ball (e x) r ∩ range J
  let K := Metric.closedBall (e x) (r / 2) ∩ range J
  let N := e.source ∩ e ⁻¹' Metric.ball (e x) (r / 2)
  have hKT : K ⊆ T := inter_subset_inter
    (Metric.closedBall_subset_ball (by linarith)) Subset.rfl
  have hcK : IsCompact K := (isCompact_closedBall _ _).inter_right (ModelWithCorners.isClosed_range J)
  have hN : IsOpen N := (continuousOn_extChartAt (I := J) p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball
  let v : E (m + 1) → Jet (m + 1) :=
    fun z => WithLp.toLp 2 (fun o => o.elim (w z) (fun i => dpart i w z))
  have hv : ContinuousOn v T := by
    apply (PiLp.continuous_toLp (p := 2) (β := fun _ : Option (Fin (m + 1)) => ℂ)).comp_continuousOn
    apply continuousOn_pi.2
    intro o
    cases o with
    | none => exact hw.continuousOn
    | some i => exact (contDiffOn_dpart ⟨_, Metric.isOpen_ball, rfl⟩ hw i).continuousOn
  obtain ⟨C, hC⟩ := hcK.exists_bound_of_continuousOn (hv.mono hKT)
  have hTeq : ∀ᵐ z ∂volume.restrict T,
      jetAt p u Du (e.symm z) = v z := by
    filter_upwards [huw, ae_all_iff.2 hdw, ae_restrict_mem (Metric.isOpen_ball.measurableSet.inter
      (ModelWithCorners.isClosed_range J).measurableSet)] with z hz hzd hzT
    ext o
    cases o with
    | none => exact hz
    | some i =>
      have hz' : z ∈ e.target := (hrT hzT).1
      change Du (e.symm z) (frame p (e (e.symm z)) i) = dpart i w z
      rw [e.right_inv hz']
      exact hzd i
  have hBall : ∀ᵐ z ∂volume.restrict e.target,
      e (e.symm z) ∈ Metric.ball (e x) (r / 2) → ‖jetAt p u Du (e.symm z)‖ ≤ C := by
    have hh := (ae_restrict_iff'
      (Metric.isOpen_ball.measurableSet.inter (ModelWithCorners.isClosed_range J).measurableSet)).1 hTeq
    filter_upwards [ae_restrict_of_ae hh, ae_restrict_mem (measurableSet_extChartAt_target p)]
      with z hz hzT hb
    rw [e.right_inv hzT] at hb
    have hzK : z ∈ K := ⟨Metric.ball_subset_closedBall hb, extChartAt_target_subset_range p hzT⟩
    exact (congrArg norm (hz (hKT hzK))).le.trans (hC z hzK)
  have hMan := (hμ.ae_iff_chart p
    (fun y => e y ∈ Metric.ball (e x) (r / 2) → ‖jetAt p u Du y‖ ≤ C)).2 hBall
  refine ⟨N, hN, ⟨hx, Metric.mem_ball_self (by positivity)⟩, C, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hMan,
    ae_restrict_mem hN.measurableSet] with y hy hyN
  exact hy hyN.2

/-- On a compact set away from the source the energy jet is essentially bounded,
including at points of the manifold boundary. -/
theorem contact_compact_jet_bounded [CompactSpace M]
    (a : FinAtlas (m + 1) M) {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u F : M → ℂ} {Du : Form (m + 1) M} (hu : WeakDirichlet g μ 0 0 u Du F)
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hF : F =ᵐ[μ.restrict V] 0) :
    ∃ C : ℝ, ∀ᵐ x ∂μ.restrict K, ‖a.jet u Du x‖ ≤ C := by
  classical
  have hpiece (b : Fin a.N) : ∃ C : ℝ,
      ∀ᵐ x ∂μ.restrict (K ∩ a.P b), ‖a.jet u Du x‖ ≤ C := by
    let L := K ∩ a.S b
    have hL : IsCompact L := hK.inter_right (a.isCompact_S b).isClosed
    have hloc (x : M) (hx : x ∈ L) := contact_chart_jet_locally_bounded hμ hu hV hF
      (a.pt b) (a.S_sub_source hx.2) (hKV hx.1)
    choose U hUo hxU B hB using hloc
    let O (x : M) : Set M := if hx : x ∈ L then U x hx else ∅
    have hN (x : M) (hx : x ∈ L) : O x ∈ 𝓝 x := by
      simpa only [O, dite_eq_left hx] using (hUo x hx).mem_nhds (hxU x hx)
    obtain ⟨t, htL, ht⟩ := hL.elim_nhds_subcover O hN
    let C (x : M) := if hx : x ∈ L then |B x hx| else 0
    refine ⟨∑ x ∈ t, C x, ?_⟩
    have hT : ∀ᵐ y ∂μ.restrict (⋃ x ∈ t, O x),
        ‖jetAt (a.pt b) u Du y‖ ≤ ∑ x ∈ t, C x := by
      rw [ae_restrict_biUnion_finset_iff]
      intro x hx
      have hxL := htL x hx
      rw [show O x = U x hxL by simp [O, hxL]]
      filter_upwards [hB x hxL] with y hy
      have hC₁ : B x hxL ≤ C x := by simpa [C, hxL] using le_abs_self (B x hxL)
      exact hy.trans (hC₁.trans (Finset.single_le_sum (f := C)
        (fun z _ => by by_cases hz : z ∈ L <;> simp [C, hz]) hx))
    have hKP := inter_subset_inter_right K (a.P_sub_S b)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (hKP.trans ht) hT,
      ae_restrict_mem (hK.isClosed.measurableSet.inter (a.measurableSet_P b))] with y hy hyP
    have hb : a.idx y = b := hyP.2
    simpa [FinAtlas.jet, FinAtlas.sel, hb] using hy
  choose C hC using hpiece
  have hcover : K = ⋃ b, K ∩ a.P b := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => ⟨a.idx x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
  refine ⟨∑ b, |C b|, ?_⟩
  rw [hcover, ae_restrict_iUnion_iff]
  intro b
  filter_upwards [hC b] with x hx
  exact hx.trans ((le_abs_self _).trans (Finset.single_le_sum
    (f := fun b => |C b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)))

end BoundaryRegularity

section EnergySolver

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

open FinAtlas Matrix
open scoped InnerProductSpace

/-- The Dirichlet inverse with values in the space of first jets. -/
theorem contact_laplace_energyInverse (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} [IsFiniteMeasure μ] (hμ : MetricVolume g μ)
    (hb : ((𝓡∂ (m + 1)).boundary M).Nonempty) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] a.H μ,
      (∀ F : Lp ℂ 2 μ, WeakDirichlet g μ 0 0 (uOf (S F).1) (a.DuOf (S F).1) F) ∧
      ∀ (F : Lp ℂ 2 μ) (u : M → ℂ) (Du : Form (m + 1) M),
        WeakDirichlet g μ 0 0 u Du F →
        (S F).1 =ᵐ[μ] a.jet u Du := by
  have hinj := dirichletInjective_laplace (m + 1) M hμ hb
  obtain ⟨-, hsol, -⟩ := dirichlet_solvable (m + 1) M hμ (T5.smoothForm_zero (M := M))
    (q := 0) MemLp.zero hinj
  obtain ⟨Λ, hc⟩ := a.exists_coeffs g (μ := μ) (T5.smoothForm_zero (M := M))
    (q := 0) MemLp.zero
  have hG : ∀ x i j, |a.Gm g x i j| ≤ Λ := fun x i j => (hc.hΛ x i j).2.1
  let w : a.H μ → Lp ℂ 2 μ := fun b =>
    ((Lp.memLp (KH a μ b)).star : MemLp (fun x => star ((KH a μ b : M → ℂ) x)) 2 μ).toLp _
  let Lf : a.H μ → Lp ℂ 2 μ →L[ℂ] ℂ := fun b => innerSL ℂ (w b)
  have hLf : ∀ b (F : Lp ℂ 2 μ), Lf b F = ellF a μ (Lp.memLp F) b := by
    intro b F
    rw [ellF_apply]
    show inner ℂ (w b) F = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (((Lp.memLp (KH a μ b)).star : MemLp
      (fun x => star ((KH a μ b : M → ℂ) x)) 2 μ)), coeFn_KH (𝒜 := a) (μ := μ) b] with x h1 h2
    rw [h1, Pi.star_apply, h2]
    simp [RCLike.inner_apply, mul_comm]
  have hjet (F : Lp ℂ 2 μ) (z : a.H μ) (hz : ∀ b, hc.BH z b = Lf b F) :
      WeakDirichlet g μ 0 0 (uOf z.1) (a.DuOf z.1) F := by
    refine ⟨a.h1Zero_of_mem_H hμ hG z.2, fun v hv hvb => ?_⟩
    let v' : testSub m M := ⟨v, hv, hvb⟩
    rw [← hc.BH_ι z v', hz, hLf, ellF_ι]
  have hinj' (z : a.H μ) (hz : ∀ b, hc.BH z b = 0) : z = 0 := by
    have h0 := hjet 0 z (fun b => by rw [hz, map_zero])
    have h0' : WeakDirichlet g μ 0 0 (uOf z.1) (a.DuOf z.1) 0 := by
      refine ⟨h0.1, fun v hv hvb => (h0.2 v hv hvb).trans ?_⟩
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
      change (0 : Lp ℂ 2 μ) x * v x = (0 : ℂ) * v x
      rw [show (0 : Lp ℂ 2 μ) x = (0 : ℂ) from hx]
    exact Subtype.ext (a.eq_zero_of_mem_H hμ hG z.2 (hinj _ _ h0'))
  have hasJet (F : Lp ℂ 2 μ) (u : M → ℂ) (Du : Form (m + 1) M)
      (hu : WeakDirichlet g μ 0 0 u Du F) :
      ∃ z : a.H μ, (z.1 : M → Jet (m + 1)) =ᵐ[μ] a.jet u Du ∧
        ∀ b, hc.BH z b = Lf b F := by
    obtain ⟨z, hzH, hza⟩ := a.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1)
      (SmoothDens.smoothDensity g hμ) hu.1
    refine ⟨⟨z, hzH⟩, hza, fun b => ?_⟩
    have hh := H_ext a μ (hc.BH ⟨z, hzH⟩).continuous (ellF a μ (Lp.memLp F)).continuous
      (fun v => by
        rw [hc.BH_apply, ← greenPair_of_ae ⟨z, hzH⟩ hza v, hu.2 v v.2.1 v.2.2, ellF_ι])
    rw [hLf]
    exact congrFun hh b
  have hsurj (F : Lp ℂ 2 μ) : ∃ z : a.H μ, ∀ b, hc.BH z b = Lf b F := by
    obtain ⟨u, Du, hu⟩ := hsol F (Lp.memLp F)
    obtain ⟨z, -, hz⟩ := hasJet F u Du hu
    exact ⟨z, hz⟩
  obtain ⟨C, hC⟩ := G11.abstract_bound hc.BH Lf hinj' hsurj
  choose s hs using hsurj
  have uniq (F : Lp ℂ 2 μ) (z : a.H μ) (hz : ∀ b, hc.BH z b = Lf b F) : z = s F := by
    apply sub_eq_zero.mp (hinj' (z - s F) (fun b => ?_))
    rw [map_sub]
    change hc.BH z b - hc.BH (s F) b = 0
    rw [hz, hs, sub_self]
  let S : Lp ℂ 2 μ →ₗ[ℂ] a.H μ :=
    { toFun := s
      map_add' := fun F G => (uniq (F + G) (s F + s G) (fun b => by
        rw [map_add]
        change hc.BH (s F) b + hc.BH (s G) b = Lf b (F + G)
        rw [hs, hs, map_add])).symm
      map_smul' := fun c F => (uniq (c • F) (c • s F) (fun b => by
        rw [map_smul]
        change c • hc.BH (s F) b = Lf b (c • F)
        rw [hs, map_smul])).symm }
  let S' := S.mkContinuous C (fun F => hC F (s F) (hs F))
  refine ⟨S', fun F => hjet F (s F) (hs F), fun F u Du hu => ?_⟩
  obtain ⟨z, hza, hz⟩ := hasJet F u Du hu
  change ((s F).1 : M → Jet (m + 1)) =ᵐ[μ] a.jet u Du
  rwa [← uniq F z hz]

private theorem contact_ae_norm_le_top {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {ν : Measure α} (b : Lp H ⊤ ν) : ∀ᵐ x ∂ν, ‖b x‖ ≤ ‖b‖ := by
  have hh := ae_le_eLpNormEssSup (f := (b : α → H)) (μ := ν)
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable b), ← Lp.eNorm_def] at hh
  filter_upwards [hh] with x hx
  simpa only [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hx

/-- A bounded map into L² whose values lie in L∞ has bounded L∞ norm on a finite measure space. -/
private theorem contact_Lp_top_bound {α H E₀ : Type*} [MeasurableSpace α]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [CompleteSpace E₀]
    {ν : Measure α} [IsFiniteMeasure ν] (R : E₀ →L[ℂ] Lp H 2 ν)
    (h : ∀ a, MemLp (R a : α → H) ⊤ ν) :
    ∃ L : E₀ →L[ℂ] Lp H ⊤ ν, ∀ a, (L a : α → H) =ᵐ[ν] (R a : α → H) := by
  let Lift : E₀ →ₗ[ℂ] Lp H ⊤ ν :=
    { toFun := fun a => (h a).toLp (R a)
      map_add' := fun a b => by
        apply Lp.ext
        filter_upwards [(h (a + b)).coeFn_toLp, (h a).coeFn_toLp, (h b).coeFn_toLp,
          Lp.coeFn_add (R a) (R b), Lp.coeFn_add ((h a).toLp _) ((h b).toLp _)] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, map_add, h₄, Pi.add_apply, Pi.add_apply, h₂, h₃]
      map_smul' := fun c a => by
        apply Lp.ext
        filter_upwards [(h (c • a)).coeFn_toLp, (h a).coeFn_toLp, Lp.coeFn_smul c (R a),
          Lp.coeFn_smul c ((h a).toLp _)] with x h₁ h₂ h₃ h₄
        rw [h₁, RingHom.id_apply, h₄, map_smul, h₃, Pi.smul_apply, Pi.smul_apply, h₂] }
  let h₂ (b : Lp H ⊤ ν) := (Lp.memLp b).mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ from le_top)
  let Inc₀ : Lp H ⊤ ν →ₗ[ℂ] Lp H 2 ν :=
    { toFun := fun b => (h₂ b).toLp b
      map_add' := fun a b => by
        apply Lp.ext
        filter_upwards [(h₂ (a + b)).coeFn_toLp, (h₂ a).coeFn_toLp, (h₂ b).coeFn_toLp,
          Lp.coeFn_add a b, Lp.coeFn_add ((h₂ a).toLp _) ((h₂ b).toLp _)] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, h₄, Pi.add_apply, Pi.add_apply, h₂, h₃]
      map_smul' := fun c a => by
        apply Lp.ext
        filter_upwards [(h₂ (c • a)).coeFn_toLp, (h₂ a).coeFn_toLp, Lp.coeFn_smul c a,
          Lp.coeFn_smul c ((h₂ a).toLp _)] with x h₁ h₂ h₃ h₄
        rw [h₁, RingHom.id_apply, h₄, h₃, Pi.smul_apply, Pi.smul_apply, h₂] }
  let Inc := Inc₀.mkContinuous ((measureUnivNNReal ν : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹) (fun b => by
    apply Lp.norm_le_of_ae_bound (norm_nonneg b)
    filter_upwards [(h₂ b).coeFn_toLp, contact_ae_norm_le_top b] with x hx hy
    change ‖((h₂ b).toLp b) x‖ ≤ ‖b‖
    rwa [hx])
  have hInj : Function.Injective Inc := by
    intro a b hab
    apply Lp.ext
    exact ((h₂ a).coeFn_toLp).symm.trans
      ((show ((h₂ a).toLp a : α → H) =ᵐ[ν] ((h₂ b).toLp b : α → H) by change (Inc a : α → H) =ᵐ[ν] (Inc b : α → H); rw [hab]).trans
        ((h₂ b).coeFn_toLp))
  have hL (a : E₀) : Inc (Lift a) = R a := by
    apply Lp.ext
    exact (h₂ (Lift a)).coeFn_toLp.trans (h a).coeFn_toLp
  have hGraph : IsClosed (Lift.graph : Set (E₀ × Lp H ⊤ ν)) := by
    convert isClosed_eq (Inc.continuous.comp continuous_snd) (R.continuous.comp continuous_fst)
      using 1
    ext ⟨a, b⟩
    simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Function.comp_apply, mem_ofPred_eq]
    rw [← hL a, hInj.eq_iff, eq_comm]
  let Lift' : E₀ →L[ℂ] Lp H ⊤ ν := ⟨Lift, LinearMap.continuous_of_isClosed_graph Lift hGraph⟩
  exact ⟨Lift', fun a => (h a).coeFn_toLp⟩

/-- The subspace of sources that vanish almost everywhere on a prescribed set. -/
def contactSources {A : Type*} [MeasurableSpace A] (ν : Measure A) (V : Set A) :
    Submodule ℂ (Lp ℂ 2 ν) :=
  (LpToLpRestrictCLM A ℂ ℂ ν 2 V : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 (ν.restrict V)).ker

omit [ConnectedSpace M] in
/-- The energy inverse with values in essentially bounded jets on a compact set
disjoint from the Dirichlet source. -/
theorem contact_energyInverse_jet_top (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) [IsFiniteMeasure μ]
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ) (hS : ∀ F : Lp ℂ 2 μ,
      WeakDirichlet g μ 0 0 (uOf (S F).1) (a.DuOf (S F).1) F)
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ L : contactSources μ V →L[ℂ] Lp (Jet (m + 1)) ⊤ (μ.restrict K), ∀ F,
      (L F : M → Jet (m + 1)) =ᵐ[μ.restrict K] ((S F.1).1 : M → Jet (m + 1)) := by
  let B := contactSources μ V
  let : IsClosed (B : Set (Lp ℂ 2 μ)) := (LpToLpRestrictCLM M ℂ ℂ μ 2 V).isClosed_ker
  let : CompleteSpace B := IsClosed.completeSpace_coe
  let R := (LpToLpRestrictCLM M (Jet (m + 1)) ℂ μ 2 K).comp
    ((a.H μ).subtypeL.comp (S.comp B.subtypeL))
  have hR (F : B) : (R F : M → Jet (m + 1)) =ᵐ[μ.restrict K] ((S F.1).1 : M → Jet (m + 1)) :=
    LpToLpRestrictCLM_coeFn ℂ K (S F.1).1
  have h (F : B) : MemLp (R F : M → Jet (m + 1)) ⊤ (μ.restrict K) := by
    have hF : (F.1 : M → ℂ) =ᵐ[μ.restrict V] 0 :=
      (LpToLpRestrictCLM_eq_zero_iff (𝕜 := ℂ) V F.1).1 F.2
    obtain ⟨C, hC⟩ := contact_compact_jet_bounded a hμ (hS F.1) hV hK hKV hF
    apply MemLp.of_bound (Lp.aestronglyMeasurable (R F)) C
    filter_upwards [hR F, hC] with x hx hy
    rwa [hx, ← a.jet_of (S F.1).1 x]
  obtain ⟨L, hL⟩ := contact_Lp_top_bound R h
  exact ⟨L, fun F => (hL F).trans (hR F)⟩

omit [ConnectedSpace M] in
/-- A quantitative form of the essentially bounded jet estimate. -/
theorem contact_energyInverse_jet_bound (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) [IsFiniteMeasure μ]
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ) (hS : ∀ F : Lp ℂ 2 μ,
      WeakDirichlet g μ 0 0 (uOf (S F).1) (a.DuOf (S F).1) F)
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ C : ℝ, ∀ F : Lp ℂ 2 μ, F =ᵐ[μ.restrict V] 0 →
      ∀ᵐ x ∂μ.restrict K, ‖(S F).1 x‖ ≤ C * ‖F‖ := by
  obtain ⟨L, hL⟩ := contact_energyInverse_jet_top a hμ S hS hV hK hKV
  refine ⟨‖L‖, fun F hF => ?_⟩
  let f : contactSources μ V := ⟨F, (LpToLpRestrictCLM_eq_zero_iff (𝕜 := ℂ) V F).2 hF⟩
  filter_upwards [contact_ae_norm_le_top (L f), hL f] with x hx hfx
  rw [← hfx]
  exact hx.trans (L.le_opNorm f)

/-- Coordinate coefficients of the variation in the finite atlas used by the
energy space. The value component of a first jet does not enter the variation. -/
def contactAtlasVariation (a : FinAtlas (m + 1) M) (g : Metric (m + 1) M)
    (k : Tensor (m + 1) M) (x : M) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  let p := a.sel x
  let y := extChartAt (𝓡∂ (m + 1)) p x
  contactVariation (coeff g p y) (fun i j => tensorCoeff k p i j y)

omit [CompactSpace M] [ConnectedSpace M] in
theorem contactAtlasVariation_memLp (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k) (i j : Fin (m + 1)) :
    MemLp (fun x => contactAtlasVariation a g k x i j) 2 μ := by
  let chart (p : M) (y : E (m + 1)) :=
    contactVariation (coeff g p y) (fun i j => tensorCoeff k p i j y)
  have hchart (p : M) : LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target (fun y => chart p y i j) := by
    have hc := T1Form.continuousOn_inv_coeff g p
    have htrace : LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
        (fun y => ∑ r, ∑ s, (coeff g p y)⁻¹ r s * tensorCoeff k p s r y) :=
      LocalL2.sum _ fun r _ => LocalL2.sum _ fun s _ =>
        LocalL2.smul_continuousOn (hc r s) (hk.2 p s r)
    have h₁ := LocalL2.smul_continuousOn ((hc i j).div_const 2) htrace
    have h₂ : LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
        (fun y => ∑ r, ∑ s, (coeff g p y)⁻¹ i s * tensorCoeff k p s r y * (coeff g p y)⁻¹ r j) :=
      LocalL2.sum _ fun r _ => LocalL2.sum _ fun s _ =>
        LocalL2.congr (LocalL2.smul_continuousOn ((hc i s).mul (hc r j)) (hk.2 p s r))
          (fun y _ => by
            change ((coeff g p y)⁻¹ i s * (coeff g p y)⁻¹ r j) * tensorCoeff k p s r y = _
            ring)
    refine LocalL2.congr (h₁.sub h₂) fun y _ => ?_
    let A := (coeff g p y)⁻¹
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun i j => tensorCoeff k p i j y
    have hM (a b : Fin (m + 1)) : (A * B) a b = ∑ s, A a s * B s b := Matrix.mul_apply
    have htr : (A * B).trace = ∑ r, ∑ s, A r s * B s r :=
      Finset.sum_congr rfl fun r _ => hM r r
    have hprod : (A * B * A) i j = ∑ r, ∑ s, A i s * B s r * A r j := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [hM, Finset.sum_mul]
    change (A i j / 2) * (∑ r, ∑ s, A r s * B s r) -
      (∑ r, ∑ s, A i s * B s r * A r j) = contactVariation (coeff g p y) B i j
    unfold contactVariation
    change _ = ((A * B).trace / 2) * A i j - (A * B * A) i j
    rw [htr, hprod]
    ring
  let W (b : Fin a.N) := a.P b
  have hW (b : Fin a.N) : MemLp (fun x => contactAtlasVariation a g k x i j) 2 (μ.restrict (W b)) := by
    let p := a.pt b
    let e := extChartAt (𝓡∂ (m + 1)) p
    have h₀ := hchart p (a.K b) (a.K_sub b) (a.isCompact_K b)
    have h₁ : MemLp (fun x => chart p (e x) i j) 2 (μ.restrict (a.S b)) :=
      hμ.memLp_restrict_chart p (a.isCompact_K b) (a.K_sub b)
        (h₀.ae_eq (ae_restrict_of_forall_mem (a.isCompact_K b).measurableSet
          fun y hy => by change chart p y i j = chart p (e (e.symm y)) i j; erw [e.right_inv (a.K_sub b hy)]))
    apply (h₁.mono_measure (Measure.restrict_mono (a.P_sub_S b) le_rfl)).ae_eq
    filter_upwards [ae_restrict_mem (a.measurableSet_P b)] with x hx
    have hb : a.idx x = b := hx
    simp [contactAtlasVariation, FinAtlas.sel, hb, chart, e, p]
  have hcover : (⋃ b ∈ Finset.univ, W b) = (univ : Set M) := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.2 ⟨a.idx x, mem_iUnion.2 ⟨Finset.mem_univ _, rfl⟩⟩
  simpa only [hcover, Measure.restrict_univ] using memLp_biUnion W hW Finset.univ

omit [CompactSpace M] [ConnectedSpace M] in
/-- The finite-atlas matrix gives the usual variation on smooth real solutions. -/
theorem contactAtlasVariation_pair (a : FinAtlas (m + 1) M) (g : Metric (m + 1) M)
    (k : Tensor (m + 1) M) (hk : ∀ x v w, k x v w = k x w v) (u v : M → ℝ) (x : M) :
    let b (f : M → ℝ) (i : Fin (m + 1)) :=
      (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (fr (a.sel x) x i))
    variation g k u v x = dotProduct (b u) (contactAtlasVariation a g k x *ᵥ b v) := by
  let p := a.sel x
  let e := extChartAt (𝓡∂ (m + 1)) p
  let y := e x
  let L := frameMatrix p y
  let G := gram g x
  let K := T1Form.kmat k x
  let d (f : M → ℝ) (i : Fin (m + 1)) :=
    (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (basisAt x i))
  let b (f : M → ℝ) (i : Fin (m + 1)) :=
    (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (fr p x i))
  have hx : x ∈ e.source := a.sel_source x
  have hL : IsUnit L.det := isUnit_det_frameMatrix p (e.map_source hx)
  have hg : coeff g p y = Lᵀ * G * L := by
    unfold G
    rw [← e.left_inv hx]
    exact coeff_eq g p y
  have hk' : (fun i j => tensorCoeff k p i j y) = Lᵀ * K * L := by
    unfold K
    rw [← e.left_inv hx]
    exact T1Form.tensorCoeff_eq k p y
  have hb (f : M → ℝ) : b f = Lᵀ *ᵥ d f := by
    funext i
    unfold b
    change (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x) (frame p y i) = _
    have he := frame_eq_sum p y i
    change (show E (m + 1) from frame p y i) =
      ∑ j, L j i • (show E (m + 1) from basisAt (e.symm y) j) at he
    rw [e.left_inv hx] at he
    have he' : (frame p y i : TangentSpace (𝓡∂ (m + 1)) x) =
        ∑ j, L j i • basisAt x j := he
    rw [he']
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, map_smul, d]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hkT : Kᵀ = K := by ext i j; exact hk _ _ _
  change variation g k u v x =
    dotProduct (b u) (contactVariation (coeff g p y) (fun i j => tensorCoeff k p i j y) *ᵥ b v)
  rw [hb, hb, Matrix.mulVec_transpose L (d u), ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg, hk', contactVariation_change_basis hL hkT]
  exact variation_matrix g k hk u v x

omit [ConnectedSpace M] in
/-- The residual variation paired with two Dirichlet solutions is a bounded
bilinear form when the first source is separated from the residual support. -/
theorem contact_residual_energy_pairing (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) [IsFiniteMeasure μ]
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ) (hS : ∀ F : Lp ℂ 2 μ,
      WeakDirichlet g μ 0 0 (uOf (S F).1) (a.DuOf (S F).1) F)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k)
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ B : contactSources μ V →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ, ∀ F G,
      B F G = ∫ x in K, ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
        ((S F.1).1 x (some i)) * ((S G).1 x (some j)) ∂μ := by
  obtain ⟨L, hL⟩ := contact_energyInverse_jet_top a hμ S hS hV hK hKV
  let ν := μ.restrict K
  let hC (i j : Fin (m + 1)) : MemLp (fun x => (contactAtlasVariation a g k x i j : ℂ)) 2 ν :=
    ((contactAtlasVariation_memLp a hμ hk i j).restrict K).ofReal
  let C (i j : Fin (m + 1)) : Lp ℂ 2 ν := (hC i j).toLp _
  let proj (i : Fin (m + 1)) : Jet (m + 1) →L[ℂ] ℂ := PiLp.proj 2 _ (some i)
  let F₁ (i : Fin (m + 1)) := ((proj i).compLpL ⊤ ν).comp L
  let F₂ (j : Fin (m + 1)) := ((proj j).compLpL 2 ν).comp
    ((LpToLpRestrictCLM M (Jet (m + 1)) ℂ μ 2 K).comp ((a.H μ).subtypeL.comp S))
  let mul := ContinuousLinearMap.mul ℂ ℂ
  let weight (i j : Fin (m + 1)) := (mul.holderL ν 2 ⊤ 2 (C i j)).comp (F₁ i)
  let pair := mul.lpPairing ν 2 2
  let B (i j : Fin (m + 1)) : contactSources μ V →L[ℂ] Lp ℂ 2 μ →L[ℂ] ℂ :=
    ((ContinuousLinearMap.compL ℂ (Lp ℂ 2 μ) (Lp ℂ 2 ν) ℂ).flip (F₂ j)).comp
      (pair.comp (weight i j))
  have h₁ (i : Fin (m + 1)) (F : contactSources μ V) :
      (F₁ i F : M → ℂ) =ᵐ[ν] fun x => (S F.1).1 x (some i) := by
    filter_upwards [(proj i).coeFn_compLpL (L F), hL F] with x hx hy
    change ((proj i).compLpL ⊤ ν (L F)) x = _
    rw [hx, hy]
    rfl
  have h₂ (j : Fin (m + 1)) (G : Lp ℂ 2 μ) :
      (F₂ j G : M → ℂ) =ᵐ[ν] fun x => (S G).1 x (some j) := by
    let T := LpToLpRestrictCLM M (Jet (m + 1)) ℂ μ 2 K (S G).1
    filter_upwards [(proj j).coeFn_compLpL T, LpToLpRestrictCLM_coeFn ℂ K (S G).1] with x hx hy
    change ((proj j).compLpL 2 ν T) x = _
    rw [hx, show T x = (S G).1 x from hy]
    rfl
  have hweighted (i j : Fin (m + 1)) (F : contactSources μ V) :
      (weight i j F : M → ℂ) =ᵐ[ν] fun x => (contactAtlasVariation a g k x i j : ℂ) *
        ((S F.1).1 x (some i)) := by
    filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) mul (C i j) (F₁ i F),
      (hC i j).coeFn_toLp, h₁ i F] with x hx hy hz
    change (mul.holder 2 (C i j) (F₁ i F)) x = _
    rw [hx, show C i j x = (contactAtlasVariation a g k x i j : ℂ) from hy, hz]
    rfl
  have hPair (i j : Fin (m + 1)) (F : contactSources μ V) (G : Lp ℂ 2 μ) :
      B i j F G = ∫ x, (contactAtlasVariation a g k x i j : ℂ) *
        ((S F.1).1 x (some i)) * ((S G).1 x (some j)) ∂ν := by
    change pair (weight i j F) (F₂ j G) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hweighted i j F, h₂ j G] with x hx hy
    change weight i j F x * F₂ j G x = _
    rw [hx, hy]
  refine ⟨∑ i, ∑ j, B i j, fun F G => ?_⟩
  simp only [_root_.sum_apply, hPair]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    exact fun j _ => ((Lp.memLp (weight i j F)).integrable_mul (Lp.memLp (F₂ j G))).congr
      (by filter_upwards [hweighted i j F, h₂ j G] with x hx hy; simp only [Pi.mul_apply, hx, hy])
  · intro i _
    refine integrable_finsetSum _ fun j _ => ?_
    exact ((Lp.memLp (weight i j F)).integrable_mul (Lp.memLp (F₂ j G))).congr
      (by filter_upwards [hweighted i j F, h₂ j G] with x hx hy; simp only [Pi.mul_apply, hx, hy])

end EnergySolver

section SourceLift

open G11
open scoped InnerProductSpace

variable {d : ℕ} [NeZero d] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace d) N] [IsManifold (𝓡∂ d) ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- Bounded lifting of an L² source on a compact part of the contact chart. -/
theorem contact_sourceLift {g : Metric d N} {μ : Measure N} (hμ : MetricVolume g μ)
    (c : CoordPatch d N) {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E d))) :
    ∃ L : Lp ℂ 2 (volume.restrict K) →L[ℂ] Lp ℂ 2 μ, ∀ f,
      (L f : N → ℂ) =ᵐ[μ] Fsrc g c (K.indicator (f : E d → ℂ)) := by
  classical
  obtain ⟨b, hb, hbd⟩ := Fsrc_bound hμ c hK hKU
  let h₁ (f : Lp ℂ 2 (volume.restrict K)) : MemLp (K.indicator (f : E d → ℂ)) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 (Lp.memLp f)
  let h₂ (f : Lp ℂ 2 (volume.restrict K)) : MemLp (Fsrc g c (K.indicator (f : E d → ℂ))) 2 μ :=
    Fsrc_memLp hμ c (h₁ f) (hK.of_isClosed_subset isClosed_closure
      (closure_minimal support_indicator_subset hK.isClosed))
      ((closure_minimal support_indicator_subset hK.isClosed).trans hKU)
  have hInd {f₁ f₂ : E d → ℂ} (h : f₁ =ᵐ[volume.restrict K] f₂) :
      Fsrc g c (K.indicator f₁) =ᵐ[μ] Fsrc g c (K.indicator f₂) := by
    apply Fsrc_ae_congr hμ c
    have hh := (ae_restrict_iff' hK.measurableSet).1 h
    filter_upwards [ae_restrict_of_ae hh] with y hy
    by_cases h : y ∈ K
    · simp only [indicator_of_mem h, hy h]
    · simp only [indicator_of_notMem h]
  let R : Lp ℂ 2 (volume.restrict K) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (h₂ f).toLp _
      map_add' := fun f₁ f₂ => by
        have h := hInd (Lp.coeFn_add f₁ f₂)
        apply Lp.ext
        filter_upwards [(h₂ (f₁ + f₂)).coeFn_toLp, (h₂ f₁).coeFn_toLp, (h₂ f₂).coeFn_toLp,
          Lp.coeFn_add ((h₂ f₁).toLp _) ((h₂ f₂).toLp _), h] with x h₀ h₁ h₂ h₃ h₄
        rw [h₀, h₄, h₃, Pi.add_apply, h₁, h₂]
        have hh : K.indicator ((f₁ : E d → ℂ) + (f₂ : E d → ℂ)) =
            fun y => K.indicator (f₁ : E d → ℂ) y + K.indicator (f₂ : E d → ℂ) y := by
          funext y
          by_cases hy : y ∈ K <;> simp [hy]
        rw [hh]
        have h := congrFun (Fsrc_lin g c (K.indicator (f₁ : E d → ℂ))
          (K.indicator (f₂ : E d → ℂ)) 1 1) x
        simpa only [one_mul, Pi.add_apply] using h
      map_smul' := fun z f => by
        have h := hInd (Lp.coeFn_smul z f)
        apply Lp.ext
        filter_upwards [(h₂ (z • f)).coeFn_toLp, (h₂ f).coeFn_toLp,
          Lp.coeFn_smul z ((h₂ f).toLp _), h] with x h₀ h₁ h₂ h₃
        rw [RingHom.id_apply, h₀, h₃, h₂, Pi.smul_apply, h₁]
        have hh : K.indicator (z • (f : E d → ℂ)) = fun y => z * K.indicator (f : E d → ℂ) y := by
          funext y
          by_cases hy : y ∈ K <;> simp [hy, smul_eq_mul]
        rw [hh]
        have h := congrFun (Fsrc_lin g c 0 (K.indicator (f : E d → ℂ)) 0 z) x
        simpa only [zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] using h }
  have hR (f : Lp ℂ 2 (volume.restrict K)) : ‖R f‖ ≤ b * ‖f‖ := by
    have h0 (y : E d) (hy : y ∉ K) : K.indicator (f : E d → ℂ) y = 0 := indicator_of_notMem hy _
    have hh := hbd _ (h₁ f).aestronglyMeasurable h0
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet] at hh
    change ‖(h₂ f).toLp (Fsrc g c (K.indicator (f : E d → ℂ)))‖ ≤ _
    rw [Lp.norm_def, eLpNorm_congr_ae (h₂ f).coeFn_toLp, Lp.norm_def]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hh).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb])
  exact ⟨R.mkContinuous b hR, fun f => (h₂ f).coeFn_toLp⟩

/-- Identify the complex linear dual of L² by the bilinear integration pairing. -/
theorem contact_bilinearL2Riesz {A : Type*} [MeasurableSpace A] (ν : Measure A) :
    ∃ R : StrongDual ℂ (Lp ℂ 2 ν) →L[ℂ] Lp ℂ 2 ν, ∀ b f,
      b f = ∫ x, R b x * f x ∂ν := by
  let conjS : ℂ →SL[starRingEnd ℂ] ℂ :=
    ⟨(starRingEnd ℂ).toSemilinearMap, Complex.continuous_conj⟩
  let P := conjS.compLpL 2 ν
  let Q := (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let R : StrongDual ℂ (Lp ℂ 2 ν) →L[ℂ] Lp ℂ 2 ν := P.comp Q
  refine ⟨R, fun b f => ?_⟩
  rw [← InnerProductSpace.toDual_symm_apply (x := f) (y := b), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [conjS.coeFn_compLpL (Q b)] with x hx
  rw [RCLike.inner_apply]
  change f x * starRingEnd ℂ (Q b x) = P (Q b) x * f x
  rw [hx]
  exact mul_comm _ _

theorem contact_sourceLift_ext {g : Metric d N} {μ : Measure N} (hμ : MetricVolume g μ)
    (c : CoordPatch d N) {K : Set (E d)} (hK : MeasurableSet K)
    {f : Lp ℂ 2 (volume.restrict K)} {F : N → ℂ}
    (hF : F =ᵐ[μ] Fsrc g c (K.indicator (f : E d → ℂ)))
    {a : E d → ℂ} (ha : f =ᵐ[volume.restrict K] a) (ha₀ : ∀ y ∉ K, a y = 0) :
    F =ᵐ[μ] Fsrc g c a := by
  apply hF.trans (Fsrc_ae_congr hμ c ?_)
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' hK).1 ha)] with y hy
  by_cases h : y ∈ K
  · rw [indicator_of_mem h]
    exact hy h
  · rw [indicator_of_notMem h, ha₀ y h]

theorem contact_sourceLift_zero {g : Metric d N} {μ : Measure N}
    (c : CoordPatch d N) {K : Set (E d)} {V : Set N}
    (hV : MeasurableSet V) (hKV : Disjoint (c.φ '' K) V)
    {f : Lp ℂ 2 (volume.restrict K)} {F : N → ℂ}
    (hF : F =ᵐ[μ] Fsrc g c (K.indicator (f : E d → ℂ))) : F =ᵐ[μ.restrict V] 0 := by
  filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem hV] with x hx hxV
  rw [hx]
  exact Fsrc_zero_off_image (g := g) c (a := K.indicator (f : E d → ℂ))
    (fun y hy => indicator_of_notMem hy _) x (fun hxK => disjoint_left.mp hKV hxK hxV)

end SourceLift

section SmoothSources

open G11

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Ie" => 𝓘(ℝ, E (m + 1))
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

omit [ConnectedSpace M] in
/-- The chartwise weak derivative associated with a given Dirichlet value is unique. -/
theorem contact_H1Zero_form_unique {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {D₁ D₂ : Form (m + 1) M}
    (h₁ : H1Zero u D₁) (h₂ : H1Zero u D₂) : ∀ᵐ x ∂μ, D₁ x = D₂ x := by
  let N (p : M) := (extChartAt J p).source
  have hN (p : M) : ∀ᵐ x ∂μ.restrict (N p), D₁ x = D₂ x := by
    apply (hμ.ae_iff_chart p (fun x => D₁ x = D₂ x)).2
    have hd := ae_all_iff.2 fun i =>
      T1Form.ae_target_of_interior p (((h₁ p).2.1 i).2.ae_eq (((h₂ p).2.1 i).2))
    filter_upwards [hd, ae_restrict_mem (measurableSet_extChartAt_target p)] with y hy hyT
    exact G7.form_eq_of_frame p hyT D₁ D₂ hy
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover N
    (fun p _ => (isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p))
  have hall := (ae_restrict_biUnion_finset_iff N t (fun x => D₁ x = D₂ x)).2 fun p _ => hN p
  rwa [eq_univ_of_univ_subset ht.2, Measure.restrict_univ] at hall

omit [ConnectedSpace M] in
/-- Smooth real solutions are weak Dirichlet solutions with their actual differentials. -/
theorem contact_real_solution_weak {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {η u : M → ℝ} (hη : ContMDiff J Rr ∞ η) (hu : LaplaceSol g μ η u) :
    WeakDirichlet g μ 0 0 (fun x => (u x : ℂ)) (dform (fun x => (u x : ℂ))) (fun x => (η x : ℂ)) := by
  let u' : M → ℂ := fun x => u x
  have hu' : ContMDiff J Cc ∞ u' := Complex.ofRealCLM.contDiff.contMDiff.comp hu.1
  refine ⟨h1Zero_of_smooth hu' (fun x hx => by simp [hu.2.1 hx]), fun v hv hvb => ?_⟩
  have hre : ContMDiff J Rr ∞ (fun x => (v x).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hv
  have him : ContMDiff J Rr ∞ (fun x => (v x).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hv
  rw [T5.greenPair_zero_smooth' hμ hu.1 hv]
  simp_rw [g.symm _ _ (grad g u _)]
  rw [hu.2.2 _ hre (fun x hx => by simp [hvb hx]),
    hu.2.2 _ him (fun x hx => by simp [hvb hx])]
  let := hμ.isFiniteMeasure
  have hi (f : M → ℝ) (hf : Continuous f) : Integrable (fun x => η x * f x) μ :=
    (hη.continuous.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (hi _ hre.continuous).ofReal ((hi _ him.continuous).ofReal.const_mul _)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    push_cast
    have h := congrArg (fun t : ℂ => (η x : ℂ) * t) (Complex.re_add_im (v x))
    linear_combination h

/-- A compactly supported smooth chart test solves the equation with source
given by its transpose image and with the differential of its extension. -/
theorem contact_patch_test_weak {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch (m + 1) M) {ψ : E (m + 1) → ℂ} (hψ : Thm21.Cross.TestFn c.U ψ) :
    MemLp ((patchOp c g 0 0).appT ψ) 2 volume ∧
    MemLp (Fsrc g c ((patchOp c g 0 0).appT ψ)) 2 μ ∧
    WeakDirichlet g μ 0 0 (patchExt c ψ) (dform (patchExt c ψ))
      (Fsrc g c ((patchOp c g 0 0).appT ψ)) := by
  let := hμ.isFiniteMeasure
  obtain ⟨hLp, hF, D, hD⟩ := patch_smooth_test_lift hμ
    (T5.smoothForm_zero (M := M)) (q := 0) MemLp.zero c hψ
  have hD' : WeakDirichlet g μ 0 0 (patchExt c ψ) D (Fsrc g c ((patchOp c g 0 0).appT ψ)) := by
    simpa only [neg_zero] using hD
  have hs : ContMDiff J Cc ∞ (patchExt c ψ) := GP.contMDiff_testFn c hψ.1 hψ.2.1 hψ.2.2
  have hb : EqOn (patchExt c ψ) 0 ((J).boundary M) := by
    intro x hx
    exact GP.testFn_eq_zero c ψ (fun hx' => by
      have hi := c.image_interior (image_mono hψ.2.2 hx')
      exact (disjoint_left.mp (J).disjoint_interior_boundary hi hx).elim)
  have h1 := h1Zero_of_smooth hs hb
  have hEq := contact_H1Zero_form_unique hμ hD'.1 h1
  refine ⟨hLp, hF, h1, fun v hv hvb => ?_⟩
  calc
    greenPair g μ 0 0 (patchExt c ψ) (dform (patchExt c ψ)) v =
        greenPair g μ 0 0 (patchExt c ψ) D v := by
      rw [GP.greenPair_eq, GP.greenPair_eq]
      exact integral_congr_ae (hEq.mono fun x hx => by
        rw [GP.greenIntegrand, ← hx]
        rfl)
    _ = _ := hD'.2 v hv hvb

end SmoothSources

section LocalKernel

open G11 FinAtlas

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] in
private theorem contact_patch_test_dform_zero (c : CoordPatch (m + 1) M)
    {ψ : E (m + 1) → ℂ} (hψ : Thm21.Cross.TestFn c.U ψ)
    {x : M} (hx : x ∉ c.φ '' tsupport ψ) : dform (n := m + 1) (patchExt c ψ) x = 0 := by
  have ht := GP.tsupport_testFn c hψ.2.1 hψ.2.2
  have hn : x ∉ tsupport (patchExt c ψ) := fun h => hx (ht h)
  have he : patchExt c ψ =ᶠ[𝓝 x] (0 : M → ℂ) := by
    filter_upwards [(isClosed_tsupport (patchExt c ψ)).isOpen_compl.mem_nhds hn] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  unfold dform
  rw [he.mfderiv_eq]
  rw [show mfderiv J 𝓘(ℝ, ℂ) (0 : M → ℂ) x = 0 from mfderiv_const]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A compact rectangle with first-variable sources separated from the residual
support carries an L² kernel for the residual variation pairing. -/
theorem contact_residual_rect_kernel (hn : 2 ≤ m + 1) (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) [IsFiniteMeasure μ]
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ)
    (hS : ∀ F : Lp ℂ 2 μ, WeakDirichlet g μ 0 0 (uOf (S F).1) (a.DuOf (S F).1) F)
    (hJet : ∀ (F : Lp ℂ 2 μ) (u : M → ℂ) (Du : Form (m + 1) M),
      WeakDirichlet g μ 0 0 u Du F → (S F).1 =ᵐ[μ] a.jet u Du)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k)
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (c : CoordPatch (m + 1) M) {P Q A : Set (E (m + 1))} {W : Opens (E (m + 1))}
    (hP : IsCompact P) (hQ : IsCompact Q) (hA : IsCompact A)
    (hAW : A ⊆ W) (hWP : (W : Set (E (m + 1))) ⊆ P)
    (hPU : P ⊆ c.U) (hQU : Q ⊆ c.U) (hPV : Disjoint (c.φ '' P) V) :
    ∃ H : Thm21.P (m + 1) → ℂ, MemLp H 2 ((volume.restrict A).prod (volume.restrict Q)) ∧
      ∀ (f g₀ : E (m + 1) → ℂ) (F G : Lp ℂ 2 μ),
        MemLp f 2 (volume.restrict A) → MemLp g₀ 2 (volume.restrict Q) →
        (∀ x ∉ A, f x = 0) → (∀ x ∉ Q, g₀ x = 0) →
        F =ᵐ[μ] Fsrc g c f → G =ᵐ[μ] Fsrc g c g₀ →
        ∫ z, H z * (f z.1 * g₀ z.2) ∂((volume.restrict A).prod (volume.restrict Q)) =
          ∫ x in K, ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
            ((S F).1 x (some i)) * ((S G).1 x (some j)) ∂μ := by
  obtain ⟨L₁, hL₁⟩ := contact_sourceLift hμ c hP hPU
  obtain ⟨L₂, hL₂⟩ := contact_sourceLift hμ c hQ hQU
  let A₁ := L₁.codRestrict (contactSources μ V) fun f =>
    (LpToLpRestrictCLM_eq_zero_iff (𝕜 := ℂ) V (L₁ f)).2
      (contact_sourceLift_zero c hV.measurableSet hPV (hL₁ f))
  obtain ⟨B, hB⟩ := contact_residual_energy_pairing a hμ S hS hk hV hK hKV
  let ν : Measure (E (m + 1)) := volume.restrict Q
  let ρ : Measure (E (m + 1)) := volume.restrict P
  obtain ⟨R, hR⟩ := contact_bilinearL2Riesz ρ
  let pre₀ : (contactSources μ V →L[ℂ] ℂ) →ₗ[ℂ] (Lp ℂ 2 ρ →L[ℂ] ℂ) :=
    { toFun := fun b => b.comp A₁
      map_add' := fun b c => ContinuousLinearMap.ext fun f => rfl
      map_smul' := fun z b => ContinuousLinearMap.ext fun f => rfl }
  let pre : (contactSources μ V →L[ℂ] ℂ) →L[ℂ] (Lp ℂ 2 ρ →L[ℂ] ℂ) :=
    pre₀.mkContinuous ‖A₁‖ (fun (b : contactSources μ V →L[ℂ] ℂ) => by
      change ‖b.comp A₁‖ ≤ ‖A₁‖ * ‖b‖
      exact (b.opNorm_comp_le A₁).trans_eq (mul_comm _ _))
  let post := (R.comp pre).comp B.flip
  let T := post.comp L₂
  have hT (f : Lp ℂ 2 ρ) (b : Lp ℂ 2 ν) :
      B (A₁ f) (L₂ b) = ∫ x, T b x * f x ∂ρ := by
    change pre (B.flip (L₂ b)) f = ∫ x, R (pre (B.flip (L₂ b))) x * f x ∂ρ
    exact hR (pre (B.flip (L₂ b))) f
  let out := (Lp.restrictOfSubsetL (μ := (volume : Measure (E (m + 1)))) (p := 2)
    (F := ℂ) hWP)
  let outC : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 (volume.restrict (W : Set (E (m + 1)))) :=
    ⟨{ toFun := out, map_add' := out.map_add, map_smul' := fun z b => by
        apply Lp.ext
        filter_upwards [Lp.coeFn_restrictOfSubsetL hWP (z • b), Lp.coeFn_restrictOfSubsetL hWP b,
          ae_restrict_of_ae_restrict_of_subset hWP (Lp.coeFn_smul z b), Lp.coeFn_smul z (out b)]
          with x h₁ h₂ h₃ h₄
        change out (z • b) x = (z • out b) x
        rw [h₁, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₂] }, out.continuous⟩
  let T' := outC.comp T
  have ho (b : Lp ℂ 2 ν) : (T' b : E (m + 1) → ℂ) =ᵐ[volume.restrict W] (T b : E (m + 1) → ℂ) :=
    Lp.coeFn_restrictOfSubsetL hWP (T b)
  let L := patchOp c g 0 0
  have hL := patchOp_admissible hμ c (T5.smoothForm_zero (M := M)) (q := 0) MemLp.zero
  have hWU : (W : Set (E (m + 1))) ⊆ c.U := hWP.trans hPU
  have hLw : L.Admissible (W : Set (E (m + 1))) := by
    obtain ⟨h₁, h₂, h₃, z, q, hz, hzn, hq, hq'⟩ := hL
    exact ⟨fun i j => (h₁ i j).mono hWU, fun i => (h₂ i).mono hWU,
      fun K hK hC => h₃ K (hK.trans hWU) hC, z, q, hz.mono hWU, fun x hx => hzn x (hWU hx),
      ⟨fun i j => (hq.1 i j).mono hWU, fun x hx => hq.2 x (hWU hx)⟩, fun x hx => hq' x (hWU hx)⟩
  have ht' (b : Lp ℂ 2 ν) : VeryWeakSol L W (T' b : E (m + 1) → ℂ) 0 := by
    refine ⟨fun C hCW hCc => (Lp.memLp (T' b)).mono_measure (Measure.restrict_mono hCW le_rfl), ?_⟩
    intro ψ hψ hψc hψW
    have hψU : Thm21.Cross.TestFn c.U ψ := ⟨hψ, hψc, hψW.trans (hWP.trans hPU)⟩
    obtain ⟨hL₂, -, hw⟩ := contact_patch_test_weak hμ c hψU
    have hz (x) (hx : x ∉ tsupport ψ) : L.appT ψ x = 0 :=
      (Thm21.Cross.goodOp_appT hL c.U.isOpen).zero ψ hψU x hx
    let f := (hL₂.restrict P).toLp (L.appT ψ)
    have hf := (hL₂.restrict P).coeFn_toLp
    have hfae : (L₁ f : M → ℂ) =ᵐ[μ] Fsrc g c (L.appT ψ) :=
      contact_sourceLift_ext hμ c hP.measurableSet (hL₁ f) hf
        (fun x hx => hz x fun hh => hx (hWP (hψW hh)))
    have hweak : WeakDirichlet g μ 0 0 (patchExt c ψ) (dform (patchExt c ψ)) (L₁ f) := by
      refine ⟨hw.1, fun v hv hvb => (hw.2 v hv hvb).trans (integral_congr_ae ?_)⟩
      exact hfae.symm.mono fun x hx => congrArg (· * v x) hx
    have hJ := ae_restrict_of_ae (s := K) (hJet _ _ _ hweak)
    have hB0 : B (A₁ f) (L₂ b) = 0 := by
      rw [hB]
      trans ∫ _ : M in K, (0 : ℂ) ∂μ
      · apply integral_congr_ae
        filter_upwards [hJ, ae_restrict_mem hK.measurableSet] with x hx hxK
        have hx' : x ∉ c.φ '' tsupport ψ :=
          fun hh => disjoint_left.mp hPV (image_mono (hψW.trans hWP) hh) (hKV hxK)
        have hd := contact_patch_test_dform_zero c hψU hx'
        change ((S (L₁ f)).1 : M → Jet (m + 1)) x =
          a.jet (patchExt c ψ) (dform (patchExt c ψ)) x at hx
        change ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
          ((S (L₁ f)).1 x (some i)) * ((S (L₂ b)).1 x (some j)) = 0
        rw [hx]
        simp [FinAtlas.jet, hd, _root_.zero_apply]
      · simp
    have hzW (x : E (m + 1)) (hx : x ∉ (W : Set (E (m + 1)))) := hz x (fun h => hx (hψW h))
    calc
      ∫ x, T' b x * L.appT ψ x =
          ∫ x in W, T' b x * L.appT ψ x := by
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hzW x hx, mul_zero])
      _ = ∫ x in W, T b x * L.appT ψ x :=
        integral_congr_ae ((ho b).mono fun x hx => congrArg (· * L.appT ψ x) hx)
      _ = ∫ x in P, T b x * L.appT ψ x := by
        symm
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hP.measurableSet hWP
          (fun x hx => by rw [hzW x hx.2, mul_zero])
      _ = ∫ x in P, T b x * f x :=
        integral_congr_ae (hf.symm.mono fun x hx => congrArg (T b x * ·) hx)
      _ = B (A₁ f) (L₂ b) := (hT f b).symm
      _ = ∫ x : E (m + 1), (0 : ℂ) * ψ x := by rw [hB0]; simp
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨H, hH, hHrep⟩ := contact_l2_kernel_of_bounded_homogeneous hn hLw hA hAW ν T' ht'
  refine ⟨H, hH, fun f b F G hf hb hf₀ hb₀ hF hG => ?_⟩
  have hfwhole : MemLp f 2 volume := by
    refine ((memLp_indicator_iff_restrict hA.measurableSet.nullMeasurableSet).2 hf).ae_eq
      (.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hf₀ x hx]
  have hfP := hfwhole.restrict P
  let f' := hfP.toLp f
  let b' := hb.toLp b
  have hF₁ : L₁ f' = F := Lp.ext
    ((contact_sourceLift_ext hμ c hP.measurableSet (hL₁ f') hfP.coeFn_toLp
      (fun y hy => hf₀ y fun hh => hy (hWP (hAW hh)))).trans hF.symm)
  have hF₂ : L₂ b' = G := Lp.ext
    ((contact_sourceLift_ext hμ c hQ.measurableSet (hL₂ b') hb.coeFn_toLp hb₀).trans hG.symm)
  have hbAE : ∀ᵐ x ∂volume.restrict A,
      (∫ y, H (x, y) * b' y ∂ν) = ∫ y, H (x, y) * b y ∂ν :=
    .of_forall fun x => integral_congr_ae (hb.coeFn_toLp.mono fun y hy => congrArg (H (x, y) * ·) hy)
  calc
    ∫ z, H z * (f z.1 * b z.2) ∂((volume.restrict A).prod (volume.restrict Q)) =
        ∫ x in A, (∫ y, H (x, y) * b y ∂ν) * f x := by
      have hI : Integrable (fun z : Thm21.P (m + 1) => H z * (f z.1 * b z.2))
          ((volume.restrict A).prod ν) := hH.integrable_mul (memLp_tensor_two hf hb)
      change (∫ z : Thm21.P (m + 1), H z * (f z.1 * b z.2) ∂((volume.restrict A).prod ν)) = _
      rw [integral_prod _ hI]
      apply integral_congr_ae
      exact .of_forall fun x => by
        change (∫ y, H (x, y) * (f x * b y) ∂ν) = (∫ y, H (x, y) * b y ∂ν) * f x
        rw [← integral_mul_const]
        exact integral_congr_ae (.of_forall fun y => by ring)
    _ = ∫ x in A, T b' x * f x := by
      apply integral_congr_ae
      filter_upwards [hHrep b', ae_restrict_of_ae_restrict_of_subset hAW (ho b'), hbAE]
        with x hx hy hz
      rw [← hy, hx, hz]
    _ = ∫ x in P, T b' x * f x := by
      symm
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hP.measurableSet (hAW.trans hWP)
        (fun x hx => by rw [hf₀ x hx.2, mul_zero])
    _ = ∫ x in P, T b' x * f' x :=
      integral_congr_ae (hfP.coeFn_toLp.symm.mono fun x hx => congrArg (T b' x * ·) hx)
    _ = B (A₁ f') (L₂ b') := (hT f' b').symm
    _ = _ := by
      rw [hB]
      change (∫ x in K, ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
        ((S (L₁ f')).1 x (some i)) * ((S (L₂ b')).1 x (some j)) ∂μ) = _
      rw [hF₁, hF₂]

end LocalKernel

section ComplexVariation

open Matrix FinAtlas

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Ie" => 𝓘(ℝ, E (m + 1))
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem contact_complex_contraction {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (a b : ι → ℂ) :
    (∑ i, ∑ j, (C i j : ℂ) * a i * b j) =
      (↑(dotProduct (fun i => (a i).re) (C *ᵥ fun j => (b j).re)) : ℂ) -
      (↑(dotProduct (fun i => (a i).im) (C *ᵥ fun j => (b j).im)) : ℂ) +
      Complex.I * (↑(dotProduct (fun i => (a i).re) (C *ᵥ fun j => (b j).im)) : ℂ) +
      Complex.I * (↑(dotProduct (fun i => (a i).im) (C *ᵥ fun j => (b j).re)) : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have ha := Complex.re_add_im (a i)
  have hb := Complex.re_add_im (b j)
  calc (C i j : ℂ) * a i * b j =
      (C i j : ℂ) * ((a i).re + (a i).im * Complex.I) *
        ((b j).re + (b j).im * Complex.I) := by rw [ha, hb]
    _ = _ := by ring_nf; simp only [Complex.I_sq]; ring

omit [IsManifold (𝓡∂ (m + 1)) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
private theorem contact_dform_re_im {u : M → ℂ} (hu : ContMDiff J Cc ∞ u)
    (x : M) (v : TangentSpace J x) :
    ((dform (n := m + 1) u x v).re =
      (mfderiv J Rr (fun y => (u y).re) x) v) ∧
    ((dform (n := m + 1) u x v).im =
      (mfderiv J Rr (fun y => (u y).im) x) v) := by
  have hh : MDifferentiableAt J Cc u x := (hu x).mdifferentiableAt (by simp)
  constructor
  · have hRe : MDifferentiableAt Cc Rr Complex.re (u x) :=
      Complex.reCLM.differentiableAt.mdifferentiableAt
    have h := mfderiv_comp x hRe hh
    have hEq : mfderiv Cc Rr Complex.re (u x) = Complex.reCLM :=
      ContinuousLinearMap.mfderiv_eq Complex.reCLM
    rw [hEq] at h
    exact (DFunLike.congr_fun h v).symm
  · have hIm : MDifferentiableAt Cc Rr Complex.im (u x) :=
      Complex.imCLM.differentiableAt.mdifferentiableAt
    have h := mfderiv_comp x hIm hh
    have hEq : mfderiv Cc Rr Complex.im (u x) = Complex.imCLM :=
      ContinuousLinearMap.mfderiv_eq Complex.imCLM
    rw [hEq] at h
    exact (DFunLike.congr_fun h v).symm

/-- The complex bilinear variation agrees in the energy atlas and the contact chart. -/
theorem contact_complex_variation_chart
    (a : FinAtlas (m + 1) M) (g : Metric (m + 1) M) (k : Tensor (m + 1) M)
    (hk : ∀ x v w, k x v w = k x w v) (c : CoordPatch (m + 1) M)
    {u v : M → ℂ} (hu : ContMDiff J Cc ∞ u) (hv : ContMDiff J Cc ∞ v)
    {y : E (m + 1)} (hy : y ∈ c.U) :
    let x := c.φ y
    let d (f : M → ℂ) (i : Fin (m + 1)) := dform f x (mfderiv Ie J c.φ y (axis i))
    ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
      (a.jet u (dform u) x (some i)) * (a.jet v (dform v) x (some j)) =
      ∑ i, ∑ j, (contactVariation (pullMetric g c.φ y) (contactTensorCoeff k c y) i j : ℂ) *
        d u i * d v j := by
  dsimp only
  let x := c.φ y
  let z (i : Fin (m + 1)) := fr (a.sel x) x i
  let t (i : Fin (m + 1)) := mfderiv Ie J c.φ y (axis i)
  change (∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) * dform u x (z i) * dform v x (z j)) =
    ∑ i, ∑ j, (contactVariation (pullMetric g c.φ y) (contactTensorCoeff k c y) i j : ℂ) *
      dform u x (t i) * dform v x (t j)
  rw [contact_complex_contraction _ (fun i => dform u x (z i)) (fun j => dform v x (z j)),
    contact_complex_contraction _ (fun i => dform u x (t i)) (fun j => dform v x (t j))]
  simp only [(contact_dform_re_im hu x _).1, (contact_dform_re_im hu x _).2,
    (contact_dform_re_im hv x _).1, (contact_dform_re_im hv x _).2]
  let U := fun x => (u x).re
  let U' := fun x => (u x).im
  let V := fun x => (v x).re
  let V' := fun x => (v x).im
  have h (f e : M → ℝ) :
      dotProduct (fun i => (show ℝ from mfderiv J Rr f x (z i)))
        (contactAtlasVariation a g k x *ᵥ fun j => (show ℝ from mfderiv J Rr e x (z j))) =
      dotProduct (fun i => (show ℝ from mfderiv J Rr f x (t i)))
        (contactVariation (pullMetric g c.φ y) (contactTensorCoeff k c y) *ᵥ
          fun j => (show ℝ from mfderiv J Rr e x (t j))) :=
    (contactAtlasVariation_pair a g k hk f e x).symm.trans (variation_contact_chart g k hk c f e hy)
  rw [h U V, h U' V', h U V', h U' V]

end ComplexVariation

section LocalGluing

/-- Almost everywhere compatible representatives on a countable cover have a
single representative on the union. -/
theorem contact_glue_ae_countable {ι : Type*} [Countable ι]
    (U : ι → Set (P n)) (hU : ∀ i, MeasurableSet (U i)) (K : ι → P n → ℂ)
    (hK : ∀ i j, K i =ᵐ[volume.restrict (U i ∩ U j)] K j) :
    ∃ H : P n → ℂ, ∀ i, H =ᵐ[volume.restrict (U i)] K i := by
  classical
  let H (p : P n) := if h : ∃ i, p ∈ U i then K h.choose p else 0
  refine ⟨H, fun i => ?_⟩
  have ha (j : ι) : ∀ᵐ p ∂volume.restrict (U i), p ∈ U j → K i p = K j p := by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' ((hU i).inter (hU j))).1 (hK i j)),
      ae_restrict_mem (hU i)] with p hp hpI hpJ
    exact hp ⟨hpI, hpJ⟩
  filter_upwards [ae_all_iff.2 ha, ae_restrict_mem (hU i)] with p hp hpI
  have h : ∃ j, p ∈ U j := ⟨i, hpI⟩
  rw [show H p = K h.choose p by simp [H, h]]
  exact (hp h.choose h.choose_spec).symm

theorem contact_l2LocOn_of_cover {ι : Type*}
    (U : ι → Set (P n)) (hU : ∀ i, IsOpen (U i)) {X : Set (P n)}
    (hX : X ⊆ ⋃ i, U i) {H : P n → ℂ}
    (h : ∀ i, MemLp H 2 (volume.restrict (U i))) :
    L2LocOn X H := by
  intro K hK hc
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U hU (hK.trans hX)
  exact (memLp_biUnion U h t).mono_measure (Measure.restrict_mono ht le_rfl)

private theorem contact_test_split {A B : Set (P n)} (hA : IsOpen A)
    {φ : P n → ℂ} (hφ : TestOn (A ∪ B) φ) (hB : IsOpen B) :
    ∃ ψ θ : P n → ℂ, TestOn A ψ ∧ TestOn B θ ∧ φ = ψ + θ := by
  let D := SDiff.sdiff (tsupport φ) B
  have hD := hφ.2.1.isCompact.diff hB
  have hDA : D ⊆ A := fun p hp => (hφ.2.2 hp.1).resolve_right hp.2
  obtain ⟨χ, hχ, _, hχone, -, hχA⟩ := hD.exists_contDiff_cutoff_eventuallyEq_one hA hDA
  let ψ (p : P n) := (χ p : ℂ) * φ p
  let θ := φ - ψ
  have hsψ : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal (fun p hp => subset_tsupport φ (right_ne_zero_of_mul hp)) (isClosed_tsupport φ)
  have hsθ : tsupport θ ⊆ tsupport φ := by
    refine closure_minimal (fun p hp => ?_) (isClosed_tsupport φ)
    by_contra h
    have hz := image_eq_zero_of_notMem_tsupport h
    exact hp (by simp [θ, ψ, hz])
  have hψA : tsupport ψ ⊆ A :=
    (closure_minimal (fun p hp => subset_tsupport χ
      (fun he => (show ψ p ≠ 0 from hp) (by simp [ψ, he]))) (isClosed_tsupport χ)).trans hχA
  have hθB : tsupport θ ⊆ B := by
    intro p hp
    by_contra hn
    have hχp := hχone p ⟨hsθ hp, hn⟩
    have hn' : p ∉ tsupport θ := notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [hχp] with q hq
      simp [θ, ψ, hq])
    exact hn' hp
  have hcψ := (Complex.ofRealCLM.contDiff.comp hχ).mul hφ.1
  exact ⟨ψ, θ, ⟨hcψ, hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport ψ) hsψ, hψA⟩,
    ⟨hφ.1.sub hcψ, hφ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport θ) hsθ, hθB⟩,
    by simp [θ, add_sub_cancel]⟩

/-- A distributional identity for local test functions extends to tests
supported in the union of the open sets. -/
theorem contact_test_eq_zero_of_cover {ι : Type*}
    (U : ι → Set (P n)) (hU : ∀ i, IsOpen (U i)) {X : Set (P n)}
    (hX : X ⊆ ⋃ i, U i) (hUX : ∀ i, U i ⊆ X) (F : (P n → ℂ) → P n → ℂ)
    (hadd : ∀ p q, TestOn X p → TestOn X q → F (p + q) = F p + F q)
    (h₀ : F 0 = 0)
    (h : ∀ i φ, TestOn (U i) φ → Integrable (F φ) ∧ (∫ p, F φ p) = 0)
    {φ : P n → ℂ} (hφ : TestOn X φ) : Integrable (F φ) ∧ (∫ p, F φ p) = 0 := by
  classical
  obtain ⟨t, ht⟩ := hφ.2.1.isCompact.elim_finite_subcover U hU (hφ.2.2.trans hX)
  have aux (t : Finset ι) (ψ : P n → ℂ) (hψ : TestOn (⋃ i ∈ t, U i) ψ) :
      Integrable (F ψ) ∧ (∫ p, F ψ p) = 0 := by
    induction t using Finset.induction_on generalizing ψ with
    | empty =>
        have hz : ψ = 0 := by
          funext p
          apply image_eq_zero_of_notMem_tsupport
          have ht := hψ.2.2
          simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at ht
          simp [ht]
        rw [hz, h₀]
        simp
    | insert i t hi ih =>
        have hB : IsOpen (⋃ j ∈ t, U j) := isOpen_iUnion fun j => isOpen_iUnion fun _ => hU j
        rw [Finset.set_biUnion_insert] at hψ
        obtain ⟨ψ₁, ψ₂, hψ₁, hψ₂, he⟩ := contact_test_split (hU i) hψ hB
        obtain ⟨h₁, hi₁⟩ := h i ψ₁ hψ₁
        obtain ⟨h₂, hi₂⟩ := ih ψ₂ hψ₂
        have h₁X : TestOn X ψ₁ := ⟨hψ₁.1, hψ₁.2.1, hψ₁.2.2.trans (hUX i)⟩
        have h₂X : TestOn X ψ₂ := ⟨hψ₂.1, hψ₂.2.1,
          hψ₂.2.2.trans (iUnion_subset fun j => iUnion_subset fun _ => hUX j)⟩
        rw [he, hadd ψ₁ ψ₂ h₁X h₂X]
        refine ⟨h₁.add h₂, ?_⟩
        change (∫ p, F ψ₁ p + F ψ₂ p) = 0
        rw [integral_add h₁ h₂, hi₁, hi₂, add_zero]
  exact aux t φ ⟨hφ.1, hφ.2.1, ht⟩

end LocalGluing

section RightEquation

open G11 FinAtlas

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Ie" => 𝓘(ℝ, E (m + 1))
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem contact_extend_smooth_on_compact {U K : Set (E (m + 1))}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {u : E (m + 1) → ℂ} (hu : ContDiffOn ℝ ∞ u U) :
    ∃ w : E (m + 1) → ℂ, ContDiff ℝ ∞ w ∧ ∀ x ∈ K, w =ᶠ[𝓝 x] u := by
  obtain ⟨χ, hχ, -, hχone, hχc, hχs⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let b := fun y => (χ y : ℂ) * u y
  have hb := Complex.ofRealCLM.contDiff.comp_contDiffOn hχ.contDiffOn |>.mul hu
  have h0 (y) (hy : y ∉ tsupport χ) : b y = 0 := by
    rw [show b y = (χ y : ℂ) * u y from rfl, image_eq_zero_of_notMem_tsupport hy]
    simp
  obtain ⟨hw, -, -⟩ := GP.contDiff_indicator hU hχc.isCompact hχs hb h0
  refine ⟨U.indicator b, hw, fun x hx => ?_⟩
  filter_upwards [hU.mem_nhds (hKU hx), hχone x hx] with y hy h
  simp [indicator_of_mem hy, b, h]

omit [IsManifold (𝓡∂ (m + 1)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem contact_pull_smooth_d1 (c : CoordPatch (m + 1) M)
    {u : M → ℂ} (hu : ContMDiff J Cc ∞ u) {y : E (m + 1)} (hy : y ∈ c.U) (i : Fin (m + 1)) :
    dform u (c.φ y) (mfderiv Ie J c.φ y (axis i)) = d1 (u ∘ c.φ) i y := by
  have hφ := ((c.smooth y hy).contMDiffAt (c.U.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp y ((hu (c.φ y)).mdifferentiableAt (by simp)) hφ
  rw [mfderiv_eq_fderiv] at hd
  exact (DFunLike.congr_fun hd (axis i)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Integrating the complex variation against an extended chart test is the
divergence-free residual acting on the chart representative of the first field. -/
theorem contact_right_variation (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k)
    (c : CoordPatch (m + 1) M) (C : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hC : ∀ y ∈ c.U, ∀ i j, C y i j = (Jg (pullMetric g c.φ) y : ℂ) *
      (contactVariation (pullMetric g c.φ y) (contactTensorCoeff k c y) i j : ℂ))
    (hL2 : ∀ i j, L2Loc (c.U : Set (E (m + 1))) (fun y => C y i j))
    (hdiv : ∀ j χ, Thm21.Cross.TestFn c.U χ → (∑ i, ∫ y, C y i j * d1 χ i y) = 0)
    {u : M → ℂ} (hu : ContMDiff J Cc ∞ u)
    {ψ : E (m + 1) → ℂ} (hψ : Thm21.Cross.TestFn c.U ψ) :
    let v := patchExt c ψ
    (∫ x, ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
      (a.jet u (dform u) x (some i)) * (a.jet v (dform v) x (some j)) ∂μ) =
      ∫ y, u (c.φ y) * -(∑ i, ∑ j, C y i j * d2 ψ i j y) := by
  dsimp only
  let v := patchExt c ψ
  let V (x : M) := ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
    (a.jet u (dform u) x (some i)) * (a.jet v (dform v) x (some j))
  have hV0 (x : M) (hx : x ∉ c.φ '' (c.U : Set (E (m + 1)))) : V x = 0 := by
    have hd := contact_patch_test_dform_zero c hψ (fun h => hx (image_mono hψ.2.2 h))
    have hz (j : Fin (m + 1)) : a.jet v (dform v) x (some j) = 0 := by
      change dform v x (fr (a.sel x) x j) = 0
      rw [hd]
      rfl
    simp only [V, hz, mul_zero, Finset.sum_const_zero]
  have hv : ContMDiff J Cc ∞ v := GP.contMDiff_testFn c hψ.1 hψ.2.1 hψ.2.2
  have huc : ContDiffOn ℝ ∞ (u ∘ c.φ) c.U :=
    contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn c.smooth)
  obtain ⟨w, hw, hwu⟩ := contact_extend_smooth_on_compact c.U.isOpen hψ.2.1 hψ.2.2 huc
  have h₁ (i : Fin (m + 1)) : tsupport (d1 ψ i) ⊆ tsupport ψ :=
    tsupport_fderiv_apply_subset ℝ (axis i)
  have h₂ (i j : Fin (m + 1)) : tsupport (d2 ψ i j) ⊆ tsupport ψ :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans (h₁ j)
  have hV (y : E (m + 1)) (hy : y ∈ c.U) :
      (Jg (pullMetric g c.φ) y : ℂ) * V (c.φ y) =
        ∑ i, ∑ j, C y i j * d1 w i y * d1 ψ j y := by
    have hc := contact_complex_variation_chart a g k hk.1 c hu hv hy
    change (Jg (pullMetric g c.φ) y : ℂ) * V (c.φ y) = _
    unfold V
    rw [hc]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hdv := GP.mfderiv_testFn c hψ.1 hψ.2.1 hψ.2.2 hy j
    change (dform v (c.φ y)) (mfderiv Ie J c.φ y (axis j)) = d1 ψ j y at hdv
    rw [hdv, hC y hy i j, contact_pull_smooth_d1 c hu hy i]
    by_cases hys : y ∈ tsupport ψ
    · have hh := (hwu y hys).fderiv_eq (𝕜 := ℝ)
      have he : d1 w i y = d1 (u ∘ c.φ) i y :=
        congrArg (fun L : E (m + 1) →L[ℝ] ℂ => L (axis i)) hh
      rw [he]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport (fun h => hys (h₁ j h)), mul_zero]
  change ∫ x, V x ∂μ = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hV0, integral_patch (m + 1) M hμ c V]
  calc
    ∫ y in (c.U : Set (E (m + 1))), (Jg (pullMetric g c.φ) y : ℂ) * V (c.φ y) =
        ∫ y in (c.U : Set (E (m + 1))), ∑ i, ∑ j, C y i j * d1 w i y * d1 ψ j y :=
      setIntegral_congr_fun c.U.isOpen.measurableSet hV
    _ = ∫ y, ∑ i, ∑ j, C y i j * d1 w i y * d1 ψ j y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψ.2.2 (h₁ j h))), mul_zero]
    _ = ∫ y, w y * -(∑ i, ∑ j, C y i j * d2 ψ i j y) :=
      contact_residual_test_ibp hL2 hdiv hw hψ
    _ = _ := by
      apply integral_congr_ae
      exact .of_forall fun y => by
        by_cases hy : y ∈ tsupport ψ
        · exact congrArg (fun t => t * -(∑ i, ∑ j, C y i j * d2 ψ i j y)) (hwu y hy).eq_of_nhds
        · have hzero : (∑ i, ∑ j, C y i j * d2 ψ i j y) = 0 :=
            Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
              rw [image_eq_zero_of_notMem_tsupport (fun h => hy (h₂ i j h)), mul_zero]
          change w y * -(∑ i, ∑ j, C y i j * d2 ψ i j y) =
            u (c.φ y) * -(∑ i, ∑ j, C y i j * d2 ψ i j y)
          simp only [hzero, neg_zero, mul_zero]

end RightEquation

section GreenForcing

open G11 LocalCalderon.Thm21.Cross

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem contact_smooth_Fsrc (g : Metric (m + 1) M) (c : CoordPatch (m + 1) M) {a : E (m + 1) → ℂ}
    (ha : Thm21.Cross.TestFn (c.U : Set (E (m + 1))) a) :
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ (G11.Fsrc g c a) ∧
      tsupport (G11.Fsrc g c a) ⊆ c.φ '' tsupport a := by
  let j := fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ)
  have hg : SmoothElliptic (c.U : Set (E (m + 1))) (pullMetric g c.φ) :=
    ⟨fun i k => GP.pullMetric_contDiffOn g c i k, fun y hy => GP.pullMetric_posDef g c hy⟩
  have hj : ContDiffOn ℝ ∞ (fun y => a y / j y) (c.U : Set (E (m + 1))) := by
    have hr := (Thm21.contDiffOn_Jg hg).inv fun y hy => (GP.jg_pos g c hy).ne'
    have hi : ContDiffOn ℝ ∞ (fun y => ((Thm21.Jg (pullMetric g c.φ) y)⁻¹ : ℝ) |> Complex.ofReal)
        (c.U : Set (E (m + 1))) := Complex.ofRealCLM.contDiff.comp_contDiffOn hr
    simpa only [j, Complex.ofReal_inv, div_eq_mul_inv] using ha.1.contDiffOn.mul hi
  let ψ := (c.U : Set (E (m + 1))).indicator (fun y => a y / j y)
  have hψ0 : ∀ y ∉ tsupport a, a y / j y = 0 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, zero_div]
  obtain ⟨hs, hc, ht⟩ := GP.contDiff_indicator c.U.isOpen ha.2.1.isCompact ha.2.2
    hj hψ0
  have he : G11.Fsrc g c a = GP.testFn c ψ := by
    funext x
    by_cases hx : x ∈ c.φ '' (c.U : Set (E (m + 1)))
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [G11.Fsrc_apply g c a hy, GP.testFn_apply c ψ hy]
      simp [ψ, j, hy]
    · rw [G11.Fsrc_of_notMem g c a hx, GP.testFn, indicator_of_notMem hx]
  rw [he]
  exact ⟨GP.contMDiff_testFn c hs hc (ht.trans ha.2.2),
    (GP.tsupport_testFn c hc (ht.trans ha.2.2)).trans (image_mono ht)⟩

/-- Read the transpose Green representation for a chart source. -/
theorem contact_transpose_chart_read
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch (m + 1) M) {G : M × M → ℂ} (hG : IsGreen g μ 0 0 G)
    {f : E (m + 1) → ℂ} (hf : MemLp (Fsrc g c f) 2 μ)
    {u : M → ℂ} {Du : Form (m + 1) M} (hu : WeakDirichlet g μ 0 0 u Du (Fsrc g c f)) :
    ∀ᵐ y ∂volume.restrict (c.U : Set (E (m + 1))),
      u (c.φ y) = ∫ x in (c.U : Set (E (m + 1))), (patchKernel c G) (x, y) * f x := by
  have h := hG.transpose _ hf u Du (by simpa only [neg_zero] using hu)
  have hh := (ae_patch (m + 1) M hμ c
    (fun x => u x = ∫ z, G (z, x) * Fsrc g c f z ∂μ)).1 (ae_restrict_of_ae h)
  exact hh.mono fun y hy => hy.trans (integral_Fsrc hμ c (fun x => G (x, c.φ y)) f)

end GreenForcing

section GreenPairing

open LocalCalderon.Thm21.Cross G11

/-- Pass the transpose Green representation through the second-variable weak
forcing integral on a separated product. -/
theorem contact_rect_green_forcing {A B : Set (E n)}
    (C : E n → Matrix (Fin n) (Fin n) ℂ) (G : P n → ℂ)
    (hGC : ∀ i j, MemLp (fun p : P n => G p * C p.2 i j) 2 (volume.restrict (A ×ˢ B)))
    {f ψ u : E n → ℂ} (hf : MemLp f 2 (volume.restrict A)) (hψ : TestFn B ψ)
    (hu : ∀ᵐ y ∂volume.restrict B, u y = ∫ x in A, G (x, y) * f x) :
    (∫ y, u y * -(∑ i, ∑ j, C y i j * d2 ψ i j y)) =
      -(∑ i, ∑ j, ∫ p in A ×ˢ B, (G p * C p.2 i j) * (f p.1 * d2 ψ i j p.2)) := by
  let T (i j : Fin n) (y : E n) := d2 ψ i j y
  have hs (i j : Fin n) : tsupport (T i j) ⊆ tsupport ψ :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans (tsupport_fderiv_apply_subset ℝ (axis j))
  have h0 (y : E n) (hy : y ∉ B) (i j : Fin n) : T i j y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hψ.2.2 (hs i j h)))
  have hprod : (volume : Measure (P n)).restrict (A ×ˢ B) = (volume.restrict A).prod (volume.restrict B) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let P (i j : Fin n) (p : Thm21.P n) := (G p * C p.2 i j) * (f p.1 * T i j p.2)
  have hI (i j : Fin n) : Integrable (P i j) ((volume.restrict A).prod (volume.restrict B)) := by
    have hT : MemLp (T i j) 2 volume :=
      (continuous_d2 hψ.1 i j).memLp_of_hasCompactSupport
        (hψ.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _) (hs i j))
    exact ((hGC i j).mono_measure (le_of_eq hprod.symm)).integrable_mul
      (memLp_tensor_two hf (hT.restrict B))
  have hOne (i j : Fin n) : (fun y => ∫ x in A, P i j (x, y)) =ᵐ[volume.restrict B]
      (fun y => u y * (C y i j * T i j y)) := by
    filter_upwards [hu] with y hy
    rw [hy, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => by unfold P; ring)
  have hint (i j : Fin n) : Integrable (fun y => u y * (C y i j * T i j y)) (volume.restrict B) :=
    (hI i j).integral_prod_right.congr (hOne i j)
  have hEq (i j : Fin n) : (∫ p in A ×ˢ B, P i j p) = ∫ y in B, u y * (C y i j * T i j y) := by
    rw [hprod, integral_prod_symm _ (hI i j)]
    exact integral_congr_ae (hOne i j)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
    (fun y hy => by simp [show ∀ i j, d2 ψ i j y = 0 from h0 y hy])]
  change (∫ y in B, u y * -(∑ i, ∑ j, C y i j * T i j y)) = -(∑ i, ∑ j, ∫ p in A ×ˢ B, P i j p)
  simp_rw [hEq, mul_neg, Finset.mul_sum]
  rw [integral_neg, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hint i j

end GreenPairing

section EnergyReadout

open G11 FinAtlas LocalCalderon.Thm21.Cross

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- The global variation pairing of two weak Dirichlet solutions, in their
energy jets. -/
def contactEnergyPair (a : FinAtlas (m + 1) M)
    (g : Metric (m + 1) M) (μ : Measure M) [IsFiniteMeasure μ] (k : Tensor (m + 1) M)
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ) (F G : Lp ℂ 2 μ) : ℂ :=
  ∫ x, ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
    ((S F).1 x (some i)) * ((S G).1 x (some j)) ∂μ

omit [CompactSpace M] [ConnectedSpace M] in
theorem contactEnergyPair_restrict (a : FinAtlas (m + 1) M)
    (g : Metric (m + 1) M) (μ : Measure M) [IsFiniteMeasure μ] {k : Tensor (m + 1) M}
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ) (F G : Lp ℂ 2 μ)
    {K : Set M} (hK : MeasurableSet K) (hk : ∀ᵐ x ∂μ.restrict Kᶜ, k x = 0) :
    (∫ x in K, ∑ i, ∑ j, (contactAtlasVariation a g k x i j : ℂ) *
      ((S F).1 x (some i)) * ((S G).1 x (some j)) ∂μ) =
      contactEnergyPair a g μ k S F G := by
  classical
  rw [contactEnergyPair, ← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hK.compl).1 hk] with x hx
  by_cases h : x ∈ K
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]
    have hkk : k x = 0 := hx h
    have hz (i j : Fin (m + 1)) : contactAtlasVariation a g k x i j = 0 := by
      let p := a.sel x
      let e := extChartAt J p
      let y := e x
      have hh (i j : Fin (m + 1)) : tensorCoeff k p i j y = 0 := by
        unfold tensorCoeff
        erw [e.left_inv (a.sel_source x), hkk]
        rfl
      have hm : (fun i j => tensorCoeff k p i j y) = (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
        ext i j
        exact hh i j
      change contactVariation (coeff g p y) (fun i j => tensorCoeff k p i j y) i j = 0
      rw [hm]
      simp [contactVariation]
    simp [hz]

/-- Every smooth compactly supported chart source has an L² lift. -/
theorem contact_test_source_memLp {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) (c : CoordPatch (m + 1) M)
    {f : E (m + 1) → ℂ} (hf : TestFn c.U f) : MemLp (Fsrc g c f) 2 μ :=
  Fsrc_memLp hμ c (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1) hf.2.1 hf.2.2

/-- Smooth the first Dirichlet solution, retaining the original energy jet
and its transpose Green representation. -/
theorem contact_smooth_energy_transpose (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} [IsFiniteMeasure μ] (hμ : MetricVolume g μ)
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ)
    (hS : ∀ F : Lp ℂ 2 μ, WeakDirichlet g μ 0 0 (uOf (S F).1) (a.DuOf (S F).1) F)
    (c : CoordPatch (m + 1) M) {G : M × M → ℂ} (hG : IsGreen g μ 0 0 G)
    {f : E (m + 1) → ℂ} (hf : TestFn c.U f)
    (F : Lp ℂ 2 μ) (hF : F =ᵐ[μ] Fsrc g c f) :
    ∃ u : M → ℂ, ContMDiff J Cc ∞ u ∧ ((S F).1 : M → Jet (m + 1)) =ᵐ[μ] a.jet u (dform u) ∧
      ∀ᵐ y ∂volume.restrict (c.U : Set (E (m + 1))),
        u (c.φ y) = ∫ x in (c.U : Set (E (m + 1))), patchKernel c G (x, y) * f x := by
  have hw := hS F
  have hw' : WeakDirichlet g μ 0 0 (uOf (S F).1) (a.DuOf (S F).1) (Fsrc g c f) :=
    ⟨hw.1, fun v hv hvb => (hw.2 v hv hvb).trans
      (integral_congr_ae (hF.mono fun x hx => congrArg (· * v x) hx))⟩
  obtain ⟨u, hu, -, hu₁, hu₂⟩ := smooth_of_weakDirichlet (n := m + 1) (M := M) hμ
    (T5.smoothForm_zero (M := M)) (q := 0) contMDiff_const (contact_smooth_Fsrc g c hf).1 hw'
  refine ⟨u, hu, ?_, ?_⟩
  · filter_upwards [hu₁, hu₂] with x hx hd
    rw [← a.jet_of (S F).1 x]
    ext o
    cases o with
    | none => exact hx
    | some j =>
      change (a.DuOf (S F).1) x (fr (a.sel x) x j) = dform u x (fr (a.sel x) x j)
      rw [hd]
  · have hh := contact_transpose_chart_read hμ c hG (contact_test_source_memLp hμ c hf) hw'
    have hj := (ae_patch (m + 1) M hμ c
      (fun x => uOf (S F).1 x = u x)).1 (ae_restrict_of_ae hu₁)
    filter_upwards [hj, hh] with y hy hz
    exact hy.symm.trans hz

end EnergyReadout

section GreenDensity

open G11

/-- On separated compact products, the smooth Green representative times each
entry of the residual density is square-integrable. -/
theorem contact_green_density_l2 (hn : 3 ≤ n) {U : Opens (E n)} {L : Op n}
    (hL : L.Admissible U) (hc : ContDiffOn ℝ ∞ L.c U) {G : P n → ℂ} (hG : GreenKernel L U G)
    {A B : Set (E n)} (hA : IsCompact A) (hB : IsCompact B) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hAB : Disjoint A B) {f : E n → ℂ} (hf : MemLp f 2 (volume.restrict B)) :
    MemLp (fun p : P n => G p * f p.2) 2 (volume.restrict (A ×ˢ B)) := by
  obtain ⟨G', hGa, hGs, _⟩ := greenBounds_smooth hn hL hc hG
  have hsub : A ×ˢ B ⊆ (U : Set (E n)) ×ˢ (U : Set (E n)) := prod_mono hAU hBU
  have hsep : A ×ˢ B ⊆ ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag :=
    fun p hp => ⟨hsub hp, fun he => by
      have he' : p.1 = p.2 := he
      exact disjoint_left.mp hAB hp.1 (he'.symm ▸ hp.2)⟩
  have hG' : MemLp G' ⊤ (volume.restrict (A ×ˢ B)) :=
    (hGs.continuousOn.mono hsep).memLp_restrict_of_subset_isCompact (hA.prod hB)
      (hA.prod hB).measurableSet Subset.rfl ⊤
  let : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA.measure_lt_top.ne
  have hF : MemLp (fun p : P n => f p.2) 2 (volume.restrict (A ×ˢ B)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [one_mul] using memLp_tensor_two
      (memLp_const (μ := volume.restrict A) (p := 2) (1 : ℂ)) hf
  exact (hG'.mul hF).ae_eq
    ((ae_restrict_of_ae_restrict_of_subset hsub hGa).mono fun p hp => congrArg (· * f p.2) hp)

end GreenDensity

section MixedRectangle

open G11 FinAtlas LocalCalderon.Thm21.Cross

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem contact_productIntegral_shrink {P Q A B : Set (E (m + 1))}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hAP : A ⊆ P) (hBQ : B ⊆ Q)
    {f b : E (m + 1) → ℂ} (hf : ∀ x ∉ A, f x = 0) (hb : ∀ y ∉ B, b y = 0)
    (H : Thm21.P (m + 1) → ℂ) :
    (∫ z in A ×ˢ B, H z * (f z.1 * b z.2)) =
      ∫ z, H z * (f z.1 * b z.2) ∂((volume.restrict P).prod (volume.restrict Q)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hP.prod hQ) (prod_mono hAP hBQ)
  intro z hz
  by_cases h : z.1 ∈ A
  · rw [hb _ (fun hh => hz.2 ⟨h, hh⟩), mul_zero, mul_zero]
  · rw [hf _ h, zero_mul, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- A separated residual kernel satisfies both weak equations for the actual
Green kernel and the divergence-free density. -/
theorem contact_residual_rect_mixed (hn : 3 ≤ m + 1) (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) [IsFiniteMeasure μ]
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ)
    (hS : ∀ F : Lp ℂ 2 μ, WeakDirichlet g μ 0 0 (uOf (S F).1) (a.DuOf (S F).1) F)
    (hJet : ∀ (F : Lp ℂ 2 μ) (u : M → ℂ) (Du : Form (m + 1) M),
      WeakDirichlet g μ 0 0 u Du F → (S F).1 =ᵐ[μ] a.jet u Du)
    {k : Tensor (m + 1) M} (hk : SymmetricL2 k)
    {V K : Set M} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hk0 : ∀ᵐ x ∂μ.restrict Kᶜ, k x = 0)
    (c : CoordPatch (m + 1) M) {G : M × M → ℂ} (hG : IsGreen g μ 0 0 G)
    (C : E (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (hC : ∀ y ∈ c.U, ∀ i j, C y i j = (Jg (pullMetric g c.φ) y : ℂ) *
      (contactVariation (pullMetric g c.φ y) (contactTensorCoeff k c y) i j : ℂ))
    (hL2 : ∀ i j, L2Loc (c.U : Set (E (m + 1))) (fun y => C y i j))
    (hdiv : ∀ j χ, TestFn c.U χ → (∑ i, ∫ y, C y i j * d1 χ i y) = 0)
    {P Q R A B : Set (E (m + 1))} {W : Opens (E (m + 1))}
    (hP : IsCompact P) (hQ : IsCompact Q) (hR : IsCompact R)
    (hRW : R ⊆ W) (hWP : (W : Set (E (m + 1))) ⊆ P)
    (hPU : P ⊆ c.U) (hQU : Q ⊆ c.U) (hPV : Disjoint (c.φ '' P) V)
    (hA : IsOpen A) (hB : IsOpen B) (hAR : A ⊆ R) (hBQ : B ⊆ Q) (hRQ : Disjoint R Q) :
    let L := patchOp c g 0 0
    ∃ H : Thm21.P (m + 1) → ℂ,
      MemLp H 2 (volume.restrict (A ×ˢ B)) ∧
      (∀ i j, MemLp (fun p => patchKernel c G p * C p.2 i j) 2 (volume.restrict (A ×ˢ B))) ∧
      WeakMixed L L (fun ψ y => -(∑ i, ∑ j, C y i j * d2 ψ i j y)) (A ×ˢ B) (patchKernel c G) H ∧
      ∀ (f b : E (m + 1) → ℂ) (F G₀ : Lp ℂ 2 μ),
        MemLp f 2 volume → MemLp b 2 volume → (∀ x ∉ A, f x = 0) → (∀ y ∉ B, b y = 0) →
        F =ᵐ[μ] Fsrc g c f → G₀ =ᵐ[μ] Fsrc g c b →
        (∫ p in A ×ˢ B, H p * (f p.1 * b p.2)) = contactEnergyPair a g μ k S F G₀ := by
  dsimp only
  let L := patchOp c g 0 0
  have hAU := hAR.trans (hRW.trans (hWP.trans hPU))
  have hBU := hBQ.trans hQU
  have hAf : volume A ≠ ⊤ := ne_top_of_le_ne_top hR.measure_lt_top.ne (measure_mono hAR)
  have hBf : volume B ≠ ⊤ := ne_top_of_le_ne_top hQ.measure_lt_top.ne (measure_mono hBQ)
  obtain ⟨H, hH, hPair⟩ := contact_residual_rect_kernel (by omega) a hμ S hS hJet hk hV hK hKV
    c hP hQ hR hRW hWP hPU hQU hPV
  have hH' : MemLp H 2 (volume.restrict (A ×ˢ B)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hH.mono_measure (Measure.prod_mono (Measure.restrict_mono hAR le_rfl)
      (Measure.restrict_mono hBQ le_rfl))
  have hL := patchOp_admissible hμ c (T5.smoothForm_zero (M := M)) (q := 0) MemLp.zero
  have hc : ContDiffOn ℝ ∞ L.c c.U := by
    rw [show L = divOp (pullMetric g c.φ) from patchOp_zero c g]
    exact contDiffOn_const
  have hGC (i j : Fin (m + 1)) :
      MemLp (fun p => patchKernel c G p * C p.2 i j) 2 (volume.restrict (A ×ˢ B)) :=
    (contact_green_density_l2 hn hL hc (hG.patch c) hR hQ (hRW.trans (hWP.trans hPU)) hQU hRQ
      (hL2 i j Q hQU hQ)).mono_measure (Measure.restrict_mono (prod_mono hAR hBQ) le_rfl)
  have hpair (f b : E (m + 1) → ℂ) (F G₀ : Lp ℂ 2 μ)
      (hf : MemLp f 2 volume) (hb : MemLp b 2 volume)
      (hf0 : ∀ x ∉ A, f x = 0) (hb0 : ∀ y ∉ B, b y = 0)
      (hF : F =ᵐ[μ] Fsrc g c f) (hG₀ : G₀ =ᵐ[μ] Fsrc g c b) :
      (∫ p in A ×ˢ B, H p * (f p.1 * b p.2)) = contactEnergyPair a g μ k S F G₀ := by
    rw [contact_productIntegral_shrink hR.measurableSet hQ.measurableSet hAR hBQ hf0 hb0 H]
    exact (hPair f b F G₀ (hf.restrict R) (hb.restrict Q)
      (fun x hx => hf0 x fun h => hx (hAR h)) (fun y hy => hb0 y fun h => hy (hBQ h))
        hF hG₀).trans (contactEnergyPair_restrict a g μ S F G₀ hK.measurableSet hk0)
  refine ⟨H, hH', hGC, ?_, hpair⟩
  apply contact_rect_mixed_of_tensors hA hB hAf hBf L (Thm21.GK0.admissible_mono hL hAU)
    (Thm21.GK0.admissible_mono hL hBU) C (patchKernel c G) H hH' hGC
  · intro ψ χ hψ hχ
    have hψU : TestFn c.U ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hAU⟩
    have hχU : TestFn c.U χ := ⟨hχ.1, hχ.2.1, hχ.2.2.trans hBU⟩
    obtain ⟨h₁, hF, hWeak⟩ := contact_patch_test_weak hμ c hψU
    have hb := contact_test_source_memLp hμ c hχU
    let F := hF.toLp (Fsrc g c (L.appT ψ))
    let G₀ := hb.toLp (Fsrc g c χ)
    have hEq := hpair (L.appT ψ) χ F G₀ h₁
      (hχ.1.continuous.memLp_of_hasCompactSupport hχ.2.1)
      (fun x hx => (goodOp_appT hL c.U.isOpen).zero ψ hψU x (fun h => hx (hψ.2.2 h)))
      (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.2.2 h)))
      hF.coeFn_toLp hb.coeFn_toLp
    rw [hEq, ← contactEnergyPair_restrict a g μ S F G₀ hK.measurableSet hk0]
    have hw : WeakDirichlet g μ 0 0 (patchExt c ψ) (dform (patchExt c ψ)) F :=
      ⟨hWeak.1, fun v hv hvb => (hWeak.2 v hv hvb).trans
        (integral_congr_ae (hF.coeFn_toLp.symm.mono fun x hx => congrArg (· * v x) hx))⟩
    trans ∫ _ : M in K, (0 : ℂ) ∂μ
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := K) (hJet _ _ _ hw), ae_restrict_mem hK.measurableSet]
        with x hx hxK
      have hnot : x ∉ c.φ '' tsupport ψ := fun h =>
        disjoint_left.mp hPV (image_mono (hψ.2.2.trans (hAR.trans (hRW.trans hWP))) h) (hKV hxK)
      have hd := contact_patch_test_dform_zero c hψU hnot
      rw [show ((S F).1 : M → Jet (m + 1)) x = a.jet (patchExt c ψ) (dform (patchExt c ψ)) x from hx]
      simp only [FinAtlas.jet, jetAt_some, hd, _root_.zero_apply, mul_zero]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => zero_mul _
    · simp
  · intro ψ χ hψ hχ
    have hψU : TestFn c.U ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hAU⟩
    have hχU : TestFn c.U χ := ⟨hχ.1, hχ.2.1, hχ.2.2.trans hBU⟩
    obtain ⟨h₁, hG₀, hWeak⟩ := contact_patch_test_weak hμ c hχU
    have hF := contact_test_source_memLp hμ c hψU
    have haa : L.app χ = L.appT χ := by
      funext y
      by_cases hy : y ∈ c.U
      · symm
        simpa only [neg_zero] using patch_appT_eq c (T5.smoothForm_zero (M := M)) (0 : M → ℂ) hχ.1 hy
      · have hs : y ∉ tsupport χ := fun h => hy (hχU.2.2 h)
        rw [(goodOp_app hL c.U.isOpen).zero χ hχU y hs,
          (goodOp_appT hL c.U.isOpen).zero χ hχU y hs]
    let F := hF.toLp (Fsrc g c ψ)
    let G₀ := hG₀.toLp (Fsrc g c (L.appT χ))
    rw [haa, hpair ψ (L.appT χ) F G₀ (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1) h₁
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h)))
      (fun y hy => (goodOp_appT hL c.U.isOpen).zero χ hχU y (fun h => hy (hχ.2.2 h)))
      hF.coeFn_toLp hG₀.coeFn_toLp]
    have hw : WeakDirichlet g μ 0 0 (patchExt c χ) (dform (patchExt c χ)) G₀ :=
      ⟨hWeak.1, fun v hv hvb => (hWeak.2 v hv hvb).trans
        (integral_congr_ae (hG₀.coeFn_toLp.symm.mono fun x hx => congrArg (· * v x) hx))⟩
    obtain ⟨u, hu, hJ, hGreen⟩ := contact_smooth_energy_transpose a hμ S hS c hG hψU F hF.coeFn_toLp
    have hE : contactEnergyPair a g μ k S F G₀ =
        ∫ y, u (c.φ y) * -(∑ i, ∑ j, C y i j * d2 χ i j y) := by
      rw [contactEnergyPair]
      refine (integral_congr_ae ?_).trans
        (contact_right_variation a hμ hk c C hC hL2 hdiv hu hχU)
      filter_upwards [hJ, hJet _ _ _ hw] with x hx hy
      simp only [hx, hy]
    have hRead : ∀ᵐ y ∂volume.restrict B,
        u (c.φ y) = ∫ x in A, patchKernel c G (x, y) * ψ x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hBU hGreen] with y hy
      refine hy.trans ?_
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.U.isOpen.measurableSet hAU
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport
          (fun h => hx.2 (hψ.2.2 h)), mul_zero])
    rw [hE, contact_rect_green_forcing C (patchKernel c G) hGC
      (hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1 |>.restrict A) hχ hRead,
      neg_add_cancel]

end MixedRectangle

section RealPairReadout

open FinAtlas G11 LocalCalderon.Thm21.Cross Matrix

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Rr" => 𝓘(ℝ, ℝ)

/-- The density lift preserves a real test function after reading its real part. -/
theorem contact_Fsrc_ofReal (g : Metric (m + 1) M) (c : CoordPatch (m + 1) M)
    (f : E (m + 1) → ℝ) (x : M) :
    ((Fsrc g c (fun y => (f y : ℂ)) x).re : ℂ) = Fsrc g c (fun y => (f y : ℂ)) x := by
  by_cases hx : x ∈ c.φ '' (c.U : Set (E (m + 1)))
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [Fsrc_apply g c _ hy, ← Complex.ofReal_div, Complex.ofReal_re]
  · simp [Fsrc_of_notMem g c _ hx]

omit [ConnectedSpace M] in
/-- The energy pairing evaluated on real smooth Dirichlet solutions is their
original real variation pairing. -/
theorem contactEnergyPair_real (a : FinAtlas (m + 1) M)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) [IsFiniteMeasure μ]
    (k : Tensor (m + 1) M) (hk : SymmetricL2 k)
    (S : Lp ℂ 2 μ →L[ℂ] a.H μ)
    (hJet : ∀ (F : Lp ℂ 2 μ) (u : M → ℂ) (Du : Form (m + 1) M),
      WeakDirichlet g μ 0 0 u Du F → (S F).1 =ᵐ[μ] a.jet u Du)
    {η β u v : M → ℝ} (hη : ContMDiff J Rr ∞ η) (hβ : ContMDiff J Rr ∞ β)
    (hu : LaplaceSol g μ η u) (hv : LaplaceSol g μ β v) (F G : Lp ℂ 2 μ)
    (hF : F =ᵐ[μ] fun x => (η x : ℂ)) (hG : G =ᵐ[μ] fun x => (β x : ℂ)) :
    contactEnergyPair a g μ k S F G = (↑(∫ x, variation g k u v x ∂μ) : ℂ) := by
  let ur : M → ℂ := fun x => (u x : ℂ)
  let vr : M → ℂ := fun x => (v x : ℂ)
  have hu₀ := contact_real_solution_weak hμ hη hu
  have hv₀ := contact_real_solution_weak hμ hβ hv
  have huF : WeakDirichlet g μ 0 0 ur (dform ur) F :=
    ⟨hu₀.1, fun r hr hrb => (hu₀.2 r hr hrb).trans
      (integral_congr_ae (hF.symm.mono fun x h => congrArg (· * r x) h))⟩
  have hvG : WeakDirichlet g μ 0 0 vr (dform vr) G :=
    ⟨hv₀.1, fun r hr hrb => (hv₀.2 r hr hrb).trans
      (integral_congr_ae (hG.symm.mono fun x h => congrArg (· * r x) h))⟩
  rw [contactEnergyPair, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hJet _ _ _ huF, hJet _ _ _ hvG] with x hx hy
  let p := a.sel x
  let d (f : M → ℝ) (i : Fin (m + 1)) := (show ℝ from mfderiv J Rr f x (fr p x i))
  have hd (f : M → ℝ) (hf : ContMDiff J Rr ∞ f) (i : Fin (m + 1)) :
      a.jet (fun x => (f x : ℂ)) (dform (fun x => (f x : ℂ))) x (some i) = (d f i : ℂ) := by
    change mfderiv J 𝓘(ℝ, ℂ) (fun x => (f x : ℂ)) x (fr p x i) = (d f i : ℂ)
    exact T1.mfderiv_ofReal hf x (fr p x i)
  rw [show ((S F).1 : M → Jet (m + 1)) x = a.jet ur (dform ur) x from hx,
    show ((S G).1 : M → Jet (m + 1)) x = a.jet vr (dform vr) x from hy]
  have hvar : variation g k u v x = dotProduct (d u) (contactAtlasVariation a g k x *ᵥ d v) :=
    contactAtlasVariation_pair a g k hk.1 u v x
  rw [hvar]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [show a.jet ur (dform ur) x (some i) = (d u i : ℂ) from hd u hu.1 i,
      show a.jet vr (dform vr) x (some j) = (d v j : ℂ) from hd v hv.1 j]
    ring

end RealPairReadout

section RealTensorTests

open G11 LocalCalderon.Thm21.Cross

/-- It suffices to verify zero pairing on real tensor tests. -/
theorem contact_rect_zero_of_real_tensors {A B : Set (E n)} (hA : IsOpen A) (hB : IsOpen B)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    {K : P n → ℂ} (hK : MemLp K 2 (volume.restrict (A ×ˢ B)))
    (hzero : ∀ (ψ χ : E n → ℝ),
      TestFn A (fun x => (ψ x : ℂ)) → TestFn B (fun y => (χ y : ℂ)) →
      (∫ p in A ×ˢ B, K p * ((ψ p.1 : ℂ) * (χ p.2 : ℂ))) = 0) :
    K =ᵐ[volume.restrict (A ×ˢ B)] 0 := by
  apply contact_rect_zero_of_tensors hA hB hAf hBf hK
  intro ψ χ hψ hχ
  let re (f : E n → ℂ) (p : E n) : ℂ := ((f p).re : ℂ)
  let im (f : E n → ℂ) (p : E n) : ℂ := ((f p).im : ℂ)
  have hre {U : Set (E n)} {f : E n → ℂ} (hf : TestFn U f) : TestFn U (re f) := by
    have hs : tsupport (re f) ⊆ tsupport f :=
      tsupport_comp_subset (g := fun z : ℂ => (z.re : ℂ)) (by simp) f
    exact ⟨(Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).comp hf.1,
      hf.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hf.2.2⟩
  have him {U : Set (E n)} {f : E n → ℂ} (hf : TestFn U f) : TestFn U (im f) := by
    have hs : tsupport (im f) ⊆ tsupport f :=
      tsupport_comp_subset (g := fun z : ℂ => (z.im : ℂ)) (by simp) f
    exact ⟨(Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).comp hf.1,
      hf.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hf.2.2⟩
  let ν := volume.restrict (A ×ˢ B)
  let F (f g : E n → ℂ) (p : P n) := K p * (f p.1 * g p.2)
  have hI {f g : E n → ℂ} (hf : TestFn A f) (hg : TestFn B g) : Integrable (F f g) ν := by
    have hν : ν = (volume.restrict A).prod (volume.restrict B) := by
      simp only [ν, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hν]
    have hh : MemLp (fun p : P n => f p.1 * g p.2) 2 ((volume.restrict A).prod (volume.restrict B)) :=
      memLp_tensor_two
        ((hf.1.continuous.memLp_of_hasCompactSupport hf.2.1 : MemLp f 2 volume).restrict A)
        ((hg.1.continuous.memLp_of_hasCompactSupport hg.2.1 : MemLp g 2 volume).restrict B)
    exact (hK.mono_measure (le_of_eq hν.symm)).integrable_mul hh
  have hExpr (p : P n) :
      F ψ χ p = F (re ψ) (re χ) p - F (im ψ) (im χ) p +
        Complex.I * F (re ψ) (im χ) p + Complex.I * F (im ψ) (re χ) p := by
    unfold F re im
    calc _ = K p * (((ψ p.1).re + (ψ p.1).im * Complex.I) *
        ((χ p.2).re + (χ p.2).im * Complex.I)) := by rw [Complex.re_add_im, Complex.re_add_im]
      _ = _ := by ring_nf; simp only [Complex.I_sq]; ring
  change ∫ p, F ψ χ p ∂ν = 0
  simp_rw [hExpr]
  have hRR := hI (hre hψ) (hre hχ)
  have hII := hI (him hψ) (him hχ)
  have hRI := hI (hre hψ) (him hχ)
  have hIR := hI (him hψ) (hre hχ)
  have hi₁ : Integrable (fun p => F (re ψ) (re χ) p - F (im ψ) (im χ) p) ν := hRR.sub hII
  have hi₂ : Integrable (fun p => Complex.I * F (re ψ) (im χ) p) ν := hRI.const_mul _
  have hi₃ : Integrable (fun p => Complex.I * F (im ψ) (re χ) p) ν := hIR.const_mul _
  have hi₄ : Integrable (fun p => F (re ψ) (re χ) p - F (im ψ) (im χ) p +
      Complex.I * F (re ψ) (im χ) p) ν := hi₁.add hi₂
  rw [integral_add hi₄ hi₃, integral_add hi₁ hi₂, integral_sub hRR hII,
    integral_const_mul, integral_const_mul]
  change (∫ p, F (re ψ) (re χ) p ∂ν) - (∫ p, F (im ψ) (im χ) p ∂ν) +
    Complex.I * (∫ p, F (re ψ) (im χ) p ∂ν) + Complex.I * (∫ p, F (im ψ) (re χ) p ∂ν) = 0
  rw [show (∫ p, F (re ψ) (re χ) p ∂ν) = 0 from hzero _ _ (hre hψ) (hre hχ),
    show (∫ p, F (im ψ) (im χ) p ∂ν) = 0 from hzero _ _ (him hψ) (him hχ),
    show (∫ p, F (re ψ) (im χ) p ∂ν) = 0 from hzero _ _ (hre hψ) (him hχ),
    show (∫ p, F (im ψ) (re χ) p ∂ν) = 0 from hzero _ _ (him hψ) (hre hχ)]
  simp

end RealTensorTests

section MixedGluing

open LocalCalderon.Thm21.Cross G11

/-- The local kernel, its differential equations, and its common pairing
description on an open product in the contact region. -/
structure HarmonicKernelBox (L : Op n) (C : E n → Matrix (Fin n) (Fin n) ℂ) (G : P n → ℂ)
    (X : Set (P n)) (pair : (E n → ℂ) → (E n → ℂ) → ℂ) where
  A : Set (E n)
  B : Set (E n)
  openA : IsOpen A
  openB : IsOpen B
  finiteA : volume A ≠ ⊤
  finiteB : volume B ≠ ⊤
  sub : A ×ˢ B ⊆ X
  H : P n → ℂ
  l2 : MemLp H 2 (volume.restrict (A ×ˢ B))
  green_l2 : ∀ i j, MemLp (fun p : P n => G p * C p.2 i j) 2 (volume.restrict (A ×ˢ B))
  mixed : WeakMixed L L (fun ψ y => -(∑ i, ∑ j, C y i j * d2 ψ i j y)) (A ×ˢ B) G H
  pairing : ∀ ψ χ, TestFn A ψ → TestFn B χ → (∫ p in A ×ˢ B, H p * (ψ p.1 * χ p.2)) = pair ψ χ

private theorem contact_pairIntegral_mono {A B A' B' : Set (E n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    {ψ χ : E n → ℂ} (hψ : tsupport ψ ⊆ A') (hχ : tsupport χ ⊆ B') (H : P n → ℂ) :
    (∫ p in A ×ˢ B, H p * (ψ p.1 * χ p.2)) = ∫ p in A' ×ˢ B', H p * (ψ p.1 * χ p.2) := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hA.prod hB) (prod_mono hA' hB')
  intro p hp
  by_cases h : p.1 ∈ A'
  · have hzero : χ p.2 = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hp.2 ⟨h, hχ hy⟩)
    simp only [hzero, mul_zero]
  · have hzero : ψ p.1 = 0 := image_eq_zero_of_notMem_tsupport (fun hx => h (hψ hx))
    simp only [hzero, zero_mul, mul_zero]

private theorem contact_local_integrable {U : Set (P n)} (hU : MeasurableSet U)
    (hUf : volume U ≠ ⊤) {H T : P n → ℂ} (hH : MemLp H 2 (volume.restrict U))
    (hT : AEStronglyMeasurable T volume) (hb : ∃ C : ℝ, ∀ᵐ p ∂(volume : Measure (P n)), ‖T p‖ ≤ C)
    (hT0 : ∀ p ∉ U, T p = 0) : Integrable (fun p => H p * T p) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUf
  obtain ⟨C, hC⟩ := hb
  have hi := integrable_mul_bdd hH hT.restrict (ae_restrict_of_ae hC)
  refine ((integrable_indicator_iff hU).2 hi).congr (.of_forall fun p => ?_)
  by_cases h : p ∈ U
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h]
    change (0 : ℂ) = H p * T p
    rw [hT0 p h, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Glue the local corrected kernels and their equations across the entire
one-sided separated product. -/
theorem contact_glue_mixed_boxes {U : Opens (E n)} {W : Set (E n)} (hW : IsOpen W) (hWU : W ⊆ U)
    (L : Op n) (hL : L.Admissible U) (C : E n → Matrix (Fin n) (Fin n) ℂ) (G : P n → ℂ)
    (pair : (E n → ℂ) → (E n → ℂ) → ℂ)
    (hzero : ∀ (ψ χ : E n → ℝ), TestFn W (fun x => (ψ x : ℂ)) →
      TestFn W (fun y => (χ y : ℂ)) → pair (fun x => (ψ x : ℂ)) (fun y => (χ y : ℂ)) = 0)
    (hlocal : ∀ p ∈ (W ×ˢ (U : Set (E n))) ∩ offDiag,
      ∃ R : HarmonicKernelBox L C G ((W ×ˢ (U : Set (E n))) ∩ offDiag) pair, p ∈ R.A ×ˢ R.B) :
    ∃ H : P n → ℂ, H =ᵐ[volume.restrict ((W ×ˢ W) ∩ offDiag)] 0 ∧
      WeakMixed L L (fun ψ y => -(∑ i, ∑ j, C y i j * d2 ψ i j y))
        ((W ×ˢ (U : Set (E n))) ∩ offDiag) G H := by
  classical
  let X := (W ×ˢ (U : Set (E n))) ∩ offDiag
  let Y := (W ×ˢ W) ∩ offDiag
  choose rect hr using fun p : X => hlocal p p.2
  let O (p : X) := (rect p).A ×ˢ (rect p).B
  have hO (p : X) : IsOpen (O p) := (rect p).openA.prod (rect p).openB
  have hcover : X ⊆ ⋃ p : X, O p := fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hr ⟨p, hp⟩⟩
  obtain ⟨t, ht, htc⟩ := (IsLindelof.of_coe (s := X)).elim_countable_subcover O hO hcover
  let : Countable t := ht.to_subtype
  let R (i : t) := rect i.1
  let Z (i : t) := (R i).A ×ˢ (R i).B
  have hxZ : X ⊆ ⋃ i : t, Z i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (htc hp)
    obtain ⟨hi', hp'⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, hi'⟩, hp'⟩
  have hZ (i : t) : IsOpen (Z i) := (R i).openA.prod (R i).openB
  have hZA (i : t) : (R i).A ⊆ W := fun x hx =>
    (@(R i).sub (x, i.1.1.2) ⟨hx, (hr i.1).2⟩).1.1
  have hZB (i : t) : (R i).B ⊆ U := fun y hy =>
    (@(R i).sub (i.1.1.1, y) ⟨(hr i.1).1, hy⟩).1.2
  have ha (i j : t) : (R i).H =ᵐ[volume.restrict (Z i ∩ Z j)] (R j).H := by
    let A := (R i).A ∩ (R j).A
    let B := (R i).B ∩ (R j).B
    have he : A ×ˢ B = Z i ∩ Z j := by ext p; simp [A, B, Z, and_and_and_comm]
    have ha' : IsOpen A := (R i).openA.inter (R j).openA
    have hb' : IsOpen B := (R i).openB.inter (R j).openB
    have hAf : volume A ≠ ⊤ := ne_top_of_le_ne_top (R i).finiteA (measure_mono inter_subset_left)
    have hBf : volume B ≠ ⊤ := ne_top_of_le_ne_top (R i).finiteB (measure_mono inter_subset_left)
    have hi : MemLp (R i).H 2 (volume.restrict (A ×ˢ B)) :=
      (R i).l2.mono_measure (Measure.restrict_mono (prod_mono inter_subset_left inter_subset_left) le_rfl)
    have hj : MemLp (R j).H 2 (volume.restrict (A ×ˢ B)) :=
      (R j).l2.mono_measure (Measure.restrict_mono (prod_mono inter_subset_right inter_subset_right) le_rfl)
    have htz : ∀ ψ χ, TestFn A ψ → TestFn B χ →
        (∫ p in A ×ˢ B, ((R i).H - (R j).H) p * (ψ p.1 * χ p.2)) = 0 := by
      intro ψ χ hψ hχ
      have hψLp : MemLp ψ 2 volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
      have hχLp : MemLp χ 2 volume := hχ.1.continuous.memLp_of_hasCompactSupport hχ.2.1
      have hT : MemLp (fun p : P n => ψ p.1 * χ p.2) 2 (volume.restrict (A ×ˢ B)) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact memLp_tensor_two (hψLp.restrict A) (hχLp.restrict B)
      have hi' : Integrable (fun p : P n => (R i).H p * (ψ p.1 * χ p.2))
          (volume.restrict (A ×ˢ B)) := hi.integrable_mul hT
      have hj' : Integrable (fun p : P n => (R j).H p * (ψ p.1 * χ p.2))
          (volume.restrict (A ×ˢ B)) := hj.integrable_mul hT
      simp only [Pi.sub_apply, sub_mul]
      rw [integral_sub hi' hj',
        ← contact_pairIntegral_mono (R i).openA.measurableSet (R i).openB.measurableSet
          inter_subset_left inter_subset_left hψ.2.2 hχ.2.2,
        ← contact_pairIntegral_mono (R j).openA.measurableSet (R j).openB.measurableSet
          inter_subset_right inter_subset_right hψ.2.2 hχ.2.2]
      rw [(R i).pairing ψ χ ⟨hψ.1, hψ.2.1, hψ.2.2.trans inter_subset_left⟩
        ⟨hχ.1, hχ.2.1, hχ.2.2.trans inter_subset_left⟩,
        (R j).pairing ψ χ ⟨hψ.1, hψ.2.1, hψ.2.2.trans inter_subset_right⟩
        ⟨hχ.1, hχ.2.1, hχ.2.2.trans inter_subset_right⟩, sub_self]
    rw [← he]
    filter_upwards [contact_rect_zero_of_tensors ha' hb' hAf hBf (hi.sub hj) htz] with p hp
    exact sub_eq_zero.1 hp
  obtain ⟨H, hH⟩ := contact_glue_ae_countable Z (fun i => (hZ i).measurableSet) (fun i => (R i).H) ha
  have hHloc (i : t) : MemLp H 2 (volume.restrict (Z i)) := (R i).l2.ae_eq (hH i).symm
  have hY (i : t) : H =ᵐ[volume.restrict (Z i ∩ Y)] 0 := by
    let A := (R i).A
    let B := (R i).B ∩ W
    have hZY : A ×ˢ B = Z i ∩ Y := by
      ext p
      constructor
      · intro hp
        have hZp : p ∈ Z i := ⟨hp.1, hp.2.1⟩
        exact ⟨hZp, ⟨⟨hZA i hp.1, hp.2.2⟩, ((R i).sub hZp).2⟩⟩
      · rintro ⟨⟨ha, hb⟩, ⟨⟨_, hw⟩, _⟩⟩
        exact ⟨ha, hb, hw⟩
    have hoB : IsOpen B := (R i).openB.inter hW
    rw [← hZY]
    have hz := contact_rect_zero_of_real_tensors (R i).openA hoB (R i).finiteA
      (ne_top_of_le_ne_top (R i).finiteB (measure_mono inter_subset_left))
      ((R i).l2.mono_measure (Measure.restrict_mono (prod_mono le_rfl inter_subset_left) le_rfl))
      (fun ψ χ hψ hχ => by
        rw [← contact_pairIntegral_mono (R i).openA.measurableSet (R i).openB.measurableSet
          le_rfl inter_subset_left hψ.2.2 hχ.2.2]
        rw [(R i).pairing _ _ hψ ⟨hχ.1, hχ.2.1, hχ.2.2.trans inter_subset_left⟩]
        exact hzero ψ χ ⟨hψ.1, hψ.2.1, hψ.2.2.trans (hZA i)⟩
          ⟨hχ.1, hχ.2.1, hχ.2.2.trans inter_subset_right⟩)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono le_rfl inter_subset_left) (hH i),
      hz] with p hp hp'
    exact hp.trans hp' 
  have hYY : H =ᵐ[volume.restrict Y] 0 := by
    have hYX : Y ⊆ X := inter_subset_inter (prod_mono le_rfl hWU) le_rfl
    have he : Y = ⋃ i : t, Z i ∩ Y := by
      ext p
      exact ⟨fun hp => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hxZ (hYX hp))
        exact mem_iUnion.2 ⟨i, hi, hp⟩,
        fun hp => ((mem_iUnion.mp hp).choose_spec).2⟩
    change ∀ᵐ p ∂volume.restrict Y, H p = 0
    rw [he, ae_restrict_iUnion_iff]
    exact hY
  refine ⟨H, hYY, contact_l2LocOn_of_cover Z hZ hxZ hHloc, fun φ hφ => ?_⟩
  let T (ψ : E n → ℂ) (y : E n) := -(∑ i, ∑ j, C y i j * d2 ψ i j y)
  let FX (ψ : P n → ℂ) (p : P n) := H p * inX L.appT ψ p
  let FY₁ (ψ : P n → ℂ) (p : P n) := H p * inY L.app ψ p
  let FY₂ (ψ : P n → ℂ) (p : P n) := G p * inY T ψ p
  have hsmall (i : t) (ψ : P n → ℂ) (hψ : TestOn (Z i) ψ) :
      Integrable (FX ψ) ∧ Integrable (FY₁ ψ) ∧ Integrable (FY₂ ψ) ∧
      (∫ p, FX ψ p) = 0 ∧ (∫ p, FY₁ ψ p) = ∫ p, FY₂ ψ p := by
    have hf : volume (Z i) ≠ ⊤ := by
      let : IsFiniteMeasure (volume.restrict (Z i)) := finite_rect (R i).finiteA (R i).finiteB
      simpa only [Measure.restrict_apply_univ] using
        (measure_lt_top (volume.restrict (Z i)) univ).ne
    have hzX := (goodX_appT hL U.isOpen) ψ hψ.1 hψ.2.1
      (hψ.2.2.trans (prod_mono ((hZA i).trans hWU) (subset_univ _)))
    have hzY := (goodY_app hL U.isOpen) ψ hψ.1 hψ.2.1
      (hψ.2.2.trans (prod_mono (subset_univ _) (hZB i)))
    have hiX := contact_local_integrable (hZ i).measurableSet hf (hHloc i) hzX.1 hzX.2.1
      (fun p hp => hzX.2.2 p (fun h => hp (hψ.2.2 h)))
    have hiY := contact_local_integrable (hZ i).measurableSet hf (hHloc i) hzY.1 hzY.2.1
      (fun p hp => hzY.2.2 p (fun h => hp (hψ.2.2 h)))
    have hI (a b : Fin n) : Integrable (fun p : P n =>
        (G p * C p.2 a b) * inY (fun v => d2 v a b) ψ p) := by
      have h := contact_goodY_d2 (R i).B a b ψ hψ.1 hψ.2.1
        (hψ.2.2.trans (prod_mono (subset_univ _) le_rfl))
      exact contact_local_integrable (hZ i).measurableSet hf ((R i).green_l2 a b) h.1 h.2.1
        (fun p hp => h.2.2 p (fun hh => hp (hψ.2.2 hh)))
    have hiT : Integrable (FY₂ ψ) := by
      have e : FY₂ ψ = fun p => -(∑ a, ∑ b, (G p * C p.2 a b) * inY (fun v => d2 v a b) ψ p) := by
        funext p
        simp only [FY₂, inY, T, mul_neg, Finset.mul_sum, mul_assoc]
      rw [e]
      exact (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b).neg
    have hKx : (∫ p, FX ψ p) = ∫ p, (R i).H p * inX L.appT ψ p := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' (hZ i).measurableSet).1 (hH i)] with p hp
      by_cases hh : p ∈ Z i
      · exact congrArg (· * inX L.appT ψ p) (hp hh)
      · simp only [FX, hzX.2.2 p (fun h => hh (hψ.2.2 h)), mul_zero]
    have hKy : (∫ p, FY₁ ψ p) = ∫ p, (R i).H p * inY L.app ψ p := by
      apply integral_congr_ae
      filter_upwards [(ae_restrict_iff' (hZ i).measurableSet).1 (hH i)] with p hp
      by_cases hh : p ∈ Z i
      · exact congrArg (· * inY L.app ψ p) (hp hh)
      · simp only [FY₁, hzY.2.2 p (fun h => hh (hψ.2.2 h)), mul_zero]
    have hw := (R i).mixed.2 ψ hψ
    exact ⟨hiX, hiY, hiT, hKx.trans hw.1, hKy.trans hw.2⟩
  have hXadd (ψ χ : P n → ℂ) (hψ : TestOn X ψ) (hχ : TestOn X χ) :
      FX (ψ + χ) = FX ψ + FX χ := by
    funext p
    have hψ' : tsupport ψ ⊆ (U : Set (E n)) ×ˢ univ :=
      hψ.2.2.trans fun _ h => ⟨hWU h.1.1, mem_univ _⟩
    have hχ' : tsupport χ ⊆ (U : Set (E n)) ×ˢ univ :=
      hχ.2.2.trans fun _ h => ⟨hWU h.1.1, mem_univ _⟩
    by_cases hp : p.1 ∈ U
    · have hs : ContDiff ℝ ∞ (fun x : E n => (x, p.2)) := contDiff_id.prodMk contDiff_const
      change H p * L.appT (fun x => ψ (x, p.2) + χ (x, p.2)) p.1 = _
      have hApp : L.appT (fun x => ψ (x, p.2) + χ (x, p.2)) p.1 =
          L.appT (fun x => ψ (x, p.2)) p.1 + L.appT (fun x => χ (x, p.2)) p.1 :=
        C6.appT_add hL U.isOpen (hψ.1.comp hs) (hχ.1.comp hs) hp
      rw [hApp]
      simp only [FX, Pi.add_apply, inX, mul_add]
    · have hps : p ∉ (U : Set (E n)) ×ˢ univ := fun h => hp h.1
      have hsum : tsupport (ψ + χ) ⊆ (U : Set (E n)) ×ˢ univ :=
        (tsupport_add ψ χ).trans (union_subset hψ' hχ')
      have hzψ := (goodX_appT hL U.isOpen) ψ hψ.1 hψ.2.1 hψ'
      have hzχ := (goodX_appT hL U.isOpen) χ hχ.1 hχ.2.1 hχ'
      have hzsum := (goodX_appT hL U.isOpen) (ψ + χ) (hψ.1.add hχ.1) (hψ.2.1.add hχ.2.1) hsum
      simp only [FX, Pi.add_apply, hzψ.2.2 p (fun h => hps (hψ' h)),
        hzχ.2.2 p (fun h => hps (hχ' h)), hzsum.2.2 p (fun h => hps (hsum h)), mul_zero, add_zero]
  have hYadd (ψ χ : P n → ℂ) (hψ : TestOn X ψ) (hχ : TestOn X χ) :
      (FY₁ - FY₂) (ψ + χ) = (FY₁ - FY₂) ψ + (FY₁ - FY₂) χ := by
    funext p
    have hs : ContDiff ℝ ∞ (fun y : E n => (p.1, y)) := contDiff_const.prodMk contDiff_id
    have hApp : L.app (fun y => ψ (p.1, y) + χ (p.1, y)) p.2 =
        L.app (fun y => ψ (p.1, y)) p.2 + L.app (fun y => χ (p.1, y)) p.2 :=
      C6.app_add L (hψ.1.comp hs) (hχ.1.comp hs) p.2
    have ht (a b : Fin n) :
        d2 (fun y => ψ (p.1, y) + χ (p.1, y)) a b p.2 =
          d2 (fun y => ψ (p.1, y)) a b p.2 + d2 (fun y => χ (p.1, y)) a b p.2 :=
      C6.d2_add ((hψ.1.comp hs).contDiffAt.of_le (by simp))
        ((hχ.1.comp hs).contDiffAt.of_le (by simp)) a b
    simp only [FY₁, FY₂, Pi.sub_apply, Pi.add_apply, inY, T, hApp, ht,
      mul_add, Finset.sum_add_distrib]
    ring
  have hx0 : FX 0 = 0 := by
    funext p
    simp [FX, inX, Op.appT, d1, d2]
  have hY0 : (FY₁ - FY₂) 0 = 0 := by
    funext p
    simp [FY₁, FY₂, inY, T, Op.app, Op.jet, d2]
  have hx := contact_test_eq_zero_of_cover Z hZ hxZ (fun i => (R i).sub) FX hXadd hx0
    (fun i ψ hψ => ⟨(hsmall i ψ hψ).1, (hsmall i ψ hψ).2.2.2.1⟩) hφ
  have hy := contact_test_eq_zero_of_cover Z hZ hxZ (fun i => (R i).sub) (FY₁ - FY₂) hYadd hY0
    (fun i ψ hψ => by
      obtain ⟨_, h₁, h₂, _, he⟩ := hsmall i ψ hψ
      refine ⟨h₁.sub h₂, ?_⟩
      change (∫ p, FY₁ ψ p - FY₂ ψ p) = 0
      rw [integral_sub h₁ h₂, he, sub_self]) hφ
  have iy₁ : Integrable (FY₁ φ) := by
    obtain ⟨s, hs⟩ := hφ.2.1.isCompact.elim_finite_subcover Z hZ (hφ.2.2.trans hxZ)
    have hlocalInt (t₀ : Finset t) (ψ : P n → ℂ) (hψ : TestOn (⋃ i ∈ t₀, Z i) ψ) :
        Integrable (FY₁ ψ) := by
      induction t₀ using Finset.induction_on generalizing ψ with
      | empty =>
          have hz : ψ = 0 := by
            funext p
            apply image_eq_zero_of_notMem_tsupport
            simp at hψ
            exact fun hp => by simpa using hψ.2.2 hp
          rw [hz]
          have h0 : FY₁ 0 = 0 := by funext p; simp [FY₁, inY, Op.app, Op.jet]
          rw [h0]
          exact integrable_zero _ _ _
      | insert i t hi ih =>
          rw [Finset.set_biUnion_insert] at hψ
          obtain ⟨ψ₁, ψ₂, h₁, h₂, hsum⟩ := contact_test_split (hZ i) hψ
            (isOpen_iUnion fun j => isOpen_iUnion fun _ => hZ j)
          rw [hsum]
          have he : FY₁ (ψ₁ + ψ₂) = FY₁ ψ₁ + FY₁ ψ₂ := by
            funext p
            have hs : ContDiff ℝ ∞ (fun y : E n => (p.1, y)) := contDiff_const.prodMk contDiff_id
            change H p * L.app (fun y => ψ₁ (p.1, y) + ψ₂ (p.1, y)) p.2 = _
            have hApp : L.app (fun y => ψ₁ (p.1, y) + ψ₂ (p.1, y)) p.2 =
                L.app (fun y => ψ₁ (p.1, y)) p.2 + L.app (fun y => ψ₂ (p.1, y)) p.2 :=
              C6.app_add L (h₁.1.comp hs) (h₂.1.comp hs) p.2
            rw [hApp]
            simp [FY₁, inY, mul_add]
          rw [he]
          exact (hsmall i ψ₁ h₁).2.1.add (ih ψ₂ h₂)
    exact hlocalInt s φ ⟨hφ.1, hφ.2.1, hs⟩
  have iy₂ : Integrable (FY₂ φ) := by
    have he : FY₂ φ = FY₁ φ - (FY₁ - FY₂) φ := by ext p; simp
    rw [he]
    exact iy₁.sub hy.1
  refine ⟨hx.2, ?_⟩
  have hz := hy.2
  change (∫ p, FY₁ φ p - FY₂ φ p) = 0 at hz
  rw [integral_sub iy₁ iy₂] at hz
  exact sub_eq_zero.1 hz

end MixedGluing

section General

variable {d : ℕ} [NeZero d] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace d) N]

theorem contact_KX_vanish : KX_vanishStmt d N := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 :=
    ⟨d - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne d)).symm⟩
  exact contact_KX_vanish_succ

end General

end LocalCalderon.Global

#print axioms LocalCalderon.Global.contact_cross_of_correctedKernel
#print axioms LocalCalderon.Global.contact_KX_vanish
