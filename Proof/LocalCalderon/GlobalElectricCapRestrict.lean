module

public import Proof.LocalCalderon.GlobalG11G8ChartPack
public import Proof.LocalCalderon.GlobalG11G8Matrix
public import Proof.LocalCalderon.GlobalG11G8Chart
public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalPatchCapExt
import Proof.LocalCalderon.GlobalElectricCapApprox
import Proof.LocalCalderon.GaugeSufficiencyAlg
import Proof.LocalCalderon.WeakGreenLp
import Proof.LocalCalderon.TransportBridge
import Proof.LocalCalderon.TransportPiece
import Proof.LocalCalderon.GlobalCapTensorL2
import Mathlib

/-! # Cap restriction and boundedness

The boundedness argument adapts the G8 half-ball bootstrap to bounded forcing after
subtracting a smooth trace lift. For C6, local smooth chart extensions transport the
weak second derivatives. Away from the attachment the chart change also preserves the
face, so the zero-trace argument uses the existing ghost transport. Interior tests
transport by the cap volume identity and the invariant inverse-Gram contraction.
-/

@[expose] public section
noncomputable section
namespace LocalCalderon.G8
open Set MeasureTheory Filter TopologicalSpace TauCeti LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

private def component : Bool → ℂ →L[ℝ] ℝ
  | false => Complex.reCLM
  | true => Complex.imCLM

private theorem abs_component (l : Bool) (z : ℂ) : |component l z| ≤ ‖z‖ := by
  cases l
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private theorem norm_le_components (z : ℂ) : ‖z‖ ≤ ∑ l : Bool, |component l z| := by
  simpa [Fintype.sum_bool, component, add_comm] using Complex.norm_le_abs_re_add_abs_im z

/-- The real and imaginary parts satisfy the coupled estimate when the lower-order coefficients
are essentially bounded on a chart half-ball. -/
theorem bdry_complex_forced {O : Set (E n)} (hO : IsOpen O)
    {B : Opens (E n)} (hBO : closure (B : Set (E n)) ⊆ O)
    (hBc : IsCompact (closure (B : Set (E n))))
    {U : E n → ℂ} {D : Fin n → E n → ℂ} {w : Fin n → Fin n → E n → ℂ}
    (hU : LocalL2 (O ∩ range (𝓡∂ n)) U)
    (hD : ∀ i, WeakPartial (O ∩ range (𝓡∂ n)) i U (D i))
    (hw : ∀ i j, WeakPartial (O ∩ range (𝓡∂ n)) j (D i) (w i j))
    (hb : ByParts (O ∩ range (𝓡∂ n)) 0 U (D 0))
    {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ContinuousOn a (O ∩ range (𝓡∂ n)))
    (hap : ∀ x ∈ O ∩ range (𝓡∂ n), (a x).PosDef)
    {b : Fin n → E n → ℂ} {c G : E n → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ᵐ x ∂volume.restrict ((B ⊓ Hn n : Opens (E n)) : Set (E n)),
      (∀ j, ‖b j x‖ ≤ C) ∧ ‖c x‖ ≤ C ∧ ‖G x‖ ≤ C)
    (heq : ∀ᵐ x ∂volume.restrict ((B ⊓ Hn n : Opens (E n)) : Set (E n)),
      (∑ i, ∑ j, (a x i j : ℂ) * w j i x) = G x + c x * U x + ∑ j, b j x * D j x)
    {x₀ : E n} (hx₀ : x₀ ∈ B) :
    ∃ r > 0, _root_.Metric.ball x₀ r ⊆ B ∧ ∃ C',
      ∀ᵐ x ∂volume.restrict ((Hn n : Set (E n)) ∩ _root_.Metric.ball x₀ r), ‖U x‖ ≤ C' := by
  classical
  let Ω := B ⊓ Hn n
  have hΩ : closure (Ω : Set (E n)) ⊆ O ∩ range (𝓡∂ n) := by
    refine closure_minimal ?_ ((isClosed_closure (s := (B : Set (E n)))).inter
      (𝓡∂ n).isClosed_range) |>.trans ?_
    · intro y hy
      exact ⟨subset_closure hy.1, mem_range_iff.2 (le_of_lt hy.2)⟩
    · exact inter_subset_inter hBO Subset.rfl
  choose v hv0 hv hvg hvh using
    fun l => package_halfBall hO hBO hBc hU hD hw hb (component l)
  let f : Bool → E n → ℝ := fun l x =>
    traceCLM ℝ (E n) (matrixCLM (a x) ∘L Wkp.iteratedGradient 1 (v l) x)
  have ha' : ContinuousOn (fun x => matrixCLM (a x)) (O ∩ range (𝓡∂ n)) :=
    matrixCLM.continuous.comp_continuousOn ha
  have hm : AEStronglyMeasurable (fun x => matrixCLM (a x)) (volume.restrict (Ω : Set (E n))) :=
    (ha'.mono (subset_closure.trans hΩ)).aestronglyMeasurable Ω.isOpen.measurableSet
  have hfm (l) : AEStronglyMeasurable (f l) (volume.restrict (Ω : Set (E n))) := by
    apply (traceCLM ℝ (E n)).continuous.comp_aestronglyMeasurable
    have hcomp : Continuous (fun p : (E n →L[ℝ] E n) × (E n →L[ℝ] E n) => p.1 ∘L p.2) := by
      fun_prop
    exact hcomp.comp_aestronglyMeasurable (hm.prodMk (Lp.aestronglyMeasurable _))
  have hcf (l) : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)),
      f l x = component l (G x + c x * U x + ∑ j, b j x * D j x) := by
    filter_upwards [heq, hvh l] with x hx hh
    change traceCLM ℝ (E n) (matrixCLM (a x) ∘L Wkp.iteratedGradient 1 (v l) x) = _
    rw [hh, matrixCLM_trace, ← hx, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul (component l) (a x i j) (w j i x)).symm
  have hdom' : Dom ((n + 1 : ℕ) * C) (Ω : Set (E n))
      (fun l => Wkp.value 2 (v l)) (fun l => grad (v l)) f := by
    intro l
    filter_upwards [hdom, hcf l, ae_all_iff.2 hv, ae_all_iff.2 hvg] with x hx hf hxv hxg
    let S := ∑ k : Bool, (|Wkp.value 2 (v k) x| + ‖grad (v k) x‖)
    change |f l x| ≤ (n + 1 : ℕ) * C * (1 + S)
    have hSn : 0 ≤ S := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (norm_nonneg _)
    have huS : ‖U x‖ ≤ S := calc
      ‖U x‖ ≤ ∑ k : Bool, |component k (U x)| := norm_le_components _
      _ ≤ S := Finset.sum_le_sum fun k _ => by rw [hxv k]; exact le_add_of_nonneg_right (norm_nonneg _)
    have hdS (j) : ‖D j x‖ ≤ S := calc
      ‖D j x‖ ≤ ∑ k : Bool, |component k (D j x)| := norm_le_components _
      _ ≤ S := Finset.sum_le_sum fun k _ => by
        have he : grad (v k) x j = component k (D j x) := by rw [hxg k, vecOf_apply]; rfl
        have hn : |component k (D j x)| ≤ ‖grad (v k) x‖ := by
          rw [← he, ← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (grad (v k) x) j
        exact hn.trans (le_add_of_nonneg_left (abs_nonneg _))
    rw [hf]
    calc
      _ ≤ ‖G x + c x * U x + ∑ j, b j x * D j x‖ := abs_component _ _
      _ ≤ ‖G x‖ + ‖c x * U x‖ + ∑ j, ‖b j x * D j x‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
      _ ≤ C + C * S + ∑ _j : Fin n, C * S := by
        simp only [norm_mul]
        exact add_le_add (add_le_add hx.2.2 (mul_le_mul hx.2.1 huS (norm_nonneg _) hC))
          (Finset.sum_le_sum fun j _ => mul_le_mul (hx.1 j) (hdS j) (norm_nonneg _) hC)
      _ ≤ _ := by simp; nlinarith
  obtain ⟨r, hr, hrB, K, hK⟩ := bdry_bdd_E (Ω := Ω) (U := B)
    (by change ((B : Set (E n)) ∩ (Hn n : Set (E n))) ∩ B = _
        rw [inter_right_comm, inter_self, inter_comm])
    hm (fun x _ => by
      by_cases hx : x ∈ closure (Ω : Set (E n))
      · exact (ha' x (hΩ hx)).mono (subset_closure.trans hΩ)
      · exact continuousWithinAt_of_notMem_closure hx)
    (fun x _ hx => matrixCLM_elliptic (hap x (hΩ hx)))
    v hv0 f hfm (fun _ => Eventually.of_forall fun _ => rfl) (by positivity) hdom' hx₀
  let T := (Hn n : Set (E n)) ∩ _root_.Metric.ball x₀ r
  have heT : (((Ω ⊓ ⟨_root_.Metric.ball x₀ r, _root_.Metric.isOpen_ball⟩) : Opens (E n)) :
      Set (E n)) = T := by
    change ((B : Set (E n)) ∩ (Hn n : Set (E n))) ∩ _root_.Metric.ball x₀ r = T
    rw [inter_assoc, inter_eq_right.2 (inter_subset_right.trans hrB)]
  refine ⟨r, hr, hrB, 2 * K, ?_⟩
  have hKT (l) : ∀ᵐ x ∂volume.restrict T, |Wkp.value 2 (v l) x| ≤ K := heT ▸ hK l
  have hVT (l) := ae_restrict_of_ae_restrict_of_subset
    (show T ⊆ (Ω : Set (E n)) from fun y hy => ⟨hrB hy.2, hy.1⟩) (hv l)
  filter_upwards [ae_all_iff.2 hKT, ae_all_iff.2 hVT] with x hx hxv
  calc
    ‖U x‖ ≤ ∑ k : Bool, |component k (U x)| := norm_le_components _
    _ ≤ ∑ _k : Bool, K := Finset.sum_le_sum fun k _ => by
      simpa only [hxv k, Function.comp_apply] using hx k
    _ = 2 * K := by simp

open Set MeasureTheory Filter TopologicalSpace LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal Matrix

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
local notation "J" => 𝓡∂ (m + 1)

set_option maxHeartbeats 1000000 in
/-- A solution with smooth trace and bounded source is locally bounded in its chart. -/
theorem chart_bound_forced [CompactSpace M] {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {u F h : M → ℂ} {Du : Form (m + 1) M} (hF : MemLp F 2 μ)
    (hh : ContMDiff J 𝓘(ℝ, ℂ) ∞ h) (htr : H2Trace u Du h)
    (heqM : ∀ v : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ v → EqOn v 0 ((J).boundary M) →
      greenPair g μ A q u Du v = ∫ x, F x * v x ∂μ)
    (p : M) {O : Set (E (m + 1))} (hO : IsOpen O) (hT : (extChartAt J p).target = O ∩ range J)
    {B : Opens (E (m + 1))} (hBO : closure (B : Set (E (m + 1))) ⊆ O)
    (hBc : IsCompact (closure (B : Set (E (m + 1)))))
    {C_F : ℝ} (hFbd : ∀ᵐ y ∂volume.restrict ((B ⊓ Hn (m + 1) : Opens (E (m + 1))) : Set (E (m + 1))),
      ‖F ((extChartAt J p).symm y)‖ ≤ C_F)
    {x₀ : E (m + 1)} (hx₀ : x₀ ∈ B) :
    ∃ r > 0, _root_.Metric.ball x₀ r ⊆ B ∧ ∃ C,
      ∀ᵐ y ∂volume.restrict ((Hn (m + 1) : Set (E (m + 1))) ∩ _root_.Metric.ball x₀ r),
        ‖u ((extChartAt J p).symm y)‖ ≤ C := by
  have := hμ.isFiniteMeasure
  let e := extChartAt J p
  let U := u ∘ e.symm
  let D (i : Fin (m + 1)) y := Du (e.symm y) (frame p y i)
  let Jd y := Real.sqrt (coeff g p y).det
  let gi y := (coeff g p y)⁻¹
  let α (i : Fin (m + 1)) y := A (e.symm y) (frame p y i)
  let Q := q ∘ e.symm
  let Fc := F ∘ e.symm
  obtain ⟨hU, hD₀, hb⟩ := htr p
  have hD := fun i => (hD₀ i).1
  choose w hw using fun i j => (hD₀ i).2 j
  let L := h ∘ e.symm
  let DL := dhk (m := m) h p
  let WL i j := dpart j (DL i)
  let U₀ := U - L
  let D₀ i := D i - DL i
  let W₀ i j := w i j - WL i j
  have hTrel := chartTarget_relOpen (n := m + 1) p
  have hZ := htr.ztm hh p
  have hU₀ : LocalL2 e.target U₀ := hZ.localL2
  have hD₀' (i) : WeakPartial e.target i U₀ (D₀ i) := hZ.weakPartial hTrel i
  have hW₀ (i j) : WeakPartial e.target j (D₀ i) (W₀ i j) :=
    weakPartial_sub (hw i j) (weakPartial_of_contDiffOn hTrel (contDiffOn_dhk hh p i) j)
  have hb₀ : ByParts e.target 0 U₀ (D₀ 0) := hZ.byParts 0
  have hL : ContDiffOn ℝ ∞ L e.target := contDiffOn_comp_symm hh p
  have hDL (i) : ContDiffOn ℝ ∞ (DL i) e.target := contDiffOn_dhk hh p i
  have hWL (i j) : ContDiffOn ℝ ∞ (WL i j) e.target := contDiffOn_dpart hTrel (hDL i) j
  have hJd := sqrtDet_contDiffOn g p
  have hgi := coeffInv_contDiffOn g p
  have hα (i) : ContDiffOn ℝ ∞ (α i) e.target := hA p i
  have hQU : LocalL2 e.target (fun y => Q y * U y) := localL2_chart_mul_top hμ p hq hU
  have hFc : LocalL2 e.target Fc := localL2_chart_of_memLp hμ p hF
  have heqC := fun (φ : E (m + 1) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ e.target) (hpos : ∀ y ∈ tsupport φ, 0 < y 0) =>
    chart_weakEq hμ heqM p hφ hc hs hpos
  change LocalL2 e.target U at hU
  change ∀ i, WeakPartial e.target i U (D i) at hD
  change ∀ i j, WeakPartial e.target j (D i) (w i j) at hw
  change ContDiffOn ℝ ∞ Jd e.target at hJd
  change ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) e.target at hgi
  change e.target = _ at hT
  rw [hT] at hU hD hw hJd hgi hα hQU hFc heqC hU₀ hD₀' hW₀ hb₀ hL hDL hWL
  obtain ⟨hG, heq⟩ := forcing_eq hO hU hD hJd hgi hα hQU hFc heqC
  have ha (i j) : ContDiffOn ℝ ∞ (fun y => (principal Jd gi y i j : ℂ)) (O ∩ range J) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hJd.mul (hgi j i))
  have hp : ContinuousOn (principal Jd gi) (O ∩ range J) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (hJd.mul (hgi j i)).continuousOn
  have hp' (y) (hy : y ∈ O ∩ range J) : (principal Jd gi y).PosDef := by
    have hy' : y ∈ e.target := hT ▸ hy
    exact ((coeff_posDef g p hy').inv.transpose).smul (Real.sqrt_pos.2 (coeff_det_pos g p hy'))
  let Ω := B ⊓ Hn (m + 1)
  let K := closure (B : Set (E (m + 1))) ∩ range J
  have hK : IsCompact K := hBc.inter_right (𝓡∂ (m + 1)).isClosed_range
  have hKT : K ⊆ O ∩ range J := inter_subset_inter hBO Subset.rfl
  have hΩK : (Ω : Set (E (m + 1))) ⊆ K := fun y hy =>
    ⟨subset_closure hy.1, mem_range_iff.2 (le_of_lt hy.2)⟩
  have hΩI : (Ω : Set (E (m + 1))) ⊆ O ∩ {y | 0 < y 0} :=
    inter_subset_inter (subset_closure.trans hBO) Subset.rfl
  let b := firstCoeff Jd gi α
  let c₀ := zeroCoeff Jd gi α
  let c := fun y => c₀ y + (Jd y : ℂ) * Q y
  have hpe := principal_ae hO ha (fun i => (hD i).1) hw hG
    (fun φ hφ hc hs => by
      simpa only [principal, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
        using heq φ hφ hc hs)
  let ν := volume.restrict (Ω : Set (E (m + 1)))
  let H := fun y => -(Jd y : ℂ) * Fc y + c y * L y + (∑ j, b j y * DL j y) -
    (∑ i, ∑ j, (principal Jd gi y i j : ℂ) * WL j i y)
  have hce : ∀ᵐ y ∂ν, (∑ i, ∑ j, (principal Jd gi y i j : ℂ) * W₀ j i y) =
        H y + c y * U₀ y + ∑ j, b j y * D₀ j y := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩI hpe] with y hy
    simp only [W₀, H, U₀, D₀, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hy, principal_rhs]
    simp only [neg_mul, sub_eq_add_neg, c, c₀, b]
    abel
  have hbounded {f : E (m + 1) → ℂ} (hf : ContinuousOn f (O ∩ range J)) : MemLp f ⊤ ν := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKT)
    exact memLp_top_of_bound ((hf.mono (hΩK.trans hKT)).aestronglyMeasurable
      Ω.isOpen.measurableSet) C
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun y hy => hC y (hΩK hy))
  have hJtop : MemLp (fun y => (Jd y : ℂ)) ⊤ ν :=
    hbounded (Complex.continuous_ofReal.comp_continuousOn hJd.continuousOn)
  have hQtop : MemLp Q ⊤ ν := by
    have hm := (localL2_chart_of_memLp hμ p (hq.mono_exponent (p := 2) le_top))
    obtain ⟨C, hC⟩ := Thm21.GK0.ae_bound_of_memLp_top hq
    have hΩT : (Ω : Set (E (m + 1))) ⊆ e.target := hT ▸ hΩK.trans hKT
    exact memLp_top_of_bound ((hm K (hT ▸ hKT) hK).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono_set _ hΩK)) C (chart_ae hμ p hΩT hC)
  have hFtop : MemLp Fc ⊤ ν := memLp_top_of_bound
    ((hFc K hKT hK).aestronglyMeasurable.mono_measure (Measure.restrict_mono_set _ hΩK)) C_F hFbd
  have hbt (j) : MemLp (b j) ⊤ ν := hbounded (firstCoeff_continuous hO hJd hgi hα j)
  have hct : MemLp c ⊤ ν :=
    (hbounded (zeroCoeff_continuous hO hJd hgi hα)).add (hJtop.mul hQtop)
  have hfirst : MemLp (fun y => ∑ j, b j y * DL j y) ⊤ ν :=
    memLp_finsetSum Finset.univ fun j _ => (hbt j).mul (hbounded (hDL j).continuousOn)
  have hsecond : MemLp (fun y => ∑ i, ∑ j, (principal Jd gi y i j : ℂ) * WL j i y) ⊤ ν :=
    memLp_finsetSum Finset.univ fun i _ => memLp_finsetSum Finset.univ fun j _ =>
      (hbounded (ha i j).continuousOn).mul (hbounded (hWL j i).continuousOn)
  have hHt : MemLp H ⊤ ν :=
    (((hJtop.neg.mul hFtop).add (hct.mul (hbounded hL.continuousOn))).add hfirst).sub hsecond
  choose Cb hCb using fun j => Thm21.GK0.ae_bound_of_memLp_top (hbt j)
  obtain ⟨Cc, hCc⟩ := Thm21.GK0.ae_bound_of_memLp_top hct
  obtain ⟨CG, hCG⟩ := Thm21.GK0.ae_bound_of_memLp_top hHt
  let C := (∑ j, max 0 (Cb j)) + max 0 Cc + max 0 CG
  have hC : 0 ≤ C := by positivity
  have hdom : ∀ᵐ y ∂ν, (∀ j, ‖b j y‖ ≤ C) ∧ ‖c y‖ ≤ C ∧ ‖H y‖ ≤ C := by
    filter_upwards [ae_all_iff.2 hCb, hCc, hCG] with y hy hyc hyG
    refine ⟨fun j => (hy j).trans ?_, hyc.trans ?_, hyG.trans ?_⟩
    · have h1 := Finset.single_le_sum (f := fun i => max 0 (Cb i))
        (fun i _ => le_max_left _ _) (Finset.mem_univ j)
      dsimp [C]
      linarith [le_max_right 0 (Cb j), le_max_left 0 Cc, le_max_left 0 CG]
    · dsimp [C]
      linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i => max 0 (Cb i))
        (fun i _ => le_max_left _ _), le_max_right 0 Cc, le_max_left 0 CG]
    · dsimp [C]
      linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i => max 0 (Cb i))
        (fun i _ => le_max_left _ _), le_max_left 0 Cc, le_max_right 0 CG]
  obtain ⟨r, hr, hrB, C₀, hC₀⟩ := bdry_complex_forced hO hBO hBc hU₀ hD₀' hW₀ hb₀ hp hp' hC hdom hce hx₀
  obtain ⟨CL, hCL⟩ := hK.exists_bound_of_continuousOn (hL.continuousOn.mono hKT)
  refine ⟨r, hr, hrB, C₀ + CL, ?_⟩
  filter_upwards [hC₀, ae_restrict_mem ((Hn (m + 1)).isOpen.inter _root_.Metric.isOpen_ball).measurableSet]
    with y hy hyT
  exact (norm_le_norm_sub_add (U y) (L y)).trans
    (add_le_add hy (hCL y (hΩK ⟨hrB hyT.2, hyT.1⟩)))


private theorem locallyBounded_forced_succ [CompactSpace M] {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {F : M → ℂ} (hF : MemLp F 2 μ) {C_F : ℝ} (hFb : ∀ᵐ x ∂μ, ‖F x‖ ≤ C_F)
    {u h : M → ℂ} {Du : Form (m + 1) M}
    (hh : ContMDiff J 𝓘(ℝ, ℂ) ∞ h) (htr : H2Trace u Du h)
    (heqM : ∀ v : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ v → EqOn v 0 ((J).boundary M) →
      greenPair g μ A q u Du v = ∫ x, F x * v x ∂μ)
    (p : M) : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∃ C, ∀ᵐ x ∂μ.restrict V, ‖u x‖ ≤ C := by
  let e := extChartAt J p
  have hep : e p ∈ e.target := mem_extChartAt_target p
  have hpes : p ∈ e.source := mem_extChartAt_source p
  obtain ⟨O, hO, hT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  change e.target = _ at hT
  have heO : e p ∈ O := by exact (hT ▸ hep).1
  obtain ⟨s, hs, hsO⟩ := _root_.Metric.mem_nhds_iff.1 (hO.mem_nhds heO)
  let ρ := s / 2
  have hρ : 0 < ρ := half_pos hs
  have hρs : ρ < s := half_lt_self hs
  let B : Opens (E (m + 1)) := ⟨_root_.Metric.ball (e p) ρ, _root_.Metric.isOpen_ball⟩
  have hBO : closure (B : Set (E (m + 1))) ⊆ O :=
    _root_.Metric.closure_ball_subset_closedBall.trans
      ((_root_.Metric.closedBall_subset_ball hρs).trans hsO)
  have hBc : IsCompact (closure (B : Set (E (m + 1)))) :=
    (isCompact_closedBall (e p) ρ).of_isClosed_subset isClosed_closure
      _root_.Metric.closure_ball_subset_closedBall
  let W := ((B ⊓ G6.Hn (m + 1) : Opens (E (m + 1))) : Set (E (m + 1)))
  have hWT : W ⊆ e.target := by
    rw [hT]
    exact fun y hy => ⟨hBO (subset_closure hy.1), mem_range_iff.2 (le_of_lt hy.2)⟩
  obtain ⟨a, ha, haB, C, hC⟩ := chart_bound_forced hμ hA hq hF hh htr heqM
    p hO hT hBO hBc
    (chart_ae hμ p hWT hFb) (_root_.Metric.mem_ball_self hρ)
  let T := _root_.Metric.ball (e p) a
  let V := e.source ∩ e ⁻¹' T
  have hV : IsOpen V := (continuousOn_extChartAt (I := J) p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) _root_.Metric.isOpen_ball
  refine ⟨V, hV, ⟨hpes, _root_.Metric.mem_ball_self ha⟩, C, ?_⟩
  have hC' := (ae_restrict_iff' ((G6.Hn (m + 1)).isOpen.measurableSet.inter
    _root_.Metric.isOpen_ball.measurableSet)).1 hC
  have hcv : ∀ᵐ z ∂μ.restrict e.source, z ∈ V → ‖u z‖ ≤ C := by
    apply (hμ.ae_iff_chart p _).2
    filter_upwards [ae_restrict_mem (measurableSet_extChartAt_target p),
      ae_restrict_of_ae (G6.ae_ne_face (n := m + 1)), ae_restrict_of_ae hC'] with y hy hy0 hc hz
    have hpos : y ∈ G6.Hn (m + 1) :=
      lt_of_le_of_ne (mem_range_iff.1 (hT ▸ hy).2) (Ne.symm hy0)
    have hyT : y ∈ T := by
      have hz' : e (e.symm y) ∈ T := hz.2
      rwa [e.right_inv hy] at hz'
    exact hc ⟨hpos, hyT⟩
  filter_upwards [ae_restrict_mem hV.measurableSet,
    ae_restrict_of_ae_restrict_of_subset (show V ⊆ e.source from inter_subset_left) hcv] with y hy hc
  exact hc hy


end LocalCalderon.G8

namespace LocalCalderon.Global.ElectricCap
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

private theorem memLp_top_of_h2Trace_succ {m : ℕ}
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {F : M → ℂ} (hF : MemLp F ⊤ μ) {u h : M → ℂ} {Du : Form (m + 1) M}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (htr : H2Trace u Du h)
    (heqM : ∀ v : M → ℂ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ v →
      EqOn v 0 ((𝓡∂ (m + 1)).boundary M) →
      greenPair g μ A q u Du v = ∫ x, F x * v x ∂μ) : MemLp u ⊤ μ := by
  have := hμ.isFiniteMeasure
  obtain ⟨C_F, hFb⟩ := Thm21.GK0.ae_bound_of_memLp_top hF
  choose V hVo hp C hC using fun p =>
    G8.locallyBounded_forced_succ hμ hA hq (hF.mono_exponent le_top) hFb hh htr heqM p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hVo (fun p _ => mem_iUnion.2 ⟨p, hp p⟩)
  have hu2 := hμ.memLp_two_of_localL2 (fun p => (htr p).1)
  have hV (p : M) : MemLp u ⊤ (μ.restrict (V p)) :=
    memLp_top_of_bound hu2.aestronglyMeasurable.restrict (C p) (hC p)
  have hcover : (⋃ p ∈ t, V p) = univ := univ_subset_iff.1 ht
  simpa [hcover] using memLp_biUnion V hV t

/-- Bounded Dirichlet sources give essentially bounded solutions on the compact manifold. -/
theorem memLp_top_of_weakDirichlet : memLp_top_of_weakDirichletStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A hA q hq u Du F hF hu
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have := hμ.isFiniteMeasure
  exact memLp_top_of_h2Trace_succ M hμ hA hq hF contMDiff_const
    (G6.h2Trace_of_weakDirichlet_succ hμ hA hq (hF.mono_exponent le_top) hu) hu.2

/-- Smooth traces yield bounded solutions after subtraction of the local lift. -/
theorem memLp_top_of_solution : memLp_top_of_solutionStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A hA q hq Γ u Du h hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact memLp_top_of_h2Trace_succ M hμ hA hq (F := 0) MemLp.zero hs.1.1 hs.2.1
    (fun v hv hb => by simpa using hs.2.2 v hv hb)

#print axioms memLp_top_of_weakDirichlet
#print axioms memLp_top_of_solution

end LocalCalderon.Global.ElectricCap

public section
namespace LocalCalderon.Global.ElectricCap
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- An interior test transports through the cap embedding and extends smoothly by zero. -/
theorem smooth_capExt_test {Γ : Set M} (c : Cap n Γ) {v : M → ℂ}
    (hv : ContMDiff J Cc ∞ v) (hs : tsupport v ⊆ (J).interior M) :
    ContMDiff J Cc ∞ (capExt c v) ∧ tsupport (capExt c v) ⊆ c.emb '' tsupport v := by
  have hinj := c.left_inv.injective
  have ha (x : M) (hx : x ∉ c.emb '' tsupport v) : capExt c v x = 0 := by
    by_cases hr : x ∈ range c.emb
    · obtain ⟨z, rfl⟩ := hr
      exact (hinj.extend_apply v 0 z).trans
        (image_eq_zero_of_notMem_tsupport fun hz => hx ⟨z, hz, rfl⟩)
    · exact Function.extend_apply' _ _ _ hr
  have hclosed := (isClosed_tsupport v).isCompact.image c.smooth.continuous |>.isClosed
  have hsubset : tsupport (capExt c v) ⊆ c.emb '' tsupport v :=
    closure_minimal (fun x hx => by
      by_contra h
      exact hx (ha x h)) hclosed
  refine ⟨fun x => ?_, hsubset⟩
  by_cases hx : x ∈ c.emb '' tsupport v
  · let W := (J).interior M \ closure c.E
    have hWo : IsOpen W := ((J).isOpen_interior (n := ∞) (by simp)).sdiff isClosed_closure
    have hsub : W ⊆ range c.emb := by
      rw [show W = _ from c.range_interior.symm]
      exact image_subset_range _ _
    have hxW : x ∈ W := by
      change x ∈ (J).interior M \ closure c.E
      rw [← c.range_interior]
      exact image_mono hs hx
    have hcomp := hv.comp_contMDiffOn (c.inv_smooth.mono hsub)
    have heq : EqOn (capExt c v) (v ∘ c.inv) W := by
      intro y hy
      obtain ⟨z, rfl⟩ := hsub hy
      exact (hinj.extend_apply v 0 z).trans (congrArg v (c.left_inv z).symm)
    exact ((hcomp.congr heq).contMDiffAt (hWo.mem_nhds hxW))
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsubset h)))

#print axioms smooth_capExt_test

end LocalCalderon.Global.ElectricCap

public section
noncomputable section
namespace LocalCalderon.Global.ElectricCap
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- The weak equation on interior tests survives restriction from the enlarged manifold. -/
theorem cap_homogeneous_on_interior_tests
    {Γ : Set M} (c : Cap n Γ) {g g' : Metric n M} {μ μ' : Measure M}
    (hμ : MetricVolume g μ) (hμ' : MetricVolume g' μ') (hg : CapMetric c g g')
    {A A' : Form n M} (hA : CapForm c A A') {q q' U F : M → ℂ}
    (hq : ∀ x, q' (c.emb x) = q x) (hF : ∀ x ∉ c.E, F x = 0)
    {DU : Form n M} (hu : WeakDirichlet g' μ' A' q' U DU F)
    {v : M → ℂ} (hv : ContMDiff J Cc ∞ v) (hs : tsupport v ⊆ (J).interior M) :
    greenPair g μ A q (U ∘ c.emb) (fun x => (DU (c.emb x)).comp (mfderiv J J c.emb x)) v = 0 := by
  obtain ⟨hv', hsup⟩ := smooth_capExt_test c hv hs
  let v' := capExt c v
  have hsub : tsupport v' ⊆ (J).interior M \ closure c.E := by
    change tsupport (capExt c v) ⊆ _
    rw [← c.range_interior]
    exact hsup.trans (image_mono hs)
  have hvzero : EqOn v' 0 ((J).boundary M) := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun hy =>
      disjoint_right.mp ((J).disjoint_interior_boundary (M := M)) hx (hsub hy).1)
  have hFv : (∫ x, F x * v' x ∂μ') = 0 := by
    rw [show (fun x => F x * v' x) = 0 from funext fun x => by
      by_cases hx : x ∈ tsupport v'
      · rw [hF x (fun he => (hsub hx).2 (subset_closure he)), zero_mul]; rfl
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]; rfl]
    simp
  have ht := (hu.2 v' hv' hvzero).trans hFv
  have hinj := c.left_inv.injective
  have hme := (c.smooth.continuous.isClosedEmbedding hinj).measurableEmbedding
  have hmap := capVolume n M c hμ hμ' hg
  have hcomp : v' ∘ c.emb = v := funext fun x => hinj.extend_apply v 0 x
  have hder (x : M) : (mfderiv J Cc v' (c.emb x)).comp (mfderiv J J c.emb x) =
      mfderiv J Cc v x := by
    rw [← mfderiv_comp x ((hv' (c.emb x)).mdifferentiableAt (by simp))
      ((c.smooth x).mdifferentiableAt (by simp)), hcomp]
  unfold greenPair at ht ⊢
  let K := fun x => ((∑ i : Fin n, ∑ j : Fin n, (((gram g' x)⁻¹ i j : ℝ) : ℂ) *
      (DU x (basisAt x i) + Complex.I * A' x (basisAt x i) * U x) *
      ((show ℂ from mfderiv J Cc v' x (basisAt x j)) - Complex.I * A' x (basisAt x j) * v' x))
      + q' x * U x * v' x)
  change (∫ x, K x ∂μ') = 0 at ht
  have hKzero : ∀ x ∉ range c.emb, K x = 0 := by
    intro x hx
    have hnx : x ∉ tsupport v' := fun h => hx ((hsup h).elim fun y hy => ⟨y, hy.2⟩)
    have h0 := image_eq_zero_of_notMem_tsupport hnx
    have h1 : mfderiv J Cc v' x = 0 := by
      rw [(notMem_tsupport_iff_eventuallyEq.mp hnx).mfderiv_eq (I := J) (I' := Cc),
        show mfderiv J Cc (0 : M → ℂ) x = 0 from mfderiv_const]
      exact ContinuousLinearMap.comp_zero _
    simp only [K, h0, h1, _root_.zero_apply, mul_zero, add_zero]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      change _ * ((0 : ℂ) - 0) = 0
      simp
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ hKzero), hmap, hme.integral_map] at ht
  convert ht using 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  let d := mfderiv J J c.emb x
  let α := DU (c.emb x) + (Complex.I * U (c.emb x)) • A' (c.emb x)
  let β := (show TangentSpace J (c.emb x) →L[ℝ] ℂ from mfderiv J Cc v' (c.emb x)) - (Complex.I * v' (c.emb x)) • A' (c.emb x)
  have hc := contraction_conformal g g' x (c.emb x) d 1 one_pos
    (fun a b => by simpa only [one_mul] using hg x a b) α β
  have hvx : v' (c.emb x) = v x := hinj.extend_apply v 0 x
  have hd (w : TangentSpace J x) : mfderiv J Cc v' (c.emb x) (d w) = mfderiv J Cc v x w :=
    DFunLike.congr_fun (hder x) w
  have hβ (w : TangentSpace J (c.emb x)) : β w =
      (show ℂ from mfderiv J Cc v' (c.emb x) w) -
        (Complex.I * v' (c.emb x)) * A' (c.emb x) w := by
    let Dv : TangentSpace J (c.emb x) →L[ℝ] ℂ := mfderiv J Cc v' (c.emb x)
    change (Dv - (Complex.I * v' (c.emb x)) • A' (c.emb x)) w = _
    rw [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rfl
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, (((gram g' (c.emb x))⁻¹ i j : ℝ) : ℂ) *
        (DU (c.emb x) (basisAt (c.emb x) i) + (Complex.I * U (c.emb x)) * A' (c.emb x) (basisAt (c.emb x) i)) *
        ((show ℂ from mfderiv J Cc v' (c.emb x) (basisAt (c.emb x) j)) -
          (Complex.I * v' (c.emb x)) * A' (c.emb x) (basisAt (c.emb x) j))) =
      ∑ i : Fin n, ∑ j : Fin n, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (DU (c.emb x) (d (basisAt x i)) + (Complex.I * U (c.emb x)) * A' (c.emb x) (d (basisAt x i))) *
        ((show ℂ from mfderiv J Cc v' (c.emb x) (d (basisAt x j))) -
          (Complex.I * v' (c.emb x)) * A' (c.emb x) (d (basisAt x j))) := by
    simpa only [Complex.ofReal_one, inv_one, one_mul, α, _root_.add_apply, hβ,
      _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply] using hc
  simp only [K, Function.comp_apply, hq, hvx]
  congr 1
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
        (DU (c.emb x) (d (basisAt x i)) + (Complex.I * U (c.emb x)) * A' (c.emb x) (d (basisAt x i))) *
        ((show ℂ from mfderiv J Cc v' (c.emb x) (d (basisAt x j))) -
          (Complex.I * v' (c.emb x)) * A' (c.emb x) (d (basisAt x j))) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [hd, hA x, hA x, hvx]
      rw [mul_right_comm Complex.I (A x (basisAt x i)), mul_right_comm Complex.I (A x (basisAt x j))]
      rfl
    _ = _ := hsum.symm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hvx, mul_right_comm Complex.I (U (c.emb x)), mul_right_comm Complex.I (v x)])

#print axioms cap_homogeneous_on_interior_tests

end LocalCalderon.Global.ElectricCap

public section
namespace LocalCalderon.Global.ElectricCap
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]

/-- The local weak (H^2) pullback needs the map to preserve the open half-spaces only.
A boundary point may map into the interior, as it does at the cap seam. -/
theorem weak_h2_comp_piece {S T : Set (E n)} {g : E n → E n}
    (hg : ContDiff ℝ ∞ g) (hdet : ∀ y ∈ S, (fderiv ℝ g y).det ≠ 0)
    (hST : MapsTo g S T) (hint : MapsTo g (interior S) (interior T))
    {u : E n → ℂ} {d : Fin n → E n → ℂ} {dd : Fin n → Fin n → E n → ℂ}
    (hu : LocalL2 T u) (hd : ∀ i, WeakPartial T i u (d i))
    (hdd : ∀ i j, WeakPartial T j (d i) (dd i j)) :
    LocalL2 S (fun y => u (g y)) ∧
    ∀ i, let D := fun y => ∑ k, (fderiv ℝ g y (axis i) k) • d k (g y)
      WeakPartial S i (fun y => u (g y)) D ∧
      ∀ j, ∃ W, WeakPartial S j D W := by
  refine ⟨localL2_comp hu hg hdet hST, fun i => ?_⟩
  let a (i k : Fin n) (y : E n) := fderiv ℝ g y (axis i) k
  have ha (i k) : ContDiff ℝ ∞ (a i k) := contDiff_fderiv_coeff hg i k
  have hLC (f : E n → ℂ) (hf : LocalL2 T f) :
      LocalL2 S (fun y => f (g y)) := localL2_comp hf hg hdet hST
  have hdet' (y) (hy : y ∈ interior S) := hdet y (interior_subset hy)
  refine ⟨⟨LocalL2.sum _ (fun k _ => LocalL2.smul_continuousOn (ha i k).continuous.continuousOn
      (hLC _ (hd k).1)), hasWeakLineDerivOn_comp_axes (fun k => (hd k).2) hg hdet' hint i⟩, ?_⟩
  intro j
  let W := fun y => ∑ k, (a i k y • (∑ l, a j l y • dd k l (g y)) +
    fderiv ℝ (a i k) y (axis j) • d k (g y))
  have hL : LocalL2 S W := by
    refine LocalL2.sum _ fun k _ => LocalL2.add ?_ ?_
    · refine LocalL2.smul_continuousOn (ha i k).continuous.continuousOn
        (LocalL2.sum _ fun l _ => LocalL2.smul_continuousOn (ha j l).continuous.continuousOn
          (hLC _ (hdd k l).1))
    · exact LocalL2.smul_continuousOn
        (((ha i k).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
        (hLC _ (hd k).1)
  have hch (k) := hasWeakLineDerivOn_comp_axes (U := ⟨interior S, isOpen_interior⟩) (fun l => (hdd k l).2) hg hdet' hint j
  refine ⟨W, hL, TauCeti.HasWeakLineDerivOn.sum Finset.univ fun k _ => ?_⟩
  exact (hch k).contDiff_smul (ha i k)

#print axioms weak_h2_comp_piece

private theorem exists_chart_extension {S : Set (E n)} (hS : RelOpen S)
    {τ : E n → E n} (hτ : ContDiffOn ℝ ∞ τ S) {y₀ : E n} (hy₀ : y₀ ∈ S) :
    ∃ g : E n → E n, ContDiff ℝ ∞ g ∧ ∃ r : ℝ, 0 < r ∧
      _root_.Metric.ball y₀ r ∩ range (𝓡∂ n) ⊆ S ∧
      EqOn g τ (_root_.Metric.ball y₀ r ∩ range (𝓡∂ n)) ∧
      (∀ y ∈ _root_.Metric.ball y₀ r ∩ range (𝓡∂ n),
        fderiv ℝ g y = fderivWithin ℝ τ (range (𝓡∂ n)) y) := by
  open _root_.Metric in
  exact by
    obtain ⟨O, hO, rfl⟩ := hS
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO y₀ hy₀.1
    let ζ : ContDiffBump y₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
    have hζtsupp : tsupport (ζ : E n → ℝ) = closedBall y₀ (ε / 2) := ζ.tsupport_eq
    have hζO : tsupport (ζ : E n → ℝ) ⊆ O := by
      rw [hζtsupp]
      exact (closedBall_subset_ball (by linarith)).trans hεO
    have hζ : ContDiff ℝ ∞ (ζ : E n → ℝ) := ζ.contDiff
    -- the cut off map is smooth on the whole half space
    have hF : ContDiffOn ℝ ∞ (fun y => (ζ : E n → ℝ) y • τ y) (range (𝓡∂ n)) := by
      intro y hy
      by_cases hyO : y ∈ O
      · have h1 : ContDiffWithinAt ℝ ∞ τ (O ∩ range (𝓡∂ n)) y := hτ y ⟨hyO, hy⟩
        have h2 : ContDiffWithinAt ℝ ∞ τ (range (𝓡∂ n)) y :=
          h1.mono_of_mem_nhdsWithin (inter_range_mem_nhdsWithin hO hyO)
        exact hζ.contDiffWithinAt.smul h2
      · have hyt : y ∉ tsupport (ζ : E n → ℝ) := fun h => hyO (hζO h)
        have hev : (ζ : E n → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hyt
        have : (fun y => (ζ : E n → ℝ) y • τ y) =ᶠ[𝓝 y] fun _ => (0 : E n) := by
          filter_upwards [hev] with z hz
          simp [hz]
        exact (contDiffWithinAt_const).congr_of_eventuallyEq
          (this.filter_mono nhdsWithin_le_nhds) (by simp [hev.self_of_nhds])
    obtain ⟨g, hg, hgF⟩ := exists_contDiff_eqOn_range' hF
    have hgτ : ∀ y ∈ closedBall y₀ (ε / 4) ∩ range (𝓡∂ n), g y = τ y := by
      intro y hy
      rw [hgF hy.2]
      simp only [ζ.one_of_mem_closedBall hy.1, one_smul]
    have hballO : closedBall y₀ (ε / 4) ⊆ O :=
      (closedBall_subset_ball (by linarith)).trans hεO
    have hfd : ∀ y ∈ ball y₀ (ε / 4) ∩ range (𝓡∂ n),
        fderiv ℝ g y = fderivWithin ℝ τ (range (𝓡∂ n)) y := by
      intro y hy
      have hev : g =ᶠ[𝓝[range (𝓡∂ n)] y] τ := by
        have : ball y₀ (ε / 4) ∈ 𝓝 y := isOpen_ball.mem_nhds hy.1
        filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ n)) this] with z hz
        exact hgτ z ⟨ball_subset_closedBall hz.2, hz.1⟩
      rw [← (hg.differentiable (by simp) y).fderivWithin ((𝓡∂ n).uniqueDiffOn y hy.2)]
      exact hev.fderivWithin_eq (hgτ y ⟨ball_subset_closedBall hy.1, hy.2⟩)
    exact ⟨g, hg, ε / 4, by positivity, inter_subset_inter_left _ (ball_subset_closedBall.trans hballO),
      fun y hy => hgτ y ⟨ball_subset_closedBall hy.1, hy.2⟩, hfd⟩

section CapChart
open _root_.Metric
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n

/-- Local (H^2) chart data for the cap pullback, with the first derivative given by the
pullback of the enlarged first derivative. -/
theorem cap_h2_chart_piece {Γ : Set M} (c : Cap n Γ) {U : M → ℂ}
    {DU : Form n M} (hU : H2Trace U DU 0)
    (p : M) {y₀ : E n} (hy₀ : y₀ ∈ (extChartAt J p).target) :
    ∃ r > 0, ball y₀ r ∩ range J ⊆ (extChartAt J p).target ∧
      LocalL2 (ball y₀ r ∩ range J) (fun y => U (c.emb ((extChartAt J p).symm y))) ∧
      ∀ i, let D := fun y =>
          DU (c.emb ((extChartAt J p).symm y))
            (mfderiv J J c.emb ((extChartAt J p).symm y) (frame p y i));
        WeakPartial (ball y₀ r ∩ range J) i (fun y => U (c.emb ((extChartAt J p).symm y))) D ∧
        ∀ j, ∃ W, WeakPartial (ball y₀ r ∩ range J) j D W := by
  let e := extChartAt J p
  let q := c.emb (e.symm y₀)
  let e' := extChartAt J q
  let S := chartRepDom (n := n) c.emb q p
  let τ := chartRep (n := n) c.emb q p
  have hS := chartRepDom_relOpen (n := n) c.smooth.continuous q p
  have hyS : y₀ ∈ S := ⟨hy₀, mem_extChartAt_source q⟩
  obtain ⟨g, hg, r, hr, hBS, hgτ, hder⟩ :=
    exists_chart_extension hS (contDiffOn_chartRep (n := n) c.smooth q p) hyS
  let B := ball y₀ r ∩ range J
  have hB : RelOpen B := ⟨ball y₀ r, isOpen_ball, rfl⟩
  have hBT : B ⊆ e.target := fun y hy => (hBS hy).1
  have hMap : MapsTo g B e'.target := fun y hy => by
    rw [hgτ hy]
    exact mapsTo_chartRep c.emb q p (hBS hy)
  have hdet : ∀ y ∈ B, (fderiv ℝ g y).det ≠ 0 := by
    intro y hy
    rw [hder y hy]
    have hU := Cap.isUnit_chartRep_deriv c q p (hBS hy)
    have hl := hU.map ContinuousLinearMap.toLinearMapRingHom
    rw [LinearMap.isUnit_iff_isUnit_det] at hl
    exact isUnit_iff_ne_zero.mp hl
  have hInt : MapsTo g (interior B) (interior e'.target) := by
    intro y hy
    have hyB := interior_subset hy
    have hypos : 0 < y 0 := by
      change y ∈ interior (ball y₀ r ∩ range J) at hy
      rw [interior_inter_range isOpen_ball] at hy
      exact hy.2
    have hyI : e.symm y ∈ (J).interior M := by
      apply (isInteriorPoint_iff_chart p (e.map_target (hBT hyB))).2
      change 0 < e (e.symm y) 0
      rwa [e.right_inv (hBT hyB)]
    have hyI' : c.emb (e.symm y) ∈ (J).interior M := by
      have hm : c.emb (e.symm y) ∈ c.emb '' (J).interior M := mem_image_of_mem _ hyI
      rw [c.range_interior] at hm
      exact hm.1
    have hyS := hBS hyB
    rw [hgτ hyB]
    change e' (c.emb (e.symm y)) ∈ interior e'.target
    obtain ⟨O, hO, hTO⟩ := chartTarget_relOpen (n := n) q
    rw [hTO, interior_inter_range hO]
    exact ⟨(hTO ▸ e'.map_source hyS.2).1, (isInteriorPoint_iff_chart q hyS.2).1 hyI'⟩
  let u := fun y => U (e'.symm y)
  let d := fun i y => DU (e'.symm y) (frame q y i)
  have hdata := hU q
  choose dd hdd using fun i j => (hdata.2.1 i).2 j
  obtain ⟨hval, hderiv⟩ := weak_h2_comp_piece hg hdet hMap hInt hdata.1
    (fun i => (hdata.2.1 i).1) hdd
  have hvaleq : EqOn (fun y => u (g y)) (fun y => U (c.emb (e.symm y))) B := by
    intro y hy
    dsimp [u]
    rw [hgτ hy, symm_chartRep (hBS hy)]
  have hDeq (i : Fin n) : EqOn (fun y => ∑ k, (fderiv ℝ g y (axis i) k) • d k (g y))
      (fun y => DU (c.emb (e.symm y)) (mfderiv J J c.emb (e.symm y) (frame p y i))) B := by
    intro y hy
    have hpull := Cap.frame_op c.smooth q p (hBS hy) (axis i)
    have hframe : (mfderiv J J c.emb (e.symm y) (frame p y i) : E n) =
        ∑ k, (fderiv ℝ g y (axis i) k) • frame q (g y) k := by
      change (mfderiv J J c.emb (e.symm y)
        (mfderivWithin 𝓘(ℝ, E n) J e.symm (range J) y (axis i)) : E n) = _
      rw [hpull, ← hder y hy, ← hgτ hy]
      let L : E n →L[ℝ] E n := mfderivWithin 𝓘(ℝ, E n) J e'.symm (range J) (g y)
      change L (fderiv ℝ g y (axis i)) = _
      calc
        _ = L (∑ k, (fderiv ℝ g y (axis i) k) • axis k) :=
          congrArg L (eq_sum_axis (fderiv ℝ g y (axis i)))
        _ = _ := (map_sum L _ _).trans (Finset.sum_congr rfl fun k _ => map_smul L _ _)
    have hpoint : e'.symm (g y) = c.emb (e.symm y) := by
      rw [hgτ hy, symm_chartRep (hBS hy)]
    change (∑ k, (fderiv ℝ g y (axis i) k) •
      DU (e'.symm (g y)) (frame q (g y) k)) = _
    calc
      _ = ∑ k, (fderiv ℝ g y (axis i) k) • DU (c.emb (e.symm y)) (frame q (g y) k) :=
        Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (form_congr_point DU hpoint _)
      _ = _ := (form_sum_apply DU _ _ _).symm.trans
        (congrArg (fun w : E n => DU (c.emb (e.symm y)) w) hframe.symm)
  refine ⟨r, hr, hBT, localL2_congr hval hvaleq, fun i => ?_⟩
  obtain ⟨hi, hj⟩ := hderiv i
  refine ⟨weakPartial_congr hB hvaleq (hDeq i) hi, fun j => ?_⟩
  obtain ⟨W, hW⟩ := hj j
  exact ⟨W, weakPartial_congr hB (hDeq i) (fun _ _ => rfl) hW⟩

#print axioms cap_h2_chart_piece

/-- Pullback of the zero-trace enlarged datum is (H^2) in every original chart. -/
theorem cap_h2_chart_data {Γ : Set M} (c : Cap n Γ) {U : M → ℂ}
    {DU : Form n M} (hU : H2Trace U DU 0) (p : M) :
    let e := extChartAt J p
    let u := fun y => U (c.emb (e.symm y))
    let D := fun i y => DU (c.emb (e.symm y)) (mfderiv J J c.emb (e.symm y) (frame p y i))
    LocalL2 e.target u ∧ ∀ i, WeakPartial e.target i u (D i) ∧
      ∀ j, ∃ W, WeakPartial e.target j (D i) W := by
  dsimp only
  let e := extChartAt J p
  let T := e.target
  let u := fun y => U (c.emb (e.symm y))
  let D := fun i y => DU (c.emb (e.symm y)) (mfderiv J J c.emb (e.symm y) (frame p y i))
  have hT : RelOpen T := chartTarget_relOpen p
  have hT' := hT
  obtain ⟨O, hO, hTO⟩ := hT'
  have hpieces (y) (hy : y ∈ T) := cap_h2_chart_piece c hU p hy
  change LocalL2 T u ∧ ∀ i, WeakPartial T i u (D i) ∧ ∀ j, ∃ W, WeakPartial T j (D i) W
  refine ⟨localL2_of_local hT.subset_range (fun y hy => ?_), fun i => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨r, hr, _, hu, _⟩ := hpieces y hy
    refine ⟨r / 2, half_pos hr, ?_⟩
    have hK : IsCompact (closedBall y (r / 2) ∩ range J) :=
      (isCompact_closedBall y (r / 2)).inter_right ((J).isClosed_range)
    exact (hu _ (inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hr))) hK).mono_measure (Measure.restrict_mono_set _ (inter_subset_inter_left _ ball_subset_closedBall))
  · refine localL2_of_local hT.subset_range fun y hy => ?_
    obtain ⟨r, hr, _, _, hD⟩ := hpieces y hy
    refine ⟨r / 2, half_pos hr, ?_⟩
    have hK : IsCompact (closedBall y (r / 2) ∩ range J) :=
      (isCompact_closedBall y (r / 2)).inter_right ((J).isClosed_range)
    have hsub : closedBall y (r / 2) ∩ range J ⊆ ball y r ∩ range J :=
      inter_subset_inter_left (range J) (closedBall_subset_ball (half_lt_self hr))
    exact (((hD i).1.1) _ hsub hK).mono_measure
      (Measure.restrict_mono_set _ (inter_subset_inter_left _ ball_subset_closedBall))
  · rw [TauCeti.hasWeakLineDerivOn_iff_locally]
    intro y hy
    have hyT : y ∈ T := interior_subset hy
    obtain ⟨r, hr, _, _, hD⟩ := hpieces y hyT
    refine ⟨⟨interior (ball y r ∩ range J), isOpen_interior⟩, ?_, (hD i).1.2⟩
    change y ∈ interior (ball y r ∩ range J)
    rw [interior_inter_range isOpen_ball]
    have hpos : 0 < y 0 := by
      change y ∈ interior T at hy
      rw [hTO, interior_inter_range hO] at hy
      exact hy.2
    exact ⟨mem_ball_self hr, hpos⟩
  · intro j
    refine weakPartial_of_local hT fun y hy => ?_
    obtain ⟨r, hr, hsub, _, hD⟩ := hpieces y hy
    obtain ⟨W, hW⟩ := (hD i).2 j
    refine ⟨r / 2, half_pos hr,
      (inter_subset_inter_left _ (ball_subset_ball (half_le_self hr.le))).trans hsub, W, ?_, ?_⟩
    · have hK : IsCompact (closedBall y (r / 2) ∩ range J) :=
        (isCompact_closedBall y (r / 2)).inter_right ((J).isClosed_range)
      exact (hW.1 _ (inter_subset_inter_left _ (closedBall_subset_ball (half_lt_self hr))) hK).mono_measure (Measure.restrict_mono_set _ (inter_subset_inter_left _ ball_subset_closedBall))
    · exact hW.2.mono (by
        change ball y (r / 2) ∩ {z : E n | 0 < z 0} ⊆ interior (ball y r ∩ range J)
        rw [interior_inter_range isOpen_ball]
        exact inter_subset_inter_left _ (ball_subset_ball (half_le_self hr.le)))

#print axioms cap_h2_chart_data

private theorem relOpen_inter {T S : Set (E n)} (hT : RelOpen T) (hS : RelOpen S) :
    RelOpen (T ∩ S) := by
  obtain ⟨O, hO, rfl⟩ := hT
  obtain ⟨V, hV, rfl⟩ := hS
  exact ⟨O ∩ V, hO.inter hV, by ext x; simp only [mem_inter_iff]; tauto⟩

/-- Away from the compact attachment region, the topological boundary is fixed and the weak
Dirichlet trace transports through the face-preserving chart map. -/
theorem cap_zero_trace_off_attachment {Γ : Set M}
    (c : Cap n Γ) {U : M → ℂ} {DU : Form n M} (hU : H2Trace U DU 0) (p : M) :
    let e := extChartAt J p
    ByParts (interior e.target ∪ (e.target ∩ e.symm ⁻¹' ((J).boundary M \ c.Γ₀))) 0
      (fun y => U (c.emb (e.symm y)))
      (fun y => DU (c.emb (e.symm y)) (mfderiv J J c.emb (e.symm y) (frame p y 0))) := by
  let e := extChartAt J p
  let K := (J).boundary M ∩ c.Γ₀
  let T := e.target ∩ e.symm ⁻¹' Kᶜ
  have hK : IsClosed K := ((J).isClosed_boundary (n := ∞) (by simp)).inter c.isCompact_Γ₀.isClosed
  have ht : interior e.target ∪ (e.target ∩ e.symm ⁻¹' ((J).boundary M \ c.Γ₀)) = T := by
    ext y
    constructor
    · rintro (hi | ⟨hy, hby, hΓ₀y⟩)
      · have hy := interior_subset hi
        have hp : e.symm y ∈ (J).interior M := by
          apply (isInteriorPoint_iff_chart p (e.map_target hy)).2
          rw [e.right_inv hy]
          obtain ⟨O, hO, hTO⟩ := chartTarget_relOpen (n := n) p
          change y ∈ interior (extChartAt J p).target at hi
          rw [hTO, interior_inter_range hO] at hi
          exact hi.2
        exact ⟨hy, fun h => disjoint_left.mp (J).disjoint_interior_boundary hp h.1⟩
      · exact ⟨hy, fun h => hΓ₀y h.2⟩
    · rintro ⟨hy, hΓ₀y⟩
      by_cases hbd : e.symm y ∈ (J).boundary M
      · exact Or.inr ⟨hy, hbd, fun h => hΓ₀y ⟨hbd, h⟩⟩
      · left
        have hi : e.symm y ∈ (J).interior M := (ModelWithCorners.compl_boundary (I := J) (M := M)) ▸ hbd
        have hpos := (isInteriorPoint_iff_chart p (e.map_target hy)).1 hi
        change 0 < e (e.symm y) 0 at hpos
        rw [e.right_inv hy] at hpos
        obtain ⟨O, hO, hTO⟩ := chartTarget_relOpen (n := n) p
        change y ∈ (extChartAt J p).target at hy
        change y ∈ interior (extChartAt J p).target
        rw [hTO, interior_inter_range hO]
        exact ⟨(hTO ▸ hy).1, hpos⟩
  have hT : RelOpen T := by
    obtain ⟨O, hO, hTO⟩ := chartTarget_relOpen (n := n) p
    obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := J) p) _
      hK.isOpen_compl
    refine ⟨V ∩ O, hV.inter hO, ?_⟩
    change e.target ∩ e.symm ⁻¹' Kᶜ = _
    rw [inter_comm, hVeq]
    rw [hTO, inter_assoc]
  let u := fun y => U (c.emb (e.symm y))
  let D := fun i y => DU (c.emb (e.symm y)) (mfderiv J J c.emb (e.symm y) (frame p y i))
  change ByParts (interior e.target ∪ (e.target ∩ e.symm ⁻¹' ((J).boundary M \ c.Γ₀))) 0 u (D 0)
  rw [ht]
  refine byParts_of_local hT fun y hy => ?_
  let q := c.emb (e.symm y)
  let e' := extChartAt J q
  let S := chartRepDom (n := n) c.emb q p ∩ T
  let τ := chartRep (n := n) c.emb q p
  have hS : RelOpen S := relOpen_inter (chartRepDom_relOpen c.smooth.continuous q p) hT
  have hyS : y ∈ S := ⟨⟨hy.1, mem_extChartAt_source q⟩, hy⟩
  have hτ : ContDiffOn ℝ ∞ τ S :=
    (contDiffOn_chartRep (n := n) c.smooth q p).mono inter_subset_left
  have hmap (z) (hz : z ∈ S) : τ z ∈ e'.target := mapsTo_chartRep c.emb q p hz.1
  have hface (z) (hz : z ∈ S) : τ z 0 = 0 ↔ z 0 = 0 := by
    have hzT := hz.1.1
    have hz' := hmap z hz
    have h0 : 0 ≤ z 0 := mem_range_iff.mp ((chartTarget_relOpen p).subset_range hzT)
    have h1 : 0 ≤ τ z 0 := mem_range_iff.mp ((chartTarget_relOpen q).subset_range hz')
    have hi : e.symm z ∈ (J).interior M ↔ 0 < z 0 := by
      have hi := isInteriorPoint_iff_chart p (e.map_target hzT)
      change _ ↔ 0 < e (e.symm z) 0 at hi
      rw [e.right_inv hzT] at hi
      exact hi
    have hi' : c.emb (e.symm z) ∈ (J).interior M ↔ 0 < τ z 0 :=
      isInteriorPoint_iff_chart q hz.1.2
    have heq : c.emb (e.symm z) ∈ (J).interior M ↔ e.symm z ∈ (J).interior M := by
      constructor
      · intro hp
        by_contra hn
        have hb : e.symm z ∈ (J).boundary M := (ModelWithCorners.compl_interior (I := J) (M := M)) ▸ hn
        have hfix := c.fixed (e.symm z) hb (fun hz' => hz.2.2 ⟨hb, c.Γstar_sub hz'⟩)
        rw [hfix] at hp
        exact hn hp
      · intro hp
        have hm := mem_image_of_mem c.emb hp
        change c.emb (e.symm z) ∈ c.emb '' (J).interior M at hm
        rw [c.range_interior] at hm
        exact hm.1
    have hpos : 0 < τ z 0 ↔ 0 < z 0 := hi'.symm.trans (heq.trans hi)
    constructor
    · intro he
      by_contra hz0
      exact (ne_of_gt (hpos.2 (lt_of_le_of_ne h0 (Ne.symm hz0)))) he
    · intro he
      by_contra hz0
      exact (ne_of_gt (hpos.1 (lt_of_le_of_ne h1 (Ne.symm hz0)))) he
  have hdet (z) (hz : z ∈ S) : (fderivWithin ℝ τ (range J) z).det ≠ 0 := by
    have hU := (Cap.isUnit_chartRep_deriv c q p hz.1).map ContinuousLinearMap.toLinearMapRingHom
    rw [LinearMap.isUnit_iff_isUnit_det] at hU
    exact isUnit_iff_ne_zero.mp hU
  let u' := fun z => U (e'.symm z)
  let D' := fun i z => DU (e'.symm z) (frame q z i)
  have hZT : ZT e'.target u' D' := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
      ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
    have hz := hU.ztm (m := m) contMDiff_const q
    refine ZT.congr (chartTarget_relOpen q) ?_ (fun i z hz => ?_) hz
    · intro z hz
      change U (e'.symm z) - (0 : ℂ) = U (e'.symm z)
      exact sub_zero _
    · let L : E (m + 1) →L[ℝ] ℂ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) (0 : M → ℂ) (e'.symm z)
      have hL : L = 0 := mfderiv_const
      change ((show E (m + 1) →L[ℝ] ℂ from DU (e'.symm z)) - L) (frame q z i) = DU (e'.symm z) (frame q z i)
      rw [hL, sub_zero]
      rfl
  have huEq : EqOn u (fun z => u' (τ z)) S := by
    intro z hz
    change U (c.emb (e.symm z)) = U (e'.symm (τ z))
    rw [symm_chartRep hz.1]
  have hDEq (i : Fin n) : EqOn (D i) (fun z =>
      ∑ k, (fderivWithin ℝ τ (range J) z (axis i) k) • D' k (τ z)) S := by
    intro z hz
    let L : E n →L[ℝ] E n := mfderivWithin 𝓘(ℝ, E n) J e'.symm (range J) (τ z)
    let v := fderivWithin ℝ τ (range J) z (axis i)
    have hf : (mfderiv J J c.emb (e.symm z) (frame p z i) : E n) =
        ∑ k, v k • frame q (τ z) k :=
      (Cap.frame_op c.smooth q p hz.1 (axis i)).trans
        ((congrArg L (eq_sum_axis v)).trans
          ((map_sum L _ _).trans (Finset.sum_congr rfl fun k _ => map_smul L _ _)))
    have hp := symm_chartRep hz.1
    calc
      _ = DU (c.emb (e.symm z)) (∑ k, v k • frame q (τ z) k) :=
        congrArg (fun w : E n => DU (c.emb (e.symm z)) w) hf
      _ = ∑ k, v k • DU (c.emb (e.symm z)) (frame q (τ z) k) := form_sum_apply DU _ _ _
      _ = _ := Finset.sum_congr rfl fun k _ =>
        congrArg (_ • ·) (form_congr_point DU hp.symm _)
  obtain ⟨r, hr, _, _, _, hb, _⟩ := zt_piece (chartTarget_relOpen q) hS hT
    inter_subset_right hτ hmap hface hdet hZT huEq hDEq hyS
  exact ⟨r, hr, hb 0⟩

#print axioms cap_zero_trace_off_attachment

end CapChart
end LocalCalderon.Global.ElectricCap

public section
noncomputable section
namespace LocalCalderon.Global.ElectricCap
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- C6. Restriction to the original manifold preserves (H^2), the homogeneous equation
and the required support of the Dirichlet trace. -/
theorem capRestrict : capRestrictStmt n M := by
  intro _ _ _ _ _ _ Γ c g g' μ μ' hμ hμ' hg A A' hA hA' hcA q q' hq hq' hqq U DU F hF hFE hU
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  let J := 𝓡∂ (m + 1)
  let Du : Form (m + 1) M := fun x => (DU (c.emb x)).comp (mfderiv J J c.emb x)
  have htr := G6.h2Trace_of_weakDirichlet_succ hμ' hA' hq' hF hU
  have h2 := cap_h2_chart_data c htr
  refine ⟨Du, fun p => ⟨(h2 p).1, (h2 p).2, cap_zero_trace_off_attachment c htr p⟩, ?_⟩
  intro v hv hb
  exact SmoothDens.greenPair_eq_zero_of_interior_tests hμ hA hq (u := U ∘ c.emb) (Du := Du)
    (fun p => (h2 p).1) (fun p i => ((h2 p).2 i).1.1)
    (fun z hz hs => cap_homogeneous_on_interior_tests c hμ hμ' hg hcA hqq hFE hU hz hs) hv hb

#print axioms capRestrict

end LocalCalderon.Global.ElectricCap
