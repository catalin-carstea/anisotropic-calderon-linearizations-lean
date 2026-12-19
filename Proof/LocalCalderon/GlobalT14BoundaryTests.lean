module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalG6Chart
import Proof.LocalCalderon.GlobalT1SplitAux
import Proof.LocalCalderon.GlobalT1FormTrans
import Mathlib

public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [T2Space M]
local notation "J" => 𝓡∂ (m + 1)

theorem tsupport_pull_half (p : M) {φ : E (m + 1) → ℂ} (hc : HasCompactSupport φ)
    (hs : tsupport φ ∩ range J ⊆ (extChartAt J p).target) :
    tsupport (SmoothDens.pull p φ) ⊆
      (extChartAt J p).symm '' (tsupport φ ∩ range J) := by
  let e := extChartAt J p
  have hK : IsCompact (e.symm '' (tsupport φ ∩ range J)) :=
    (hc.isCompact.inter_right isClosed_range_J).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono hs)
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_cases hxs : x ∈ e.source
  · rw [Function.mem_support, SmoothDens.pull_apply_of_mem p φ hxs] at hx
    exact ⟨e x, ⟨subset_tsupport _ hx, extChartAt_target_subset_range p (e.map_source hxs)⟩,
      e.left_inv hxs⟩
  · exact False.elim (hx (indicator_of_notMem hxs _))

/-- A compactly supported ambient test may meet the exterior of the half space. Its
pullback is smooth when its intersection with the closed half space lies in the chart. -/
theorem contMDiff_pull_half (p : M) {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ∩ range J ⊆ (extChartAt J p).target) :
    ContMDiff J 𝓘(ℝ, ℂ) ∞ (SmoothDens.pull p φ) := by
  intro x
  let e := extChartAt J p
  by_cases hx : x ∈ e.source
  · have hev : SmoothDens.pull p φ =ᶠ[𝓝 x] fun y => φ (e y) :=
      Filter.eventuallyEq_of_mem ((isOpen_extChartAt_source (I := J) p).mem_nhds hx)
        fun y hy => SmoothDens.pull_apply_of_mem p φ hy
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContMDiffAt J 𝓘(ℝ, E (m + 1)) ∞ e x :=
      contMDiffAt_extChartAt' (by rwa [← extChartAt_source (I := J)])
    exact hφ.contMDiff.contMDiffAt.comp x h1
  · have ht := tsupport_pull_half p hc hs
    have hxt : x ∉ tsupport (SmoothDens.pull p φ) := fun hx' => by
      obtain ⟨y, hy, rfl⟩ := ht hx'
      exact hx (e.map_target (hs hy))
    exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hxt)

variable [MeasurableSpace M] [BorelSpace M]

/-- The Green pairing in a boundary chart for smooth tests supported up to the face. -/
theorem greenPair_pull_half {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    (p : M) (w : M → ℂ) (Dw : Form (m + 1) M) {φ : E (m + 1) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ∩ range J ⊆ (extChartAt J p).target) :
    greenPair g μ 0 0 w Dw (SmoothDens.pull p φ) =
      ∫ y in (extChartAt J p).target,
        ∑ i, ∑ j, (Thm21.Dg (coeff g p) y i j : ℂ) *
          Dw ((extChartAt J p).symm y) (frame p y i) * fderiv ℝ φ y (axis j) := by
  let e := extChartAt J p
  let v := SmoothDens.pull p φ
  let I (x : M) : ℂ := ∑ i, ∑ j, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
    Dw x (basisAt x i) * dform (n := m + 1) v x (basisAt x j)
  have hdef : greenPair g μ 0 0 w Dw v = ∫ x, I x ∂μ := by
    unfold greenPair I dform
    have h0 (x : M) (t : TangentSpace J x) : (0 : TangentSpace J x →L[ℝ] ℂ) t = 0 := rfl
    simp only [Pi.zero_apply, h0, mul_zero, zero_mul, add_zero]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h (a b c : ℂ) : a * b * (c - 0) = a * b * c := by ring
    exact h _ _ _
  rw [hdef, hμ.integral_chart p]
  · refine setIntegral_congr_fun (measurableSet_extChartAt_target p) fun y hy => ?_
    let x := e.symm y
    have hxs : x ∈ e.source := e.map_target hy
    have hex : e x = y := e.right_inv hy
    have hdv (j : Fin (m + 1)) : dform (n := m + 1) v x (frame p y j) =
        fderiv ℝ φ y (axis j) := by
      have h := SmoothDens.dform_pull_fr (M := M) p hφ hxs j
      change dform (n := m + 1) v x (frame p (e x) j) = fderiv ℝ φ (e x) (axis j) at h
      rw [hex] at h
      exact h
    change (Real.sqrt (coeff g p y).det) • I x = _
    have hcon := gram_contraction_eq_coeff g p hy (Dw x) (dform (n := m + 1) v x)
    change I x = _ at hcon
    rw [hcon, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdv j]
    unfold Thm21.Dg Thm21.Jg
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    change _ = _ * _ * Dw x (frame p y i) * _
    ring
  · intro x hx
    have hv := tsupport_pull_half p hc hs
    have hxv : x ∉ tsupport v := fun h => by
      obtain ⟨y, hy, rfl⟩ := hv h
      exact hx (e.map_target (hs hy))
    have hd : dform (n := m + 1) v x = 0 := by
      have hev : v =ᶠ[𝓝 x] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.mp hxv
      unfold dform
      rw [Filter.EventuallyEq.mfderiv_eq (I := J) (I' := 𝓘(ℝ, ℂ)) hev]
      have h : mfderiv J 𝓘(ℝ, ℂ) (fun _ : M => (0 : ℂ)) x = 0 := mfderiv_const
      rw [h]
      rfl
    unfold I
    simp [hd]

theorem chart_flux_of_supported {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ : Set M} (p : M) (w : M → ℂ) (Dw : Form (m + 1) M)
    {O : Set (E (m + 1))} (_hO : IsOpen O)
    (hsub : O ∩ range J ⊆ interior (extChartAt J p).target ∪
      ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' Γ))
    (hflux : ∀ v, TestTrace (m + 1) Γ v → greenPair g μ 0 0 w Dw v = 0)
    {φ : E (m + 1) → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) :
    ∫ y in O ∩ range J, ∑ i, ∑ j, (Thm21.Dg (coeff g p) y i j : ℂ) *
      Dw ((extChartAt J p).symm y) (frame p y i) * fderiv ℝ φ y (axis j) = 0 := by
  let e := extChartAt J p
  have hT : O ∩ range J ⊆ e.target := hsub.trans (union_subset interior_subset inter_subset_left)
  have hst : tsupport φ ∩ range J ⊆ e.target := (inter_subset_inter_left _ hs).trans hT
  have htest : TestTrace (m + 1) Γ (SmoothDens.pull p φ) := by
    refine ⟨contMDiff_pull_half p hφ hc hst, ?_⟩
    intro x hx
    have hxt := tsupport_comp_subset_preimage (SmoothDens.pull p φ) continuous_subtypeVal hx
    obtain ⟨y, hy, he⟩ := tsupport_pull_half p hc hst hxt
    have hyT := hst hy
    rcases hsub ⟨hs hy.1, hy.2⟩ with hyI | hyΓ
    · have hxi := (T1Form.isInteriorPoint_iff_chart p (e.map_target hyT)).2
        (by rwa [e.right_inv hyT])
      have hn := x.2
      rw [← he, ← ModelWithCorners.compl_interior] at hn
      exact False.elim (hn hxi)
    · simpa only [mem_preimage, he] using hyΓ.2
  have h := hflux _ htest
  rw [greenPair_pull_half hμ p w Dw hφ hc hst] at h
  rw [← h, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_extChartAt_target p) hT]
  intro y hy
  have hyR := extChartAt_target_subset_range p hy.1
  have hyφ : y ∉ tsupport φ := fun hyφ => hy.2 ⟨hs hyφ, hyR⟩
  have hd : fderiv ℝ φ y = 0 := by
    have he : φ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := notMem_tsupport_iff_eventuallyEq.mp hyφ
    rw [he.fderiv_eq]
    exact congrFun (fderiv_const (𝕜 := ℝ) (E := E (m + 1)) (0 : ℂ)) y
  simp [hd]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A chart coordinate near a point can be realized by a globally smooth lift
whose trace is supported on the observed patch. -/
theorem exists_coordinate_lift (p : M) {Γ : Set M} {y₀ : E (m + 1)} {r : ℝ}
    (hr : 0 < r)
    (hsub : _root_.Metric.ball y₀ r ∩ range J ⊆
      interior (extChartAt J p).target ∪ ((extChartAt J p).target ∩ (extChartAt J p).symm ⁻¹' Γ))
    (i : Fin (m + 1)) :
    ∃ f : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ f ∧ Supported (n := m + 1) Γ f ∧
      EqOn (f ∘ (extChartAt J p).symm) (fun y => y i)
        (_root_.Metric.ball y₀ (r / 4) ∩ range J) := by
  let χ : ContDiffBump y₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : E (m + 1) → ℂ := fun y => (χ y * y i : ℝ)
  have hφ₀ : ContDiff ℝ ∞ (fun y : E (m + 1) => χ y * y i) :=
    χ.contDiff.mul (show ContDiff ℝ ∞ (EuclideanSpace.proj i : E (m + 1) →L[ℝ] ℝ) from (EuclideanSpace.proj i : E (m + 1) →L[ℝ] ℝ).contDiff)
  have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hφ₀
  have hsχ : tsupport (χ : E (m + 1) → ℝ) ⊆ _root_.Metric.ball y₀ r := by
    rw [χ.tsupport_eq]
    exact _root_.Metric.closedBall_subset_ball (by change r / 2 < r; linarith)
  have hφχ : tsupport φ ⊆ tsupport (χ : E (m + 1) → ℝ) :=
    (tsupport_comp_subset Complex.ofReal_zero _).trans tsupport_mul_subset_left
  have hφc : HasCompactSupport φ := χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport φ) hφχ
  let e := extChartAt J p
  have hs := (inter_subset_inter_left (range J) (hφχ.trans hsχ)).trans hsub
  have hst : tsupport φ ∩ range J ⊆ e.target := hs.trans (union_subset interior_subset inter_subset_left)
  let f := fun x => (SmoothDens.pull p φ x).re
  refine ⟨f, Complex.reCLM.contDiff.contMDiff.comp (contMDiff_pull_half p hφ hφc hst), ?_, ?_⟩
  · intro x hx
    have hxt := tsupport_comp_subset_preimage f continuous_subtypeVal hx
    have hxt' : (x : M) ∈ tsupport (SmoothDens.pull p φ) :=
      (tsupport_comp_subset Complex.zero_re _ : tsupport f ⊆ _) hxt
    obtain ⟨y, hy, he⟩ := tsupport_pull_half p hφc hst hxt'
    have hyT := hst hy
    rcases hs hy with hyI | hyΓ
    · have hxi := (T1Form.isInteriorPoint_iff_chart p (e.map_target hyT)).2
        (by rwa [e.right_inv hyT])
      have hn := x.2
      rw [← he, ← ModelWithCorners.compl_interior] at hn
      exact False.elim (hn hxi)
    · simpa only [mem_preimage, he] using hyΓ.2
  · intro y hy
    have hyT : y ∈ e.target := (union_subset interior_subset inter_subset_left)
      (hsub ⟨_root_.Metric.ball_subset_ball (by linarith) hy.1, hy.2⟩)
    have hχ : χ y = 1 := χ.one_of_mem_closedBall (_root_.Metric.ball_subset_closedBall hy.1)
    change (SmoothDens.pull p φ (e.symm y)).re = y i
    rw [SmoothDens.pull_apply_of_mem p φ (e.map_target hyT), e.right_inv hyT]
    change ((χ y * y i : ℝ) : ℂ).re = y i
    rw [Complex.ofReal_re, hχ, one_mul]

end LocalCalderon.Global
