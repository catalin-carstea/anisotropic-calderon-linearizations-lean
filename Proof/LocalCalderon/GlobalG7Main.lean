module

public import Proof.LocalCalderon.GlobalG7Chart
public import Proof.LocalCalderon.GlobalDefs
import Mathlib

/-! **G7.** Weak Dirichlet solutions with smooth potential and source are smooth up to the
boundary: the chart representatives of `GlobalG7Chart` agree on overlaps (continuous functions
equal almost everywhere for a measure charging open sets), so they glue to a global smooth
function, which represents the solution and whose differential is the weak one. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G7
open Set MeasureTheory Filter TopologicalSpace _root_.Metric LocalCalderon.G6
open scoped ContDiff Manifold Topology

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

/-- Transfer of an almost-everywhere statement from a half ball in a chart to its preimage. -/
theorem ae_chart_ball {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ) (x : M)
    {r : ℝ} (hsub : ball (extChartAt J x x) r ∩ range J ⊆ (extChartAt J x).target)
    {P : M → Prop}
    (h : ∀ᵐ y ∂(volume.restrict (ball (extChartAt J x x) r ∩ range J)),
      P ((extChartAt J x).symm y)) :
    ∀ᵐ z ∂(μ.restrict ((extChartAt J x).source ∩ extChartAt J x ⁻¹' ball (extChartAt J x x) r)),
      P z := by
  set e := extChartAt J x with he
  have hS : MeasurableSet (ball (e x) r ∩ range J) :=
    measurableSet_ball.inter (ModelWithCorners.isClosed_range J).measurableSet
  have h1 := (ae_restrict_iff' hS).1 h
  have h2 : ∀ᵐ y ∂(volume.restrict e.target), (fun z => z ∈ e ⁻¹' ball (e x) r → P z) (e.symm y) := by
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem (measurableSet_extChartAt_target x)]
      with y hy hyT hb
    have hb' : y ∈ ball (e x) r := by
      have hb2 : e (e.symm y) ∈ ball (e x) r := hb
      rwa [e.right_inv hyT] at hb2
    exact hy ⟨hb', extChartAt_target_subset_range (I := J) x hyT⟩
  have h3 := (hμ.ae_iff_chart x (fun z => z ∈ e ⁻¹' ball (e x) r → P z)).2 h2
  have hN : MeasurableSet (e.source ∩ e ⁻¹' ball (e x) r) :=
    ((continuousOn_extChartAt (I := J) x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball).measurableSet
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left h3, ae_restrict_mem hN]
    with z hz hzN
  exact hz hzN.2

/-- Two forms agreeing on the chart frame at a point agree there. -/
theorem form_eq_of_frame (p : M) {z : E (m + 1)} (hz : z ∈ (extChartAt J p).target)
    (D₁ D₂ : Form (m + 1) M)
    (h : ∀ k, D₁ ((extChartAt J p).symm z) (frame p z k) =
      D₂ ((extChartAt J p).symm z) (frame p z k)) :
    D₁ ((extChartAt J p).symm z) = D₂ ((extChartAt J p).symm z) := by
  ext v
  have e1 := form_apply_eq_sum_coeff p (fun _ => v) hz D₁
  have e2 := form_apply_eq_sum_coeff p (fun _ => v) hz D₂
  rw [e1, e2]
  exact Finset.sum_congr rfl fun k _ => by rw [h k]

theorem smooth_of_weakDirichlet_succ [CompactSpace M] {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff J 𝓘(ℝ, ℂ) ∞ q) {u : M → ℂ} {Du : Form (m + 1) M} {F : M → ℂ}
    (hF : ContMDiff J 𝓘(ℝ, ℂ) ∞ F) (h : WeakDirichlet g μ A q u Du F) :
    ∃ w : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ w ∧ EqOn w 0 ((J).boundary M) ∧ u =ᵐ[μ] w ∧
      ∀ᵐ x ∂μ, Du x = dform (n := m + 1) w x := by
  have hc := fun x => chart_data hμ hA hq hF h x
  choose r hr wl hsub hwl hu hdu hbd using hc
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  set N : M → Set M := fun x =>
    (extChartAt J x).source ∩ extChartAt J x ⁻¹' ball (extChartAt J x x) (r x) with hNdef
  set W : M → M → ℂ := fun x z => wl x (extChartAt J x z) with hWdef
  have hNo : ∀ x, IsOpen (N x) := fun x =>
    (continuousOn_extChartAt (I := J) x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      isOpen_ball
  have hxN : ∀ x, x ∈ N x := fun x => ⟨mem_extChartAt_source x, mem_ball_self (hr x)⟩
  have hmaps : ∀ x, MapsTo (extChartAt J x) (N x) (ball (extChartAt J x x) (r x) ∩ range J) :=
    fun x z hz => ⟨hz.2, extChartAt_target_subset_range (I := J) x
      ((extChartAt J x).map_source hz.1)⟩
  have hWs : ∀ x, ContMDiffOn J 𝓘(ℝ, ℂ) ∞ (W x) (N x) := fun x => by
    have h1 : ContMDiffOn 𝓘(ℝ, E (m + 1)) 𝓘(ℝ, ℂ) ∞ (wl x)
        (ball (extChartAt J x x) (r x) ∩ range J) := contMDiffOn_iff_contDiffOn.2 (hwl x)
    have h2 : ContMDiffOn J 𝓘(ℝ, E (m + 1)) ∞ (extChartAt J x) (N x) :=
      (contMDiffOn_extChartAt (I := J) (x := x)).mono fun z hz => by
        simpa [extChartAt_source] using hz.1
    exact h1.comp h2 (hmaps x)
  have huW : ∀ x, u =ᵐ[μ.restrict (N x)] W x := fun x =>
    ae_chart_ball hμ x (hsub x) (P := fun z => u z = W x z) (by
      filter_upwards [hu x, ae_restrict_mem (measurableSet_ball.inter
        (ModelWithCorners.isClosed_range J).measurableSet)] with y hy hyS
      simp only [hWdef, (extChartAt J x).right_inv (hsub x hyS)]
      exact hy)
  have hagree : ∀ a b, EqOn (W a) (W b) (N a ∩ N b) := fun a b =>
    Measure.eqOn_open_of_ae_eq (μ := μ)
      (EventuallyEq.trans (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (p := fun z => u z = W a z) inter_subset_left
          (huW a)))
        (ae_restrict_of_ae_restrict_of_subset (p := fun z => u z = W b z) inter_subset_right
          (huW b)))
      ((hNo a).inter (hNo b)) ((hWs a).continuousOn.mono inter_subset_left)
      ((hWs b).continuousOn.mono inter_subset_right)
  set w : M → ℂ := fun z => W z z with hwdef
  have hwW : ∀ x, EqOn w (W x) (N x) := fun x z hz => hagree z x ⟨hxN z, hz⟩
  have hwN : ∀ x, ContMDiffOn J 𝓘(ℝ, ℂ) ∞ w (N x) := fun x => (hWs x).congr (hwW x)
  have hwS : ContMDiff J 𝓘(ℝ, ℂ) ∞ w := fun x =>
    (hwN x).contMDiffAt ((hNo x).mem_nhds (hxN x))
  have huw : ∀ x, u =ᵐ[μ.restrict (N x)] w := fun x =>
    (huW x).trans ((ae_restrict_mem (hNo x).measurableSet).mono fun z hz => (hwW x hz).symm)
  -- Differentials, chart by chart.
  have hDw : ∀ x, ∀ᵐ z ∂(μ.restrict (N x)), Du z = dform (n := m + 1) w z := fun x => by
    refine ae_chart_ball hμ x (hsub x) (P := fun z => Du z = dform (n := m + 1) w z) ?_
    have hall := ae_all_iff.2 (hdu x)
    filter_upwards [hall, ae_restrict_mem (measurableSet_ball.inter
      (ModelWithCorners.isClosed_range J).measurableSet)] with y hy hyS
    have hyT := hsub x hyS
    refine form_eq_of_frame x hyT Du (dform (n := m + 1) w) fun k => ?_
    rw [hy k]
    have e1 := dhk_eq_fderivWithin w x hyT k
    simp only [dhk] at e1
    change dpart k (wl x) y = mfderiv J 𝓘(ℝ, ℂ) w ((extChartAt J x).symm y) (frame x y k)
    rw [e1]
    unfold dpart
    congr 1
    refine Filter.EventuallyEq.fderivWithin_eq ?_ ?_
    · have hev : ball (extChartAt J x x) (r x) ∈ 𝓝 y := isOpen_ball.mem_nhds hyS.1
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with y' hb hR
      have hyT' := hsub x ⟨hb, hR⟩
      have hmem : (extChartAt J x).symm y' ∈ N x :=
        ⟨(extChartAt J x).map_target hyT', by
          show extChartAt J x ((extChartAt J x).symm y') ∈ ball (extChartAt J x x) (r x)
          rw [(extChartAt J x).right_inv hyT']; exact hb⟩
      simp only [Function.comp_apply]
      rw [hwW x hmem]
      simp only [hWdef, (extChartAt J x).right_inv hyT']
    · have hmem : (extChartAt J x).symm y ∈ N x :=
        ⟨(extChartAt J x).map_target hyT, by
          show extChartAt J x ((extChartAt J x).symm y) ∈ ball (extChartAt J x x) (r x)
          rw [(extChartAt J x).right_inv hyT]; exact hyS.1⟩
      simp only [Function.comp_apply]
      rw [hwW x hmem]
      simp only [hWdef, (extChartAt J x).right_inv hyT]
  -- Globalize by a finite subcover.
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover N fun x _ => (hNo x).mem_nhds (hxN x)
  have hU : (⋃ x ∈ t, N x) = univ := eq_univ_of_univ_subset ht.2
  have glob : ∀ {P : M → Prop}, (∀ x, ∀ᵐ z ∂(μ.restrict (N x)), P z) → ∀ᵐ z ∂μ, P z :=
    fun {P} hP => by
      have := (ae_restrict_biUnion_finset_iff N t P).2 fun x _ => hP x
      rwa [hU, Measure.restrict_univ] at this
  refine ⟨w, hwS, fun x hx => ?_, glob huw, glob hDw⟩
  show W x x = 0
  exact hbd x hx

end LocalCalderon.G7

namespace LocalCalderon.Global

/-- **G7.** Weak Dirichlet solutions with smooth data are smooth up to the boundary. -/
theorem smooth_of_weakDirichlet {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] :
    LocalCalderon.Global.smooth_of_weakDirichletStmt n M := by
  intro _ _ _ _ _ _ g μ hμ A hA q hq u Du F hF h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact LocalCalderon.G7.smooth_of_weakDirichlet_succ hμ hA hq hF h

end LocalCalderon.Global
