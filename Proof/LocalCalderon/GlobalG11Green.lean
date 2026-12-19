module

public import Proof.LocalCalderon.GlobalG11Finish
import Proof.LocalCalderon.GlobalG11G8Chart

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)

theorem locallyBounded_succ {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) :
    LocallyBoundedOffSource g μ A q := by
  intro S hS F hF hF0 u Du hu p hp
  let e := extChartAt J p
  have hep : e p ∈ e.target := mem_extChartAt_target p
  have hpes : p ∈ e.source := mem_extChartAt_source p
  obtain ⟨O, hO, hT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  change e.target = _ at hT
  have heO : e p ∈ O := by exact (hT ▸ hep).1
  have hnh : e.symm ⁻¹' Sᶜ ∈ 𝓝[e.target] e p := by
    exact (continuousOn_extChartAt_symm (I := J) p (e p) hep)
      (hS.isClosed.isOpen_compl.mem_nhds (by change e.symm (e p) ∉ S; rwa [e.left_inv hpes]))
  obtain ⟨r, hr, hrS⟩ := _root_.Metric.mem_nhdsWithin_iff.1 hnh
  obtain ⟨s, hs, hsO⟩ := _root_.Metric.mem_nhds_iff.1 (hO.mem_nhds heO)
  let ρ := min r s / 2
  have hρ : 0 < ρ := half_pos (lt_min hr hs)
  have hρr : ρ < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hρs : ρ < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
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
  have hF0' : ∀ᵐ y ∂volume.restrict W, F (e.symm y) = 0 := by
    filter_upwards [chart_ae hμ p hWT hF0,
      ae_restrict_mem (B ⊓ G6.Hn (m + 1)).isOpen.measurableSet] with y hy hyW
    exact hy (hrS ⟨_root_.Metric.ball_subset_ball hρr.le hyW.1, hWT hyW⟩)
  obtain ⟨a, ha, haB, C, hC⟩ := G8.chart_bound hμ hA hq hF hu p hO hT hBO hBc hF0'
    (_root_.Metric.mem_ball_self hρ)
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

theorem locallyBounded {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
    [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    {g : Metric n N} {μ : Measure N} (hμ : MetricVolume g μ)
    {A : Form n N} (hA : SmoothForm A) {q : N → ℂ} (hq : MemLp q ⊤ μ) :
    LocallyBoundedOffSource g μ A q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact locallyBounded_succ hμ hA hq

/-- **G11.** A global Dirichlet Green kernel with both representations and separated bounds. -/
theorem exists_isGreen {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] : exists_isGreenStmt n N :=
  exists_isGreen_of_localBounded (fun {_ _ _ _ _ _ _ _} hμ {_} hA {_} hq _ =>
    locallyBounded hμ hA hq)

end LocalCalderon.Global.G11
