module

public import Proof.LocalCalderon.GlobalG10aLocal
public import Proof.LocalCalderon.GlobalG2
public import Proof.LocalCalderon.DirichletDefs
public import Proof.LocalCalderon.Volume
import Mathlib
import TauCeti.MeasureTheory.Function.LocallyAEConst

/-! # G10a, global step: zero energy and zero trace force `u = 0` on a connected manifold
with nonempty boundary -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G10a
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

theorem byParts_zero_of_ae {n : ℕ} [NeZero n] {D : Set (E n)} {i : Fin n} {f v : E n → ℂ}
    (hb : ByParts D i f v) (hv : ∀ᵐ y ∂(volume : Measure (E n)).restrict D, v y = 0) :
    ByParts D i f (0 : E n → ℂ) := by
  intro φ hφ hc hs
  rw [hb φ hφ hc hs]
  refine congrArg Neg.neg (integral_congr_ae ?_)
  filter_upwards [hv] with y hy
  simp [hy]

theorem frontier_range_zero {n : ℕ} [NeZero n] {y : E n} (hy : y ∈ frontier (range (𝓡∂ n))) :
    y 0 = 0 := by
  have hcl : y ∈ range (𝓡∂ n) := (𝓡∂ n).isClosed_range.frontier_subset hy
  have h0 : 0 ≤ y 0 := mem_range_iff.mp hcl
  by_contra hne
  have hpos : 0 < y 0 := lt_of_le_of_ne h0 (Ne.symm hne)
  have : y ∈ interior (range (𝓡∂ n)) :=
    interior_maximal (t := {z : E n | 0 < z 0}) (fun z hz => mem_range_iff.2 (le_of_lt hz))
      isOpen_pos hpos
  exact hy.2 this

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n

theorem local_const_manifold {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form n M} (hH : H1Zero u Du) (hD : ∀ᵐ x ∂μ, Du x = 0) (x : M) :
    ∃ c : ℂ, ∃ W ∈ 𝓝 x, (∀ᵐ z ∂μ.restrict W, u z = c) ∧
      (x ∈ (J).boundary M → c = 0) := by
  set e := extChartAt J x with he
  have hDt : ∀ᵐ y ∂(volume : Measure (E n)).restrict e.target, Du (e.symm y) = 0 :=
    (hμ.ae_iff_chart x (fun z => Du z = 0)).1 (ae_restrict_of_ae hD)
  obtain ⟨O, hO, hOT⟩ : ∃ O, IsOpen O ∧ e.target = O ∩ range J :=
    ⟨((𝓡∂ n).symm) ⁻¹' (chartAt (EuclideanHalfSpace n) x).target,
      (chartAt (EuclideanHalfSpace n) x).open_target.preimage (𝓡∂ n).continuous_symm,
      extChartAt_target J x⟩
  obtain ⟨hL2, hd, h0⟩ := hH x
  have hd0 : ∀ i, ∀ᵐ y ∂(volume : Measure (E n)).restrict e.target,
      Du (e.symm y) (frame x y i) = 0 := fun i => by
    filter_upwards [hDt] with y hy
    simp [hy]
  have hby : ∀ i, ByParts (O ∩ range J) i (u ∘ e.symm) (0 : E n → ℂ) := fun i => by
    rw [← hOT]
    by_cases hi : i = 0
    · subst hi
      exact byParts_zero_of_ae h0 (hd0 0)
    · exact byParts_zero_of_ae (byParts_tangential ⟨O, hO, hOT⟩ hi hL2 (hd i).1 (hd i).2) (hd0 i)
  have hf : LocalL2 (O ∩ range J) (u ∘ e.symm) := by rw [← hOT]; exact hL2
  have hxO : e x ∈ O := by
    have : e x ∈ e.target := e.map_source (mem_extChartAt_source x)
    rw [hOT] at this; exact this.1
  obtain ⟨r, hr, hrO, c, hc, hc0⟩ := local_const hO hf hby hxO
  refine ⟨c, e.source ∩ e ⁻¹' Metric.ball (e x) r, ?_, ?_, fun hb => hc0 ?_⟩
  · exact ((continuousOn_extChartAt (I := J) x).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := J) x) Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
  · have hS := measurableSet_extChartAt_source (n := n) x
    have hWo : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e x) r) :=
      (continuousOn_extChartAt (I := J) x).isOpen_inter_preimage
        (isOpen_extChartAt_source (I := J) x) Metric.isOpen_ball
    have key : ∀ᵐ z ∂μ.restrict e.source, z ∈ e ⁻¹' Metric.ball (e x) r → u z = c := by
      refine (hμ.ae_iff_chart x _).2 ?_
      have hT := measurableSet_extChartAt_target (n := n) x
      refine (ae_restrict_iff' hT).2 ?_
      have := (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.inter
        (isClosed_range_J (n := n)).measurableSet)).1 hc
      filter_upwards [this] with y hy hyT hyb
      have hyb' : y ∈ Metric.ball (e x) r := by
        have h2 : e (e.symm y) ∈ Metric.ball (e x) r := hyb
        rwa [e.right_inv hyT] at h2
      exact hy ⟨hyb', extChartAt_target_subset_range (I := J) x hyT⟩
    refine (ae_restrict_iff' hWo.measurableSet).2 ?_
    filter_upwards [(ae_restrict_iff' hS).1 key] with z hz hzW
    exact hz hzW.1 hzW.2
  · exact frontier_range_zero (LocalCalderon.Global.G2.extChart_boundary_mem_frontier x (mem_extChartAt_source x) hb)

theorem ae_zero_of_Du_zero [CompactSpace M] [ConnectedSpace M] {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (hb : ((J).boundary M).Nonempty)
    {u : M → ℂ} {Du : Form n M} (hH : H1Zero u Du) (hD : ∀ᵐ x ∂μ, Du x = 0) :
    u =ᵐ[μ] 0 := by
  haveI : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  obtain ⟨c, hc⟩ := isPreconnected_univ.exists_ae_eq_const_of_forall_nhds (μ := μ) (f := u)
    isCompact_univ.isLindelof (fun x _ => by
      obtain ⟨c, W, hW, hcW, -⟩ := local_const_manifold hμ hH hD x
      exact ⟨c, W, hW, hcW⟩)
  obtain ⟨x0, hx0⟩ := hb
  obtain ⟨c0, W, hW, hcW, h0⟩ := local_const_manifold hμ hH hD x0
  have hc0 : c0 = 0 := h0 hx0
  have : c = c0 := TauCeti.eq_of_ae_eq_of_mem_nhds (μ := μ) (f := u) (x := x0)
    Filter.univ_mem hW hc hcW
  rw [Measure.restrict_univ] at hc
  filter_upwards [hc] with z hz
  rw [hz, this, hc0]; rfl

end LocalCalderon.G10a
