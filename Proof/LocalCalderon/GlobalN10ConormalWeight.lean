module

public import Proof.LocalCalderon.GlobalN10PointTrace
import Proof.LocalCalderon.GlobalN10MagneticCauchy
import Proof.LocalCalderon.GlobalN10TraceData
import Proof.LocalCalderon.GlobalN10TraceUniqueness
import Proof.LocalCalderon.GlobalN10InverseLift
import Proof.LocalCalderon.GlobalN10BoundaryIntegral
import Proof.LocalCalderon.GaugeSufficiencyTransfer
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib

/-! # N10: conormal comparison determines the boundary scale -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

omit [ConnectedSpace M] in
theorem greenPair_sub_test {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q u h v w : M → ℂ} {Du : Form (m + 1) M}
    (hq : ContMDiff J Cc ∞ q) (hu : H2Trace u Du h)
    (hv : ContMDiff J Cc ∞ v) (hw : ContMDiff J Cc ∞ w) :
    greenPair g μ A q u Du (v - w) = greenPair g μ A q u Du v - greenPair g μ A q u Du w := by
  simp only [greenPair_eq_integral]
  rw [← integral_sub (integrable_gI g hμ hA hu hq hv) (integrable_gI g hμ hA hu hq hw)]
  exact integral_congr_ae (Eventually.of_forall (gI_sub g A q u Du hv hw))

theorem greenPair_tests_eq_of_trace {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q u h v w : M → ℂ} {Du : Form (m + 1) M} {Γ : Set M}
    (hq : ContMDiff J Cc ∞ q) (hu : SolutionWithTrace g μ Γ A q u Du h)
    (hv : ContMDiff J Cc ∞ v) (hw : ContMDiff J Cc ∞ w)
    (he : EqOn v w ((J).boundary M)) :
    greenPair g μ A q u Du v = greenPair g μ A q u Du w := by
  apply sub_eq_zero.mp
  rw [← greenPair_sub_test hμ hA hq hu.2.1 hv hw]
  exact hu.2.2 _ (hv.sub hw) (fun x hx => sub_eq_zero.mpr (he hx))

omit [ConnectedSpace M] in
theorem supported_mul_right {V : Set M} {v : M → ℂ} (hv : Supported (n := m + 1) V v)
    (a : M → ℂ) : Supported (n := m + 1) V (fun x => a x * v x) :=
  have h : Function.support (fun x : (J).boundary M => a x * v x) ⊆
      Function.support (fun x : (J).boundary M => v x) := fun _ hx he => hx (by simp [he])
  (closure_mono h).trans hv

theorem cutoff_reciprocal {a : ℝ} (ha : a ≠ 0) :
    ∃ r : ℝ → ℝ, ContMDiff Rr Rr ∞ r ∧
      ∀ t ∈ Metric.closedBall a (|a| / 2), t * r t = 1 := by
  have hK : Metric.closedBall a (|a| / 2) ⊆ ({0}ᶜ : Set ℝ) := by
    intro t ht
    change t ∉ ({0} : Set ℝ)
    rintro (rfl : t = 0)
    have h0 : |a| ≤ |a| / 2 := by simpa [Metric.mem_closedBall, Real.dist_eq, abs_neg] using ht
    exact (not_le_of_gt (by linarith [abs_pos.mpr ha])) h0
  obtain ⟨χ, hχ, hχ1, _, hs, _⟩ :=
    (isCompact_closedBall a (|a| / 2)).exists_contMDiff_one_nhds_tsupport_subset
      Rr isClosed_singleton.isOpen_compl hK
  let r : ℝ → ℝ := fun t => χ t * t⁻¹
  refine ⟨r, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · have hts : t ∈ (tsupport χ)ᶜ := fun he => (hs he) (by simp [ht])
      have hr : r =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hts] with y hy
        simp [r, image_eq_zero_of_notMem_tsupport hy]
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hr
    · have hi : ContMDiffAt Rr Rr ∞ (Inv.inv : ℝ → ℝ) t :=
        ((contDiffAt_inv ℝ ht) : ContDiffAt ℝ ∞ (Inv.inv : ℝ → ℝ) t).contMDiffAt
      exact (hχ t).mul hi
  · intro t ht
    have h1 : χ t = 1 := hχ1.self_of_nhdsSet t ht
    have ht0 : t ≠ 0 := fun he => hK ht (by simp [he])
    simp [r, h1, ht0]

theorem conformal_patch_of_weighted_flux (hn : 2 ≤ m + 1)
    {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ) {c : M → ℝ} (hc : ContMDiff J Rr ∞ c)
    (hpos : ∀ x, 0 < c x) (hy : ∃ y ∈ Γ, c y = 1)
    (hflux : ∀ V, Patch (m + 1) V → V ⊆ Γ → ∀ u Du h,
      SolutionWithTrace g μ Γ A q u Du h → EqOn h 0 V →
      ∀ w, TestTrace (m + 1) V w →
        greenPair g μ A q u Du (fun x => ((c x : ℂ)^2 - 1) * w x) = 0) :
    EqOn c 1 Γ := by
  intro x hx
  by_contra hx1
  let z : M → ℝ := fun t => c t ^ 2 - 1
  have hz : ContMDiff J Rr ∞ z := (hc.pow 2).sub contMDiff_const
  have hzx : z x ≠ 0 := by
    intro hz0
    apply hx1
    change c x = 1
    change c x ^ 2 - 1 = 0 at hz0
    nlinarith [hpos x]
  let r₀ := |z x| / 2
  have hr₀ : 0 < r₀ := half_pos (abs_pos.mpr hzx)
  let K : Set M := z ⁻¹' Metric.closedBall (z x) r₀
  let V : Set M := Γ ∩ z ⁻¹' Metric.ball (z x) r₀
  have hK : IsClosed K := Metric.isClosed_closedBall.preimage hz.continuous
  have hV : Patch (m + 1) V := by
    refine ⟨⟨x, hx, Metric.mem_ball_self hr₀⟩, inter_subset_left.trans hΓ.2.1, ?_⟩
    exact hΓ.2.2.inter ((Metric.isOpen_ball.preimage hz.continuous).preimage continuous_subtypeVal)
  obtain ⟨y, hyΓ, hy1⟩ := hy
  have hyK : y ∉ K := by
    intro h
    have h0 : z y = 0 := by simp [z, hy1]
    have h1 : dist (z y) (z x) ≤ r₀ := h
    rw [h0, Real.dist_eq, zero_sub, abs_neg] at h1
    linarith [show r₀ = |z x| / 2 from rfl]
  obtain ⟨u, Du, h, hu, hhy, hhK⟩ :=
    exists_point_trace_avoiding hn hμ hA hq hΓ hK hyΓ hyK 1
  have hhV : EqOn h 0 V := fun t ht => hhK ⟨Metric.ball_subset_closedBall ht.2, hΓ.2.1 ht.1⟩
  obtain ⟨r, hr, hri⟩ := cutoff_reciprocal hzx
  have hzero : ∀ v, TestTrace (m + 1) V v → greenPair g μ A q u Du v = 0 := by
    intro v hv
    let w : M → ℂ := fun t => (r (z t) : ℂ) * v t
    have hw : TestTrace (m + 1) V w :=
      ⟨contMDiff_mul_C (contMDiff_ofReal_C (hr.comp hz)) hv.1,
        supported_mul_right hv.2 (fun t => (r (z t) : ℂ))⟩
    let W : M → ℂ := fun t => ((c t : ℂ) ^ 2 - 1) * w t
    have hp : ContMDiff J Cc ∞ (fun t => (c t : ℂ) ^ 2 - 1) := by
      have he : (fun t => ((z t : ℝ) : ℂ)) = (fun t => (c t : ℂ)^2 - 1) := by
        funext t
        simp only [z, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]
      exact he ▸ contMDiff_ofReal_C hz
    have hW : ContMDiff J Cc ∞ W := contMDiff_mul_C hp hw.1
    have he : EqOn v W ((J).boundary M) := by
      intro t ht
      by_cases htV : t ∈ V
      · have hi := congrArg Complex.ofReal (hri (z t) (Metric.ball_subset_closedBall htV.2))
        push_cast [z] at hi
        change v t = ((c t : ℂ)^2 - 1) * ((r (z t) : ℂ) * v t)
        rw [← mul_assoc, hi, one_mul]
      · have h0 := supported_zero hv.2 ht htV
        simp [W, w, h0]
    rw [greenPair_tests_eq_of_trace hμ hA hq hu hv.1 hW he]
    exact hflux V hV inter_subset_left u Du h hu hhV w hw
  have hz₀ := magnetic_boundary_ucp hμ hA hq hV
    (fun p => ⟨(hu.2.1 p).1, fun i => ((hu.2.1 p).2.1 i).1⟩)
    (trace_byParts_observed hu.1.1 hu.2.1 hV hhV) hu.2.2 hzero
  have he := trace_zero_of_ae_zero hμ hu.1.1 hu.2.1 hz₀ (hΓ.2.1 hyΓ)
  exact one_ne_zero (hhy.symm.trans he)

end LocalCalderon.Global.N10
