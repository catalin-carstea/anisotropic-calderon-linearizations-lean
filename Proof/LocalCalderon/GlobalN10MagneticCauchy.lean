module

public import Proof.LocalCalderon.GlobalN10BoundaryTests
public import Proof.LocalCalderon.GlobalT14WeakPairing
import Proof.LocalCalderon.GlobalT14BoundaryUCP
import Proof.LocalCalderon.GlobalCapExt
import Proof.LocalCalderon.GlobalG11G8Transport
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalPatchTopology
import Proof.LocalCalderon.GlobalCapPotential
import Mathlib

/-! # N8: unique continuation from a measured magnetic Cauchy pair -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory TopologicalSpace LocalCalderon.Thm21
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {m : ℕ} {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem magnetic_boundary_zero_seed {g : Metric (m + 1) N} {μ : Measure N} (hμ : MetricVolume g μ)
    {A : Form (m + 1) N} (hA : SmoothForm A) {q : N → ℂ}
    (hq : ContMDiff J 𝓘(ℝ, ℂ) ∞ q)
    {Γ : Set N} (hΓ : Patch (m + 1) Γ) {w : N → ℂ} {Dw : Form (m + 1) N}
    (hw : ∀ p, LocalL2 (extChartAt J p).target (w ∘ (extChartAt J p).symm) ∧
      ∀ i, WeakPartial (extChartAt J p).target i (w ∘ (extChartAt J p).symm)
        (fun y => Dw ((extChartAt J p).symm y) (frame p y i)))
    (hb : ∀ p, ByParts (observedChart (m := m) p Γ) 0 (w ∘ (extChartAt J p).symm)
      (fun y => Dw ((extChartAt J p).symm y) (frame p y 0)))
    (hflux : ∀ v, TestTrace (m + 1) Γ v → greenPair g μ A q w Dw v = 0) :
    ∃ V : Set N, IsOpen V ∧ V.Nonempty ∧ V ⊆ (J).interior N ∧
      w =ᵐ[μ.restrict V] 0 := by
  obtain ⟨p, hp⟩ := hΓ.1
  let e := extChartAt J p
  let y₀ := e p
  have hpS : p ∈ e.source := mem_extChartAt_source p
  have hpT : y₀ ∈ e.target := e.map_source hpS
  have hy₀ : y₀ ∈ range J := extChartAt_target_subset_range p hpT
  have hobs : y₀ ∈ observedChart (m := m) p Γ := Or.inr ⟨hpT, by change e.symm (e p) ∈ Γ; rwa [e.left_inv hpS]⟩
  obtain ⟨O, hOo, he⟩ := observedChart_relOpen p hΓ
  have hyO : y₀ ∈ O := (he ▸ hobs).1
  obtain ⟨r, hr, hrO⟩ := _root_.Metric.isOpen_iff.1 hOo y₀ hyO
  have hrS : _root_.Metric.ball y₀ r ∩ range J ⊆ observedChart (m := m) p Γ := by
    rw [he]
    exact inter_subset_inter_left _ hrO
  let A₀ : E (m + 1) → Fin (m + 1) → ℂ := fun y i => A (e.symm y) (frame p y i)
  let q₀ : E (m + 1) → ℂ := q ∘ e.symm
  let f : E (m + 1) → (Fin (m + 1) → ℂ) × ℂ := fun y => (A₀ y, q₀ y)
  have hf : ContDiffOn ℝ ∞ f (_root_.Metric.ball y₀ r ∩ range J) :=
    (contDiffOn_pi.2 fun i => (hA p i).mono
      (hrS.trans (observedChart_subset (m := m) p Γ))).prodMk
        ((contMDiffOn_iff_contDiffOn.1
          (hq.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))).mono
            (hrS.trans (observedChart_subset (m := m) p Γ)))
  obtain ⟨F, r', hr', hr'r, hF, hEq⟩ := Cap.exists_contDiff_extension_halfSpace hf
    (_root_.Metric.ball_mem_nhds y₀ hr)
  obtain ⟨ρ, hρ, hρr', G, hGs, hGe⟩ :=
    exists_elliptic_ball_extension g p hy₀ hr'
      ((inter_subset_inter_left _ hr'r).trans
        (hrS.trans (observedChart_subset (m := m) p Γ)))
  let AA : E (m + 1) → Fin (m + 1) → ℂ := fun y => (F y).1
  let qq : E (m + 1) → ℂ := fun y => (F y).2
  let B : Opens (E (m + 1)) := ⟨_root_.Metric.ball y₀ ρ, _root_.Metric.isOpen_ball⟩
  let S := (B : Set (E (m + 1))) ∩ range J
  have hS : S ⊆ observedChart (m := m) p Γ :=
    (inter_subset_inter_left _ ((_root_.Metric.ball_subset_ball hρr').trans hr'r)).trans hrS
  have hST := hS.trans (observedChart_subset (m := m) p Γ)
  have hy₀0 : y₀ 0 = 0 := by
    have hnn := mem_range_iff.mp hy₀
    refine le_antisymm (le_of_not_gt fun hpos => ?_) hnn
    have hI := (T1Div.mem_interior_iff_pos (T1Div.relOpen_target (m := m) p)).2 ⟨hpT, hpos⟩
    have hi := (T1Form.isInteriorPoint_iff_chart p hpS).2 hI
    have hn := hΓ.2.1 hp
    rw [← ModelWithCorners.compl_interior] at hn
    exact hn hi
  have hAxis : ‖(axis (0 : Fin (m + 1)) : E (m + 1))‖ = 1 := by
    exact G8.norm_axis0
  have hbelow : ((B : Set (E (m + 1))) ∩ {y | y 0 < 0}).Nonempty := by
    refine ⟨y₀ + (-(ρ / 2)) • (axis 0 : E (m + 1)), ?_, ?_⟩
    · change dist (y₀ + (-(ρ / 2)) • (axis 0 : E (m + 1))) y₀ < ρ
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hAxis, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
      linarith
    · change (y₀ + (-(ρ / 2)) • (axis 0 : E (m + 1))) 0 < 0
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis, hy₀0, hρ]
  have hAa (i : Fin (m + 1)) : ContDiffOn ℝ ∞ (fun x => AA x i) B :=
    (contDiff_pi.1 hF.fst i).contDiffOn
  have hqa : LInfLoc B qq := by
    intro K hKB hK
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.snd.continuous.continuousOn
    exact memLp_top_of_bound hF.snd.continuous.aestronglyMeasurable C
      (by filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy using hC y hy)
  let Vneg := (B : Set (E (m + 1))) ∩ {y | y 0 < 0}
  have hVnego : IsOpen Vneg := B.isOpen.inter isOpen_lt_zero
  have hVnegz : S.indicator (w ∘ e.symm) =ᵐ[volume.restrict Vneg] 0 := by
    filter_upwards [ae_restrict_mem hVnego.measurableSet] with y hy
    exact indicator_of_notMem (fun (hyS : y ∈ S) => (not_le_of_gt hy.2) (mem_range_iff.mp hyS.2)) _
  have hZ := magnetic_boundary_ucp_half (O := B) ((convex_ball y₀ ρ).isConnected
      ⟨y₀, _root_.Metric.mem_ball_self hρ⟩) hGs hAa hqa
    (T1Div.localL2_mono (hw p).1 hST)
    (fun i => ⟨T1Div.localL2_mono ((hw p).2 i).1 hST,
      ((hw p).2 i).2.mono (interior_mono hST)⟩)
    (ByParts.restrict_half B.isOpen (observedChart_relOpen p hΓ).measurableSet hS
      ((observedChart_subset (m := m) p Γ).trans (extChartAt_target_subset_range p)) (hb p))
    (fun φ hφ hφc hφB => by
      refine (setIntegral_congr_fun
        (g := chartPair (coeff g p) A₀ q₀ (w ∘ e.symm)
          (fun i y => Dw (e.symm y) (frame p y i)) φ)
        (B.isOpen.measurableSet.inter isClosed_range_J.measurableSet)
        (fun y hy => ?_)).trans ?_
      · have hFᵧ := hEq (show y ∈ _ from ⟨_root_.Metric.ball_subset_ball hρr' hy.1, hy.2⟩)
        have hm : AA y = A₀ y := congrArg Prod.fst hFᵧ
        have hq' : qq y = q₀ y := congrArg Prod.snd hFᵧ
        unfold chartPair Dg Jg
        rw [hGe hy, hm, hq']
      · exact magnetic_chart_flux_of_supported hμ p w Dw A q B.isOpen hS hflux hφ hφc hφB)
    (V := Vneg) hVnego hbelow inter_subset_left hVnegz
  let V := e.source ∩ e ⁻¹' (B : Set (E (m + 1))) ∩ (J).interior N
  have hV : IsOpen V :=
    (((continuousOn_extChartAt (I := J) p).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := J) p) B.isOpen).inter ((J).isOpen_interior (n := ∞) (by simp)))
  have hVS : V ⊆ e.source := inter_subset_left.trans inter_subset_left
  have hVne : V.Nonempty := by
    let y := y₀ + (ρ / 2) • (axis 0 : E (m + 1))
    have hyB : y ∈ (B : Set (E (m + 1))) := by
      change dist (y₀ + (ρ / 2) • (axis 0 : E (m + 1))) y₀ < ρ
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hAxis, mul_one, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    have hyP : 0 < y 0 := by simp [y, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, axis, hy₀0, hρ]
    have hyT := hST ⟨hyB, mem_range_iff.2 hyP.le⟩
    have hxs := e.map_target hyT
    refine ⟨e.symm y, ⟨⟨hxs, ?_⟩, ?_⟩⟩
    · show e (e.symm y) ∈ (B : Set (E (m + 1)))
      rwa [e.right_inv hyT]
    · apply (T1Form.isInteriorPoint_iff_chart p hxs).2
      rw [e.right_inv hyT]
      exact (T1Div.mem_interior_iff_pos (T1Div.relOpen_target (m := m) p)).2 ⟨hyT, hyP⟩
  refine ⟨V, hV, hVne, inter_subset_right, ?_⟩
  have hA : ∀ᵐ y ∂volume.restrict e.target, e.symm y ∈ V → w (e.symm y) = 0 := by
    have ha := ae_imp_of_ae_restrict hZ
    filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem (measurableSet_extChartAt_target p)] with y hy hyT hyV
    exact hy ⟨by simpa only [mem_preimage, e.right_inv hyT] using hyV.1.2,
      extChartAt_target_subset_range p hyT⟩
  have ha := (hμ.ae_iff_chart p (fun x => x ∈ V → w x = 0)).2 hA
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hVS ha, ae_restrict_mem hV.measurableSet] with x h hx
  exact h hx

variable [CompactSpace N] [ConnectedSpace N]

theorem magnetic_boundary_ucp {g : Metric (m + 1) N} {μ : Measure N} (hμ : MetricVolume g μ)
    {A : Form (m + 1) N} (hA : SmoothForm A) {q : N → ℂ} (hq : ContMDiff J Cc ∞ q)
    {Γ : Set N} (hΓ : Patch (m + 1) Γ) {w : N → ℂ} {Dw : Form (m + 1) N}
    (hw : ∀ p, LocalL2 (extChartAt J p).target (w ∘ (extChartAt J p).symm) ∧
      ∀ i, WeakPartial (extChartAt J p).target i (w ∘ (extChartAt J p).symm)
        (fun y => Dw ((extChartAt J p).symm y) (frame p y i)))
    (hb : ∀ p, ByParts (observedChart (m := m) p Γ) 0 (w ∘ (extChartAt J p).symm)
      (fun y => Dw ((extChartAt J p).symm y) (frame p y 0)))
    (hsol : ∀ v, ContMDiff J Cc ∞ v → EqOn v 0 ((J).boundary N) →
      greenPair g μ A q w Dw v = 0)
    (hflux : ∀ v, TestTrace (m + 1) Γ v → greenPair g μ A q w Dw v = 0) :
    w =ᵐ[μ] 0 := by
  obtain ⟨V, hV, hVn, hVi, h₀⟩ := magnetic_boundary_zero_seed hμ hA hq hΓ hw hb hflux
  have hqt : MemLp q ⊤ μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuous.continuousOn
    exact memLp_top_of_bound hq.continuous.aestronglyMeasurable C
      (Eventually.of_forall fun x => hC x trivial)
  have hweak : WeakEqOn g μ A q univ w Dw 0 := by
    refine ⟨fun p => ?_, fun v hv hs => ?_⟩
    · simpa only [preimage_univ, inter_univ] using hw p
    · have hv0 : EqOn v 0 ((J).boundary N) := by
        intro x hx
        apply image_eq_zero_of_notMem_tsupport
        intro hvs
        have hi := (hs hvs).2
        rw [← (J).compl_interior] at hx
        exact hx hi
      rw [hsol v hv hv0]
      simp
  have hI : IsOpen ((J).interior N) := (J).isOpen_interior (n := ∞) (by simp)
  have := hμ.isFiniteMeasure
  have hz := ucp_interior (n := m + 1) (M := N) hμ hA hqt hI (isConnected_interior (m + 1) N) Subset.rfl
    (CapPotential.weakEqOn_mono hweak (subset_univ _)) hV hVn hVi h₀
  have ha : ∀ᵐ x ∂μ, x ∈ (J).interior N := by
    simp only [← (J).compl_boundary]
    exact (measure_eq_zero_iff_ae_notMem (μ := μ)).1 (G2.boundary_null hμ)
  filter_upwards [(ae_restrict_iff' hI.measurableSet).1 hz, ha] with x h hx
  exact h hx

end LocalCalderon.Global.N10
