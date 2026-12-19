module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalT14WeakPairing
import Proof.LocalCalderon.GlobalT14BoundaryUCP
import Proof.LocalCalderon.WeakGreenData
import Proof.LocalCalderon.TransportMult
import Proof.LocalCalderon.TransportZT
import Proof.LocalCalderon.H10Smooth
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib

/-! # N10: subtract solution traces and localize a zero trace to the seam -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)
theorem lip_face_observed {v : M → ℂ} (hv : ContMDiff J 𝓘(ℝ, ℂ) ∞ v)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ) (hb : EqOn v 0 Γ)
    (p : M) : ∀ K ⊆ observedChart (m := m) p Γ, IsCompact K →
      ∃ L, ∀ y ∈ K, ‖v ((extChartAt J p).symm y)‖ ≤ L * y 0 := by
  intro K hKT hK
  obtain ⟨O, hO, hOT⟩ := observedChart_relOpen p hΓ
  have hKO : K ⊆ O := fun y hy => by have := hKT hy; rw [hOT] at this; exact this.1
  obtain ⟨ζ, hζ, hζ1, hζc, hζO, -⟩ :=
    IsCompact.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E (m + 1)) hK hO hKO
  have hζ' : ContDiff ℝ ∞ ζ := contMDiff_iff_contDiff.mp hζ
  set w : E (m + 1) → ℂ := fun y => v ((extChartAt J p).symm y) with hw
  have hwc : ContDiffOn ℝ ∞ w (observedChart (m := m) p Γ) :=
    (contDiffOn_comp_symm hv p).mono (observedChart_subset p Γ)
  set Φ : E (m + 1) → ℂ := fun y => (ζ y : ℂ) * w y with hΦ
  have hΦc : ContDiffOn ℝ ∞ Φ (range J) := by
    intro y hy
    by_cases hyO : y ∈ O
    · have hyT : y ∈ observedChart (m := m) p Γ := by rw [hOT]; exact ⟨hyO, hy⟩
      have h1 : ContDiffWithinAt ℝ ∞ Φ (observedChart (m := m) p Γ) y :=
        ((Complex.ofRealCLM.contDiff.comp hζ').contDiffAt.contDiffWithinAt).mul (hwc y hyT)
      rw [hOT, inter_comm] at h1
      exact (contDiffWithinAt_inter (hO.mem_nhds hyO)).1 h1
    · have hys : y ∉ tsupport ζ := fun h => hyO (hζO h)
      have hev : Φ =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hys] with z hz
        simp [hΦ, image_eq_zero_of_notMem_tsupport hz]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  obtain ⟨W, hW, hWΦ⟩ := exists_contDiff_eqOn_range hΦc
  -- the projection to the face
  set pr : E (m + 1) → E (m + 1) := fun y => y - (y 0) • axis 0 with hpr
  have hpr0 : ∀ y, pr y 0 = 0 := fun y => by simp [hpr, axis]
  have hprR : ∀ y, pr y ∈ range J := fun y => by
    rw [range_modelWithCornersEuclideanHalfSpace]; simp [hpr0]
  have hWpr : ∀ y, W (pr y) = 0 := by
    intro y
    rw [hWΦ (hprR y)]
    by_cases hyO : pr y ∈ O
    · have hT : pr y ∈ observedChart (m := m) p Γ := by rw [hOT]; exact ⟨hyO, hprR y⟩
      have hpΓ : (extChartAt J p).symm (pr y) ∈ Γ := by
        rcases hT with hI | hΓy
        · have hyI := interior_mono (extChartAt_target_subset_range p) hI
          rw [interior_range_modelWithCornersEuclideanHalfSpace] at hyI
          exact False.elim (lt_irrefl (0 : ℝ) (hpr0 y ▸ hyI))
        · exact hΓy.2
      have h0 := hb hpΓ
      simp only [Pi.zero_apply] at h0
      simp only [hΦ, hw, h0, mul_zero]
    · have hys : pr y ∉ tsupport ζ := fun h => hyO (hζO h)
      simp [hΦ, image_eq_zero_of_notMem_tsupport hys]
  -- the compact set of segments
  set S := (fun q : E (m + 1) × ℝ => q.1 - (q.2 * q.1 0) • axis 0) '' (K ×ˢ Icc 0 1) with hS
  have hSc : IsCompact S := (hK.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn
    ((hW.continuous_fderiv (by simp)).continuousOn)
  refine ⟨C, fun y hy => ?_⟩
  have hyR : y ∈ range J := (extChartAt_target_subset_range p) (observedChart_subset p Γ (hKT hy))
  have hy1 : ζ y = 1 := hζ1.self_of_nhdsSet y hy
  have hwy : w y = W y := by rw [hWΦ hyR]; simp [hΦ, hy1]
  have hseg : segment ℝ (pr y) y ⊆ S := by
    intro z hz
    obtain ⟨a, b, ha, hb', hab, rfl⟩ := hz
    refine ⟨(y, a), ⟨hy, ha, by linarith⟩, ?_⟩
    simp only [hpr]
    rw [show b = 1 - a by linarith]
    module
  have hmvt := (convex_segment (pr y) y).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hW.differentiable (by simp)) z) (fun z hz => hC z (hseg hz))
    (left_mem_segment ℝ (pr y) y) (right_mem_segment ℝ (pr y) y)
  rw [hWpr, sub_zero] at hmvt
  have hn : ‖y - pr y‖ = y 0 := by
    have : y - pr y = (y 0) • axis 0 := by simp [hpr]
    rw [this, norm_smul]
    have h0 : 0 ≤ y 0 := by
      have := hyR; rw [range_modelWithCornersEuclideanHalfSpace] at this; exact this
    simp [axis, Real.norm_eq_abs, abs_of_nonneg h0]
  rw [hn] at hmvt
  show ‖w y‖ ≤ C * y 0
  rw [hwy]; exact hmvt

theorem trace_byParts_observed {u h : M → ℂ} {Du : Form (m + 1) M}
    (hh : ContMDiff J Cc ∞ h) (hu : H2Trace u Du h)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ) (hhΓ : EqOn h 0 Γ) (p : M) :
    ByParts (observedChart (m := m) p Γ) 0 (u ∘ (extChartAt J p).symm)
      (fun y => Du ((extChartAt J p).symm y) (frame p y 0)) := by
  let e := extChartAt J p
  let T := observedChart (m := m) p Γ
  have hs : T ⊆ e.target := observedChart_subset p Γ
  obtain ⟨O, hO, hT⟩ := observedChart_relOpen p hΓ
  have hL := T1Div.localL2_mono (localL2_comp_symm hh p) hs
  have hD := T1Div.localL2_mono (localL2_of_continuousOn (continuousOn_dhk hh p 0)) hs
  have hB : ByParts T 0 (h ∘ e.symm) (dhk h p 0) :=
    byParts_zero ⟨O, hO, hT⟩ hL hD
      ((hasWeakLineDerivOn_dhk hh p 0).mono (interior_mono hs))
      (lip_face_observed hh hΓ hhΓ p)
  have hd := H2Trace.zeroTrace_data hh hu p
  have hB₀ : ByParts T 0 (fun y => u (e.symm y) - h (e.symm y))
      (fun y => Du (e.symm y) (frame p y 0) - dhk h p 0 y) := by
    unfold T
    rw [hT]
    exact ByParts.restrict_half hO (measurableSet_extChartAt_target p) (hT ▸ hs)
      (extChartAt_target_subset_range p) (hd.2.2 0)
  have hSum := byParts_add (observedChart_relOpen p hΓ) (T1Div.localL2_mono hd.1 hs)
    hL (T1Div.localL2_mono (hd.2.1 0) hs) hD hB₀ hB
  change ByParts T 0 (fun y => u (e.symm y)) _
  simpa only [Pi.add_apply, Function.comp_apply, sub_add_cancel] using hSum

section Subtract

theorem byParts_sub_complex {T : Set (E (m + 1))} (hT : RelOpen T) {i : Fin (m + 1)}
    {u v U V : E (m + 1) → ℂ}
    (hu : LocalL2 T u) (hv : LocalL2 T v) (hU : LocalL2 T U) (hV : LocalL2 T V)
    (h₁ : ByParts T i u U) (h₂ : ByParts T i v V) :
    ByParts T i (fun z => u z - v z) (fun z => U z - V z) := by
  have h := byParts_add hT hu (fun K hK hKc => (hv K hK hKc).const_smul (-1 : ℂ))
    hU (fun K hK hKc => (hV K hK hKc).const_smul (-1 : ℂ)) h₁
    (byParts_const_smul (-1) h₂)
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg] using h

theorem h2Trace_sub {u v h l : M → ℂ} {Du Dv : Form (m + 1) M}
    (hh : ContMDiff J Cc ∞ h) (hl : ContMDiff J Cc ∞ l)
    (hu : H2Trace u Du h) (hv : H2Trace v Dv l) :
    H2Trace (u - v) (Du - Dv) (h - l) := by
  intro p
  obtain ⟨huL, huD, -⟩ := hu p
  obtain ⟨hvL, hvD, -⟩ := hv p
  refine ⟨huL.sub hvL, fun i => ?_, ?_⟩
  · refine ⟨?_, fun j => ?_⟩
    · exact weakPartial_sub (huD i).1 (hvD i).1
    · obtain ⟨x, hx⟩ := (huD i).2 j
      obtain ⟨y, hy⟩ := (hvD i).2 j
      exact ⟨fun z => x z - y z, by simpa only [Pi.sub_apply, _root_.sub_apply] using weakPartial_sub hx hy⟩
  · have hU := H2Trace.zeroTrace_data hh hu p
    have hV := H2Trace.zeroTrace_data hl hv p
    have hB := byParts_sub_complex (extChartAt_target_eq_inter (m := m) (M := M) p)
      hU.1 hV.1 (hU.2.1 0) (hV.2.1 0) (hU.2.2 0) (hV.2.2 0)
    have hd (y : E (m + 1)) : dhk (h - l) p 0 y = dhk h p 0 y - dhk l p 0 y := by
      unfold dhk
      rw [mfderiv_sub (hh.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))]
      rfl
    refine LocalCalderon.byParts_congr (extChartAt_target_eq_inter (m := m) (M := M) p) ?_ ?_ hB
    · intro y hy
      simp only [Pi.sub_apply]
      ring
    · intro y hy
      change _ = (Du - Dv) ((extChartAt J p).symm y) (frame p y 0) - dhk (h - l) p 0 y
      rw [hd]
      simp only [Pi.sub_apply, _root_.sub_apply]
      ring

end Subtract
end LocalCalderon.Global.N10
