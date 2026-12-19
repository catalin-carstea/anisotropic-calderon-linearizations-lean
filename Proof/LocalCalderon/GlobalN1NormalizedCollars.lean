module

public import Proof.LocalCalderon.GlobalN1RestrictCollars
public import Proof.LocalCalderon.GlobalN1ConformalNormalize
public import Proof.LocalCalderon.GlobalN1MagneticNormalize
public import Proof.LocalCalderon.GlobalN1NativeSubpatch
import Proof.LocalCalderon.GlobalN0Gauge
import Proof.LocalCalderon.GlobalG2
import Mathlib

/-! # Local normalized collars from actual measured magnetic data -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set Filter MeasureTheory
open LocalCalderon.Global LocalCalderon.Global.Cap LocalCalderon.Global.N2
open scoped ContDiff Manifold Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) N] [IsManifold (𝓡∂ (m + 1)) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "PChart" => ProductBoundaryChart (m + 1)

def NormalizedNativePair {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {Γ : Set M} {ι : M → N} {x : M} (D : AlignedNormalCharts g g' Γ ι x)
    (A : Form (m + 1) M) (A' : Form (m + 1) N) (q : M → ℂ) (q' : N → ℂ) : Prop :=
  (∀ y ∈ modelChartTarget D.L, modelChartMagneticWithin D.L A y 0 = 0) ∧
  (∀ y ∈ modelChartTarget D.R, modelChartMagneticWithin D.R A' y 0 = 0) ∧
  (∀ y ∈ modelChartTarget D.L, y 0 = 0 →
    FlatAgree (fun z => (q (modelChartInverse D.L z)).re) 0 y) ∧
  (∀ y ∈ modelChartTarget D.R, y 0 = 0 →
    FlatAgree (fun z => (q' (modelChartInverse D.R z)).re) 0 y)

theorem AlignedNormalCharts.right_target {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {Γ : Set M} {ι : M → N} {x : M} (D : AlignedNormalCharts g g' Γ ι x) :
    modelChartTarget D.L = modelChartTarget D.R := by
  rw [modelChartTarget_eq_range, modelChartTarget_eq_range, D.ambient_eq]

theorem AlignedNormalCharts.right_center {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {Γ : Set M} {ι : M → N} {x : M} (D : AlignedNormalCharts g g' Γ ι x) :
    modelChartInverse D.R D.y = ι x := by
  let z := splitL (m + 1) D.y
  have hz0 : z.2 = 0 := D.y_face
  have hz' : (z.1, (0 : ℝ)) = z := Prod.ext rfl hz0.symm
  have ht : z ∈ D.L.coord.target := D.y_target
  have he := D.face_eq z.1 (hz'.symm ▸ ht)
  rw [hz'] at he
  exact he.trans (congrArg ι D.y_point)

theorem nativeRead_modelChartInverse (L : PChart M) {y : F} (hy : y ∈ modelChartTarget L) :
    nativeRead L (modelChartInverse L y) = y := by
  change (splitL (m + 1)).symm (L.coord (L.coord.symm (splitL (m + 1) y))) = y
  rw [L.coord.right_inv hy, (splitL (m + 1)).symm_apply_apply]

theorem exists_native_neighborhood (D : PChart M) {y₀ : F} (hy₀ : y₀ ∈ modelChartTarget D)
    {U : Set M} (hU : IsOpen U) (hxU : modelChartInverse D y₀ ∈ U) :
    ∃ W : Set F, IsOpen W ∧ y₀ ∈ W ∧ MapsTo (modelChartInverse D) (W ∩ modelChartTarget D) U := by
  have h := ((modelChartInverse_contMDiffOn D).continuousOn y₀ hy₀).preimage_mem_nhdsWithin
    (hU.mem_nhds hxU)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  obtain ⟨W, hWV, hW, hyW⟩ := mem_nhds_iff.mp hV
  exact ⟨W, hW, hyW, fun _ hy => hsub ⟨hWV hy.1, hy.2⟩⟩

theorem exists_native_zero_normal_form (D : PChart M) (g : Metric (m + 1) M)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {y₀ : F} (hy₀ : y₀ ∈ modelChartTarget D) (hy0 : y₀ 0 = 0) :
    ∃ κ : M → ℂ, ∃ W : Set F, ContMDiff J Cc ∞ κ ∧ (∀ x, κ x ≠ 0) ∧
      EqOn κ 1 ((J).boundary M) ∧ SmoothForm (magneticGaugeForm A κ) ∧
      IsOpen W ∧ y₀ ∈ W ∧ ∀ y ∈ W ∩ modelChartTarget D,
        modelChartMagneticWithin D (magneticGaugeForm A κ) y 0 = 0 := by
  obtain ⟨r, G, B, Q, hr, _, hsub, hG, hB, hQ, hGe, hBe, hQe⟩ :=
    exists_signed_modelChart_data D g hA hq hy₀
  let b : Zt (m + 1) × ℝ → ℂ := fun z => B ((splitL (m + 1)).symm z) 0
  have hb : ContDiff ℝ ∞ b := (hB 0).comp (splitL (m + 1)).symm.contDiff
  refine exists_magnetic_normalization D hA hb hy₀ hy0 Metric.isOpen_ball
    (Metric.mem_ball_self hr) ?_
  intro y hy
  change B ((splitL (m + 1)).symm (splitL (m + 1) y)) 0 = _
  rw [(splitL (m + 1)).symm_apply_apply]
  exact congrFun (hBe ⟨hy.1, (modelChartTarget_eq D ▸ hy.2).2⟩) 0

theorem gauges_compose_id_patch (hn : 3 ≤ m + 1) {Γ : Set M} (hΓ : Patch (m + 1) Γ)
    {g g₀ g₁ : Metric (m + 1) M} {A A₀ A₁ : Form (m + 1) M} {q q₀ q₁ : M → ℂ}
    (h : Gauges g g₀ Γ id A A₀ q q₀) (h' : Gauges g₀ g₁ Γ id A₀ A₁ q₀ q₁) :
    Gauges g g₁ Γ id A A₁ q q₁ := by
  have hP : Patch (m + 1) (id '' Γ) := by simpa using hΓ
  have hG : Gauges g₀ g₁ (id '' Γ) id A₀ A₁ q₀ q₁ := by simpa using h'
  simpa using N10.gauges_compose hn hΓ hP h hG

theorem exists_normalized_measured_collars (hn : 3 ≤ m + 1)
    {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    {Γ : Set M} {Δ : Set N} {ι : M → N}
    (hΓ : Patch (m + 1) Γ) (hΔ : Patch (m + 1) Δ) (hι : PatchMap (m + 1) Γ Δ ι)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (hA : SmoothForm A) (hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ} (hq : ContMDiff J Cc ∞ q) (hq' : ContMDiff J Cc ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q') {x : M} (hx : x ∈ Γ) :
    ∃ (g₀ : Metric (m + 1) M) (g₀' : Metric (m + 1) N) (A₀ : Form (m + 1) M)
      (A₀' : Form (m + 1) N) (q₀ : M → ℂ) (q₀' : N → ℂ) (μ₀ : Measure M) (ν₀ : Measure N)
      (D : AlignedNormalCharts g₀ g₀' Γ ι x),
      Gauges g g₀ Γ id A A₀ q q₀ ∧ Gauges g' g₀' Δ id A' A₀' q' q₀' ∧
      SmoothForm A₀ ∧ SmoothForm A₀' ∧ ContMDiff J Cc ∞ q₀ ∧ ContMDiff J Cc ∞ q₀' ∧
      MetricVolume g₀ μ₀ ∧ MetricVolume g₀' ν₀ ∧
      DataInclusion g₀ g₀' μ₀ ν₀ Γ Δ ι A₀ A₀' q₀ q₀' ∧ NormalizedNativePair D A₀ A₀' q₀ q₀' := by
  obtain ⟨B⟩ := exists_alignedNormalCharts g g' hΓ hΔ hι hx
  have hBR := B.right_target ▸ B.y_target
  obtain ⟨g₀, q₀, U, hG, hq₀, hU, hyU, hf⟩ := exists_conformal_normalization B.L g hA hq hΓ
    B.y_target (fun y hy => (B.normal_left y hy).1)
    (fun y hy i => (B.normal_left y hy).2 i.succ (Fin.succ_ne_zero i))
  obtain ⟨g₀', q₀', U', hG', hq₀', hU', hyU', hf'⟩ :=
    exists_conformal_normalization B.R g' hA' hq' hΔ hBR (fun y hy => (B.normal_right y hy).1)
      (fun y hy i => (B.normal_right y hy).2 i.succ (Fin.succ_ne_zero i))
  obtain ⟨D⟩ := exists_alignedNormalCharts g₀ g₀' hΓ hΔ hι hx
  have hDR := D.right_target ▸ D.y_target
  obtain ⟨κ, Z, hκ, hk, hkB, hA₀, hZ, hyZ, hk₀⟩ :=
    exists_native_zero_normal_form D.L g₀ hA hq₀ D.y_target D.y_face
  obtain ⟨κ', Z', hκ', hk', hkB', hA₀', hZ', hyZ', hk₀'⟩ :=
    exists_native_zero_normal_form D.R g₀' hA' hq₀' hDR D.y_face
  let O := B.L.coord.source ∩ nativeRead B.L ⁻¹' U
  let O' := B.R.coord.source ∩ nativeRead B.R ⁻¹' U'
  have hO : IsOpen O :=
    (nativeRead_smooth B.L).continuousOn.isOpen_inter_preimage B.L.open_source hU
  have hO' : IsOpen O' :=
    (nativeRead_smooth B.R).continuousOn.isOpen_inter_preimage B.R.open_source hU'
  have hxO : modelChartInverse D.L D.y ∈ O := by
    rw [D.y_point, ← B.y_point]
    exact ⟨B.L.coord.map_target B.y_target, show nativeRead B.L (modelChartInverse B.L B.y) ∈ U from
      (nativeRead_modelChartInverse B.L B.y_target).symm ▸ hyU⟩
  have hxO' : modelChartInverse D.R D.y ∈ O' := by
    rw [D.right_center, ← B.right_center]
    exact ⟨B.R.coord.map_target hBR, show nativeRead B.R (modelChartInverse B.R B.y) ∈ U' from
      (nativeRead_modelChartInverse B.R hBR).symm ▸ hyU'⟩
  obtain ⟨V, hV, hyV, hVL⟩ := exists_native_neighborhood D.L D.y_target hO hxO
  obtain ⟨V', hV', hyV', hVR⟩ := exists_native_neighborhood D.R hDR hO' hxO'
  let Tₐ := splitL (m + 1) ⁻¹' D.L.ambient
  let T := Tₐ ∩ (Z ∩ Z') ∩ (V ∩ V')
  have hTₐ : IsOpen Tₐ := D.L.open_ambient.preimage (splitL (m + 1)).continuous
  have hT : IsOpen T := (hTₐ.inter (hZ.inter hZ')).inter (hV.inter hV')
  have hyT : D.y ∈ T := ⟨⟨(modelChartTarget_eq_range D.L ▸ D.y_target).1, hyZ, hyZ'⟩, hyV, hyV'⟩
  let W := (splitL (m + 1)).symm ⁻¹' T
  have hW : IsOpen W := hT.preimage (splitL (m + 1)).symm.continuous
  have hWL : W ⊆ D.L.ambient := by
    intro z hz
    have h : splitL (m + 1) ((splitL (m + 1)).symm z) ∈ D.L.ambient := hz.1.1
    rwa [(splitL (m + 1)).apply_symm_apply] at h
  have hyW : splitL (m + 1) D.y ∈ W := by
    change (splitL (m + 1)).symm (splitL (m + 1) D.y) ∈ T
    rwa [(splitL (m + 1)).symm_apply_apply]
  let E := D.restrict hW hWL hyW
  have hLt : modelChartTarget E.L = T ∩ modelChartTarget D.L := by
    change modelChartTarget (restrictAmbient D.L hW hWL) = _
    rw [modelChartTarget_restrict]
    have h : splitL (m + 1) ⁻¹' W = T := by
      ext z
      change (splitL (m + 1)).symm (splitL (m + 1) z) ∈ T ↔ z ∈ T
      rw [(splitL (m + 1)).symm_apply_apply]
    rw [h]
  have hRt : modelChartTarget E.R = T ∩ modelChartTarget D.R := by
    rw [← E.right_target, ← D.right_target, hLt]
  let A₀ := magneticGaugeForm A κ
  let A₀' := magneticGaugeForm A' κ'
  have hG₀ := gauges_compose_id_patch hn hΓ hG (gauges_magnetic_id g₀ A q₀ hΓ hκ hk (hkB.mono hΓ.2.1))
  have hG₀' := gauges_compose_id_patch hn hΔ hG'
    (gauges_magnetic_id g₀' A' q₀' hΔ hκ' hk' (hkB'.mono hΔ.2.1))
  obtain ⟨μ₀, hμ₀⟩ := exists_metricVolume (m + 1) M g₀
  obtain ⟨ν₀, hν₀⟩ := exists_metricVolume (m + 1) N g₀'
  refine ⟨g₀, g₀', A₀, A₀', q₀, q₀', μ₀, ν₀, E, hG₀, hG₀', hA₀, hA₀', hq₀, hq₀',
    hμ₀, hν₀, dataInclusion_gauge_congr hn hμ hν hΓ hΔ hι hA hA₀ hA' hA₀' hq hq₀ hq' hq₀'
      hG₀ hG₀' hD hμ₀ hν₀, ?_⟩
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy hy0 => ?_, fun y hy hy0 => ?_⟩
  · have h := hLt ▸ hy
    rw [modelChartMagneticWithin_mono A₀ E.L D.L hWL rfl hy]
    exact hk₀ y ⟨h.1.1.2.1, h.2⟩
  · have h := hRt ▸ hy
    rw [modelChartMagneticWithin_mono A₀' E.R D.R (D.ambient_eq ▸ hWL) rfl hy]
    exact hk₀' y ⟨h.1.1.2.2, h.2⟩
  · have h := hLt ▸ hy
    have hqflat := flat_scalar_read_change_productChart B.L D.L
      (Complex.reCLM.contDiff.contMDiff.comp hq₀) h.2 (hVL ⟨h.1.2.1, h.2⟩).1
    have ha := hVL ⟨h.1.2.1, h.2⟩
    have hface : nativeRead B.L (modelChartInverse D.L y) 0 = 0 := by
      have hb : modelChartInverse D.L y ∈ (J).boundary M :=
        ((J).isBoundaryPoint_iff_not_isInteriorPoint _).2 (fun hi => by
          have hh := (D.L.interior_iff _ (D.L.coord.map_target h.2)).mp hi
          rw [D.L.coord.right_inv h.2, splitL_apply_snd, hy0] at hh
          exact lt_irrefl 0 hh)
      exact (splitL_symm_zero' _).trans (productChart_height_zero_of_boundary B.L ha.1 hb)
    exact hqflat (hf _ ⟨ha.2, mapsTo_nativeRead_target B.L ha.1⟩ hface)
  · have h := hRt ▸ hy
    have hqflat := flat_scalar_read_change_productChart B.R D.R
      (Complex.reCLM.contDiff.contMDiff.comp hq₀') h.2 (hVR ⟨h.1.2.2, h.2⟩).1
    have ha := hVR ⟨h.1.2.2, h.2⟩
    have hface : nativeRead B.R (modelChartInverse D.R y) 0 = 0 := by
      have hb : modelChartInverse D.R y ∈ (J).boundary N :=
        ((J).isBoundaryPoint_iff_not_isInteriorPoint _).2 (fun hi => by
          have hh := (D.R.interior_iff _ (D.R.coord.map_target h.2)).mp hi
          rw [D.R.coord.right_inv h.2, splitL_apply_snd, hy0] at hh
          exact lt_irrefl 0 hh)
      exact (splitL_symm_zero' _).trans (productChart_height_zero_of_boundary B.R ha.1 hb)
    exact hqflat (hf' _ ⟨ha.2, mapsTo_nativeRead_target B.R ha.1⟩ hface)

end LocalCalderon.GlobalN1
