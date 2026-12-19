module

public import Proof.LocalCalderon.GlobalN1NormalizedJetCaller
public import Proof.LocalCalderon.GlobalN1NormalizedJetRecovery
public import Proof.LocalCalderon.GlobalN1TangentialCaller
import Mathlib

/-! # From the measured collar moment identity to boundary determination -/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1

open Set MeasureTheory
open LocalCalderon.Global LocalCalderon.Global.Cap
open scoped ContDiff Manifold

variable {m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]

local notation "J" => 𝓡∂ (m + 1)
local notation "F" => E (m + 1)
local notation "Cc" => 𝓘(ℝ, ℂ)

variable (m M N) in
/-- In the signed normal collars, actual matching data force the first possible
coefficient of the bilinear form difference to vanish. -/
def measured_collar_momentStmt : Prop :=
  ∀ [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold J ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N],
  ∀ (_hn : 3 ≤ m + 1) {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (_hμ : MetricVolume g μ) (_hν : MetricVolume g' ν) {Γ : Set M} {Δ : Set N} {ι : M → N}
    (_hΓ : Patch (m + 1) Γ) (_hΔ : Patch (m + 1) Δ) (_hι : PatchMap (m + 1) Γ Δ ι)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (_hA : SmoothForm A) (_hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ} (_hq : ContMDiff J Cc ∞ q) (_hq' : ContMDiff J Cc ∞ q')
    (_hD : DataInclusion g g' μ ν Γ Δ ι A A' q q') {x : M} (D : AlignedNormalCharts g g' Γ ι x)
    (S : SignedNormalCollar D.L g A q D.y) (T : SignedNormalCollar D.R g' A' q' D.y)
    {U : Set F} (_hU : IsOpen U) (_hUL : U ⊆ Metric.ball D.y S.r) (_hUR : U ⊆ Metric.ball D.y T.r)
    (k : ℕ) (_hk : 0 < k)
    (_hjets : ∀ z, plainCollar m (z, 0) ∈ U → S.collar.JetsBelow T.collar k z),
    ∀ z, plainCollar m (z, 0) ∈ U → ∀ ξ ≠ 0, S.collar.leadingMoment T.collar k z ξ = 0

variable (m M N) in
/-- The collar moment identity on an open subset of the Euclidean face. -/
def aligned_collar_momentStmt : Prop :=
  ∀ [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold J ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N],
  ∀ (_hn : 3 ≤ m + 1) {g : Metric (m + 1) M} {g' : Metric (m + 1) N} {μ : Measure M} {ν : Measure N}
    (_hμ : MetricVolume g μ) (_hν : MetricVolume g' ν) {Γ : Set M} {Δ : Set N} {ι : M → N}
    (_hΓ : Patch (m + 1) Γ) (_hΔ : Patch (m + 1) Δ) (_hι : PatchMap (m + 1) Γ Δ ι)
    {A : Form (m + 1) M} {A' : Form (m + 1) N} (_hA : SmoothForm A) (_hA' : SmoothForm A')
    {q : M → ℂ} {q' : N → ℂ} (_hq : ContMDiff J Cc ∞ q) (_hq' : ContMDiff J Cc ∞ q')
    (_hD : DataInclusion g g' μ ν Γ Δ ι A A' q q') {x : M} (D : AlignedNormalCharts g g' Γ ι x)
    (S : SignedNormalCollar D.L g A q D.y) (T : SignedNormalCollar D.R g' A' q' D.y)
    {V : Set (E m)} (_hV : IsOpen V) (_hv : V ⊆ S.reads.signedFaceDomain ∩ T.reads.signedFaceDomain)
    (k : ℕ) (_hk : 0 < k) (_hjets : ∀ z ∈ V, S.collar.JetsBelow T.collar k z.ofLp),
    ∀ z ∈ V, ∀ ξ ≠ 0, S.collar.leadingMoment T.collar k z.ofLp ξ = 0

theorem measured_collar_moment_of_aligned (h : aligned_collar_momentStmt m M N) :
    measured_collar_momentStmt m M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' μ ν hμ hν Γ Δ ι hΓ hΔ hι A A' hA hA' q q' hq hq' hD x D
    S T U hU hUL hUR k hk hj z hz ξ hξ
  let ψ : E m → F := fun a => euclideanCollar m (a, 0)
  let V : Set (E m) := ψ ⁻¹' U
  have hψ : Continuous ψ := (euclideanCollar m).continuous.comp (continuous_id'.prodMk continuous_const)
  have hV : IsOpen V := hU.preimage hψ
  have hsub : V ⊆ S.reads.signedFaceDomain ∩ T.reads.signedFaceDomain :=
    fun a ha => ⟨hUL ha, hUR ha⟩
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)
  exact h hn hμ hν hΓ hΔ hι hA hA' hq hq' hD D S T hV hsub k hk
    (fun a ha => hj a.ofLp ha) (e.symm z) hz ξ hξ

section Charts

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [IsManifold (𝓡∂ (m + 1)) ∞ N] [MeasurableSpace N] [BorelSpace N]

def AlignedNormalCharts.recenter {g : Metric (m + 1) M} {g' : Metric (m + 1) N}
    {Γ : Set M} {ι : M → N} {x : M} (D : AlignedNormalCharts g g' Γ ι x) {y : F}
    (hy : y ∈ modelChartTarget D.L) (hy₀ : y 0 = 0) :
    AlignedNormalCharts g g' Γ ι (modelChartInverse D.L y) where
  L := D.L
  R := D.R
  y := y
  ambient_eq := D.ambient_eq
  y_target := hy
  y_face := hy₀
  y_point := rfl
  footprint := D.footprint
  face_eq := D.face_eq
  normal_left := D.normal_left
  normal_right := D.normal_right

theorem normalized_jet_comparison_of_moment
    (hmoment : measured_collar_momentStmt m M N) : normalized_jet_comparisonStmt m M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' μ ν hμ hν Γ Δ ι hΓ hΔ hι A A' hA hA' q q' hq hq' hD x D hN
  intro y hy hy₀
  let B := D.recenter hy hy₀
  have hyR : y ∈ modelChartTarget D.R := D.right_target ▸ hy
  obtain ⟨S⟩ := exists_signedNormalCollar D.L g hA hq hy D.normal_left hN.1
  obtain ⟨T⟩ := exists_signedNormalCollar D.R g' hA' hq' hyR D.normal_right hN.2.1
  obtain ⟨V, hV, hyV, _, hmatch⟩ := B.tangentialGram_eqOn hn hμ hν hΓ hΔ hι hA hA' hq hq' hD
  let P : F → E m := fun z => ((euclideanCollar m).symm z).1
  let U := Metric.ball y S.r ∩ Metric.ball y T.r ∩ P ⁻¹' V
  let W : Set (Fin m → ℝ) := {z | plainCollar m (z, 0) ∈ U}
  have hP : Continuous P := continuous_fst.comp (euclideanCollar m).symm.continuous
  have hU : IsOpen U := (Metric.isOpen_ball.inter Metric.isOpen_ball).inter (hV.preimage hP)
  have hyU : y ∈ U := ⟨⟨Metric.mem_ball_self S.hr, Metric.mem_ball_self T.hr⟩, hyV⟩
  have face_data (z : Fin m → ℝ) (hz : z ∈ W) :
      plainCollar m (z, 0) ∈ U ∩ range J := ⟨hz, mem_range_iff.2 (show 0 ≤ (plainCollar m (z, 0)) 0 by simp)⟩
  have h0 : ∀ z ∈ W, S.collar.h z 0 = T.collar.h z 0 := by
    intro z hz
    let u := plainCollar m (z, 0)
    have hzU : u ∈ U := hz
    have huJ : u ∈ halfSpace (m + 1) := (C1.halfSpace_eq_range (n := m + 1)).symm ▸ (face_data z hz).2
    have hS := S.gram_eq ⟨hzU.1.1, huJ⟩
    have hT := T.gram_eq ⟨hzU.1.2, huJ⟩
    have hu0 : euclideanCollar m (P u, 0) = u := by
      change euclideanCollar m ( (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm z, 0) = u
      rfl
    ext i j
    have hSL := congrArg (fun H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => H i.succ j.succ) hS
    have hTR := congrArg (fun H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => H i.succ j.succ) hT
    change S.collar.h ((plainCollar m).symm u).1 ((plainCollar m).symm u).2 i j = _ at hSL
    change T.collar.h ((plainCollar m).symm u).1 ((plainCollar m).symm u).2 i j = _ at hTR
    dsimp only [u] at hSL hTR
    rw [(plainCollar m).symm_apply_apply] at hSL hTR
    have hm := congrArg (fun H : Matrix (Fin m) (Fin m) ℝ => H i j) (hmatch hzU.2)
    change modelChartGramWithin g D.L (euclideanCollar m (P u, 0)) i.succ j.succ =
      modelChartGramWithin g' D.R (euclideanCollar m (P u, 0)) i.succ j.succ at hm
    rw [hu0] at hm
    exact hSL.trans (hm.trans hTR.symm)
  have hCr : ∀ z ∈ W, ∀ k, (iteratedDeriv k (S.collar.q z) 0).re = 0 := by
    intro z hz
    have huJ : plainCollar m (z, 0) ∈ halfSpace (m + 1) :=
      (C1.halfSpace_eq_range (n := m + 1)).symm ▸ (face_data z hz).2
    have huL : plainCollar m (z, 0) ∈ modelChartTarget D.L :=
      (modelChartTarget_eq D.L).symm ▸ ⟨S.ambient_sub (face_data z hz).1.1.1, huJ⟩
    exact S.real_potential_normal_jets (face_data z hz).1.1.1 (hN.2.2.1 _ huL (plainCollar_height _))
  have hDr : ∀ z ∈ W, ∀ k, (iteratedDeriv k (T.collar.q z) 0).re = 0 := by
    intro z hz
    have huJ : plainCollar m (z, 0) ∈ halfSpace (m + 1) :=
      (C1.halfSpace_eq_range (n := m + 1)).symm ▸ (face_data z hz).2
    have huR : plainCollar m (z, 0) ∈ modelChartTarget D.R :=
      (modelChartTarget_eq D.R).symm ▸ ⟨T.ambient_sub (face_data z hz).1.1.2, huJ⟩
    exact T.real_potential_normal_jets (face_data z hz).1.1.2 (hN.2.2.2 _ huR (plainCollar_height _))
  have htop := hmoment hn hμ hν hΓ hΔ hι hA hA' hq hq' hD B S T hU
    (fun _ hu => hu.1.1) (fun _ hu => hu.1.2)
  have hjet := Collar.all_normal_jets (U := W) (by omega : 2 ≤ m) h0
    (fun z _ t => posDef_isSymm (S.positive (z, t))) (fun z _ t => posDef_isSymm (T.positive (z, t)))
    hCr hDr (fun k hk hj z hz => htop k hk hj z hz)
  exact native_jets_of_signed_collar_jets S T hU (fun _ hu => hu.1.1) (fun _ hu => hu.1.2)
    hjet y hyU hy₀

end Charts
end LocalCalderon.GlobalN1
