module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalG6Main
import Proof.LocalCalderon.GlobalG7Main
import Proof.LocalCalderon.GlobalElectricCapRestrict
import Proof.LocalCalderon.GlobalElectricCapApprox
import Proof.LocalCalderon.H10Smooth

import Proof.LocalCalderon.GlobalN3CapGlue
import Proof.LocalCalderon.GlobalN3CapConormal
import Proof.LocalCalderon.GlobalN1E1

public section

noncomputable section
namespace LocalCalderon.Global.N3
set_option maxHeartbeats 800000
open Set MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- A smooth compact-source response has a smooth representative with classical
differential, without changing its weak equation or Dirichlet boundary condition. -/
theorem exists_smooth_response {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hi : DirichletInjective g μ A q) {F : M → ℂ} (hF : ContMDiff J Cc ∞ F) :
    ∃ U, ContMDiff J Cc ∞ U ∧ EqOn U 0 ((J).boundary M) ∧
      WeakDirichlet g μ A q U (dform U) F := by
  let _ : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFLp : MemLp F 2 μ :=
    hF.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨-, hsol, -⟩ := dirichlet_solvable n M hμ hA hqLp hi
  obtain ⟨u, Du, hu⟩ := hsol F hFLp
  obtain ⟨U, hU, hU0, he, hDe⟩ :=
    smooth_of_weakDirichlet (n := n) (M := M) hμ hA hq hF hu
  refine ⟨U, hU, hU0, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    exact h1Zero_of_smooth hU hU0
  · intro v hv hv0
    rw [← hu.2 v hv hv0]
    unfold greenPair
    apply integral_congr_ae
    filter_upwards [he, hDe] with x ex eDx
    rw [ex, eDx]

omit [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The trace of a zero-boundary function restricted to the old manifold is
supported within the compact attachment region. -/
theorem testTrace_comp_cap {Γ : Set M} (c : Cap n Γ) {U : M → ℂ}
    (hU : ContMDiff J Cc ∞ U) (hU0 : EqOn U 0 ((J).boundary M)) :
    TestTrace n Γ (U ∘ c.emb) := by
  refine ⟨hU.comp c.smooth, ?_⟩
  have hclosed : IsClosed ((Subtype.val : ((J).boundary M) → M) ⁻¹' c.Γ₀) :=
    c.isCompact_Γ₀.isClosed.preimage continuous_subtypeVal
  refine (closure_minimal (fun x hx => ?_) hclosed).trans (preimage_mono c.Γ₀_sub)
  by_contra hx₀
  apply hx
  change U (c.emb x.val) = 0
  rw [c.fixed x.val x.property (fun hx' => hx₀ (c.Γstar_sub hx'))]
  exact hU0 x.property

/-- The trace used for data inclusion is the smooth cap response restricted by the old
embedding. Its boundary support is compactly contained in the observation patch. -/
theorem solutionWithTrace_of_cap_response {Γ : Set M} (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g')
    {A A' : Form n M} (hA : SmoothForm A) (hA' : SmoothForm A') (hcA : CapForm c A A')
    {q q' : M → ℂ} (hq : MemLp q ⊤ μ) (hq' : MemLp q' ⊤ μ')
    (hqq : ∀ x, q' (c.emb x) = q x) {F U : M → ℂ} (hF : MemLp F 2 μ')
    (hFE : ∀ x, x ∉ c.E → F x = 0) (hUs : ContMDiff J Cc ∞ U)
    (hU0 : EqOn U 0 ((J).boundary M)) (hU : WeakDirichlet g' μ' A' q' U (dform U) F) :
    SolutionWithTrace g μ Γ A q (U ∘ c.emb)
      (fun x => (dform U (c.emb x)).comp (mfderiv J J c.emb x)) (U ∘ c.emb) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have htr := G6.h2Trace_of_weakDirichlet_succ hμ' hA' hq' hF hU
  have h2 := ElectricCap.cap_h2_chart_data c htr
  refine ⟨testTrace_comp_cap c hUs hU0, ?_, ?_⟩
  · intro p
    refine ⟨(h2 p).1, (h2 p).2, ?_⟩
    have hD : (fun x => (dform (n := m + 1) U (c.emb x)).comp (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) c.emb x)) =
        dform (n := m + 1) (U ∘ c.emb) := by
      funext x
      symm
      exact mfderiv_comp x (hUs.mdifferentiableAt (by simp)) (c.smooth.mdifferentiableAt (by simp))
    rw [hD]
    intro φ _ _ _
    simp only [Function.comp_apply, sub_self, smul_zero, integral_zero]
    symm
    rw [neg_eq_zero]
    apply integral_eq_zero_of_ae
    exact Filter.Eventually.of_forall fun y => by
      change φ y • (dform (n := m + 1) (U ∘ c.emb) _ _ - dform (n := m + 1) (U ∘ c.emb) _ _) = 0
      rw [sub_self, smul_zero]
  · intro v hv hb
    exact SmoothDens.greenPair_eq_zero_of_interior_tests hμ hA hq
      (u := U ∘ c.emb)
      (Du := fun x => (dform (n := m + 1) U (c.emb x)).comp (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) c.emb x))
      (fun p => (h2 p).1) (fun p i => ((h2 p).2 i).1.1)
      (fun z hz hs => ElectricCap.cap_homogeneous_on_interior_tests c hμ hμ' hg hcA
        hqq hFE hU hz hs) hv hb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [MeasurableSpace N] [BorelSpace N]

/-- Matching on the old manifolds produces both the boundary value and the conormal
pairing required at the seam. -/
theorem match_smooth_cap_response
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q')
    (hD : ∀ μ ν, MetricVolume S.g₀ μ → MetricVolume S.g₀' ν →
      DataInclusion S.g₀ S.g₀' μ ν Γ Δ ι S.A₀ S.A₀' S.q₀ S.q₀')
    {F U : M → ℂ} (hF : ContMDiff J Cc ∞ F) (hFE : ∀ x, x ∉ S.c₁.E → F x = 0)
    (hUs : ContMDiff J Cc ∞ U) (hU0 : EqOn U 0 ((J).boundary M))
    (hU : WeakDirichlet S.g₁ S.μ₁ S.A₁ S.q₁ U (dform U) F) :
    ∃ (μ : Measure M) (ν : Measure N) (v : N → ℂ) (Dv : Form n N) (l : N → ℂ),
      MetricVolume S.g₀ μ ∧ MetricVolume S.g₀' ν ∧
      SolutionWithTrace S.g₀' ν Δ S.A₀' S.q₀' v Dv l ∧
      EqOn (U ∘ S.c₁.emb) (l ∘ ι) Γ ∧
      ∀ a b, TestTrace n Γ a → TestTrace n Δ b → EqOn a (b ∘ ι) Γ →
        greenPair S.g₀ μ S.A₀ S.q₀ (U ∘ S.c₁.emb)
          (fun x => (dform U (S.c₁.emb x)).comp (mfderiv J J S.c₁.emb x)) a =
        greenPair S.g₀' ν S.A₀' S.q₀' v Dv b := by
  obtain ⟨μ, hμ⟩ := exists_metricVolume n M S.g₀
  obtain ⟨ν, hν⟩ := exists_metricVolume n N S.g₀'
  let _ : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let _ : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have hq₀ : MemLp S.q₀ ⊤ μ :=
    S.smooth₀.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₁ : MemLp S.q₁ ⊤ S.μ₁ :=
    S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFLp : MemLp F 2 S.μ₁ :=
    hF.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu := solutionWithTrace_of_cap_response S.c₁ hμ S.vol₁ S.ext₁.1
    S.smooth₀.1 S.smooth.1 S.ext₁.2.1 hq₀ hq₁ S.ext₁.2.2 hFLp hFE hUs hU0 hU
  obtain ⟨v, Dv, l, hv, hl, hp⟩ := hD μ ν hμ hν _ _ _ hu
  exact ⟨μ, ν, v, Dv, l, hμ, hν, hv, hl, hp⟩

end LocalCalderon.Global.N3

#print axioms LocalCalderon.Global.N3.exists_smooth_response
#print axioms LocalCalderon.Global.N3.solutionWithTrace_of_cap_response
#print axioms LocalCalderon.Global.N3.match_smooth_cap_response

section

noncomputable section
namespace LocalCalderon.Global.N3
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  [ConnectedSpace M] [ConnectedSpace N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
  (S : PreEnlarged n g g' Γ Δ ι A A' q q')

private theorem smoothForm_neg {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace n) P] [IsManifold J ∞ P] {B : Form n P}
    (hB : SmoothForm B) : SmoothForm (-B) := by
  intro p i
  exact (hB p i).neg

private theorem transferred_traces
    (hΓ : Patch n Γ) (hΔ : Patch n Δ) (hι : PatchMap n Γ Δ ι)
    {u a : M → ℂ} {v b : N → ℂ}
    (hu : EqOn u 0 ((J).boundary M)) (ha : EqOn a 0 ((J).boundary M))
    (hv : EqOn v 0 ((J).boundary N)) (hb : EqOn b 0 ((J).boundary N))
    (haθ : a =ᶠ[𝓝ˢ (closure S.c₁.E)] v ∘ S.θ)
    (hbθ : b =ᶠ[𝓝ˢ (closure S.c₂.E)] u ∘ S.θinv) :
    EqOn (a ∘ S.c₁.emb) ((v ∘ S.c₂.emb) ∘ ι) Γ ∧
      EqOn (u ∘ S.c₁.emb) ((b ∘ S.c₂.emb) ∘ ι) Γ := by
  obtain ⟨Ω, _, hE, _, _, _, _, hInv, _, _⟩ := S.θ_nbhd
  have both (x : M) (hx : x ∈ Γ) :
      a (S.c₁.emb x) = v (S.c₂.emb (ι x)) ∧
      u (S.c₁.emb x) = b (S.c₂.emb (ι x)) := by
    have hy := hι.1.mapsTo hx
    by_cases hs : x ∈ S.c₁.Γstar
    · have hs' : ι x ∈ S.c₂.Γstar := S.seam.1.symm ▸ mem_image_of_mem ι hs
      have hxc := (S.c₁.seam (mem_image_of_mem _ hs)).2.1
      have hyc := (S.c₂.seam (mem_image_of_mem _ hs')).2.1
      have he := S.seam.2 x hs
      have hei : S.θinv (S.c₂.emb (ι x)) = S.c₁.emb x := by rw [← he, hInv (hE hxc)]
      exact ⟨(haθ.self_of_nhdsSet hxc).trans (congrArg v he),
        ((hbθ.self_of_nhdsSet hyc).trans (congrArg u hei)).symm⟩
    · have hs' : ι x ∉ S.c₂.Γstar := by
        intro hh
        obtain ⟨z, hz, he⟩ : ι x ∈ ι '' S.c₁.Γstar := S.seam.1 ▸ hh
        have hzx := hι.1.injOn (S.c₁.Γstar_sub.trans S.c₁.Γ₀_sub hz) hx he
        exact hs (hzx ▸ hz)
      rw [S.c₁.fixed x (hΓ.2.1 hx) hs, S.c₂.fixed (ι x) (hΔ.2.1 hy) hs']
      exact ⟨(ha (hΓ.2.1 hx)).trans (hv (hΔ.2.1 hy)).symm,
        (hu (hΓ.2.1 hx)).trans (hb (hΔ.2.1 hy)).symm⟩
  exact ⟨fun x hx => (both x hx).1, fun x hx => (both x hx).2⟩

/-- Test the enlarged forward solution against a smooth lift of the transplanted
transpose solution, and conversely. The old-domain terms cancel by the measured
boundary pairing, while the cap terms cancel by covariance. -/
theorem smooth_response_pairing
    (hn : 3 ≤ n) (hΓ : Patch n Γ) (hΔ : Patch n Δ) (hι : PatchMap n Γ Δ ι)
    (hD : ∀ μ ν, MetricVolume S.g₀ μ → MetricVolume S.g₀' ν →
      DataInclusion S.g₀ S.g₀' μ ν Γ Δ ι S.A₀ S.A₀' S.q₀ S.q₀')
    {F u : M → ℂ} {H v : N → ℂ}
    (hF : ContMDiff J Cc ∞ F) (hFE : tsupport F ⊆ S.c₁.E)
    (hH : ContMDiff J Cc ∞ H) (hHE : tsupport H ⊆ S.c₂.E)
    (hu : ContMDiff J Cc ∞ u) (hu0 : EqOn u 0 ((J).boundary M))
    (hv : ContMDiff J Cc ∞ v) (hv0 : EqOn v 0 ((J).boundary N))
    (huW : WeakDirichlet S.g₁ S.μ₁ S.A₁ S.q₁ u (dform u) F)
    (hvW : WeakDirichlet S.g₂ S.μ₂ (-S.A₂) S.q₂ v (dform v) H) :
    (∫ x, F x * v (S.θ x) ∂S.μ₁) = ∫ y, H y * u (S.θinv y) ∂S.μ₂ := by
  obtain ⟨a, b, ha, hb, ha0, hb0, haθ, hbθ⟩ :=
    exists_transferred_dirichlet_tests S hu hu0 hv hv0
  obtain ⟨μ, hμ⟩ := exists_metricVolume n M S.g₀
  obtain ⟨ν, hν⟩ := exists_metricVolume n N S.g₀'
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : IsFiniteMeasure ν := hν.isFiniteMeasure
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  have hq₀ : MemLp S.q₀ ⊤ μ :=
    S.smooth₀.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₀' : MemLp S.q₀' ⊤ ν :=
    S.smooth₀.2.2.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₁ : MemLp S.q₁ ⊤ S.μ₁ :=
    S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₂ : MemLp S.q₂ ⊤ S.μ₂ :=
    S.smooth.2.2.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFLp : MemLp F 2 S.μ₁ :=
    hF.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHLp : MemLp H 2 S.μ₂ :=
    hH.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA₂neg : CapForm S.c₂ (-S.A₀') (-S.A₂) := fun x w => by
    change -S.A₂ (S.c₂.emb x) (mfderiv J J S.c₂.emb x w) = -S.A₀' x w
    rw [S.ext₂.2.1 x w]
  have hU := solutionWithTrace_of_cap_response S.c₁ hμ S.vol₁ S.ext₁.1 S.smooth₀.1
    S.smooth.1 S.ext₁.2.1 hq₀ hq₁ S.ext₁.2.2 hFLp
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hFE h))) hu hu0 huW
  have hV := solutionWithTrace_of_cap_response S.c₂ hν S.vol₂ S.ext₂.1
    (smoothForm_neg S.smooth₀.2.1) (smoothForm_neg S.smooth.2.1) hA₂neg hq₀' hq₂ S.ext₂.2.2 hHLp
    (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hHE h))) hv hv0 hvW
  obtain ⟨htrace₁, htrace₂⟩ := transferred_traces S hΓ hΔ hι hu0 ha0 hv0 hb0 haθ hbθ
  have hboundary := GlobalN1.E1.pair_boundary n M N hn S.g₀ S.g₀' μ ν hμ hν
    Γ Δ hΓ hΔ ι hι S.A₀ S.A₀' S.smooth₀.1 S.smooth₀.2.1 S.q₀ S.q₀'
    S.smooth₀.2.2.1 S.smooth₀.2.2.2 (hD μ ν hμ hν)
    _ _ _ hU _ _ _ hV _ _ (testTrace_comp_cap S.c₁ ha ha0) (testTrace_comp_cap S.c₂ hb hb0)
    htrace₁ htrace₂
  have hsplit₁ := pairing_split S.c₁ hμ S.vol₁ S.ext₁.1 S.smooth.1 S.ext₁.2.1
    S.smooth.2.2.1 S.ext₁.2.2 hu ha
  have hsplit₂ := pairing_split S.c₂ hν S.vol₂ S.ext₂.1 (smoothForm_neg S.smooth.2.1) hA₂neg
    S.smooth.2.2.2 S.ext₂.2.2 hv hb
  rw [hboundary, exterior_pairing_eq S hu ha hv hb haθ hbθ, ← hsplit₂,
    huW.2 a ha ha0, hvW.2 b hb hb0] at hsplit₁
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans
    (hsplit₁.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)))
  · change F x * v (S.θ x) = F x * a x
    by_cases h : x ∈ tsupport F
    · rw [haθ.self_of_nhdsSet (subset_closure (hFE h))]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul]
  · change H y * b y = H y * u (S.θinv y)
    by_cases h : y ∈ tsupport H
    · rw [hbθ.self_of_nhdsSet (subset_closure (hHE h))]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul]

end LocalCalderon.Global.N3

#print axioms LocalCalderon.Global.N3.smooth_response_pairing

end
end
