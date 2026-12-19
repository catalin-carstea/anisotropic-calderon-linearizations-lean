module

public import Proof.LocalCalderon.GlobalN4Response
import Proof.LocalCalderon.GlobalN3CapGlue
import Proof.LocalCalderon.GlobalG11Green
import Proof.LocalCalderon.GlobalG10

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Function Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

variable [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N]

variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
  {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N] in
/-- Test functions on the two caps paired by pullback under their identification. -/
structure N4SourcePair (V : Set M) (W : Set N) (θ : M → N) where
  F₁ : smoothScalars n M
  F₂ : smoothScalars n N
  supp₁ : tsupport (F₁ : M → ℂ) ⊆ V
  supp₂ : tsupport (F₂ : N → ℂ) ⊆ W
  agree : EqOn ((F₂ : N → ℂ) ∘ θ) (F₁ : M → ℂ) V

omit [ConnectedSpace M] [ConnectedSpace N] [MeasurableSpace M] [MeasurableSpace N]
  [BorelSpace M] [BorelSpace N] [T2Space M] [CompactSpace N] [IsManifold (𝓡∂ n) ∞ M] in
/-- Transport a compactly supported smooth source across the cap identification. -/
theorem n4_transfer_source {V : Set M} {W : Set N} (hW : IsOpen W)
    {θ : M → N} {ψ : N → M} (hθ : ContMDiffOn J J ∞ θ V) (hψ : ContMDiffOn J J ∞ ψ W)
    (hθW : MapsTo θ V W) (hInv : RightInvOn ψ θ W)
    {F : M → ℂ} (hF : ContMDiff J Cc ∞ F) (hFV : tsupport F ⊆ V) :
    ∃ H : N → ℂ, ContMDiff J Cc ∞ H ∧ tsupport H ⊆ W ∧ EqOn H (F ∘ ψ) W := by
  have hK : IsCompact (θ '' tsupport F) :=
    (isClosed_tsupport F).isCompact.image_of_continuousOn (hθ.continuousOn.mono hFV)
  obtain ⟨H, hH, hnear, hHW, hzero⟩ := N3.smooth_extension_near_compact hK
    hW (image_subset_iff.mpr (fun x hx => hθW (hFV hx))) (hF.comp_contMDiffOn hψ)
  refine ⟨H, hH, hHW, ?_⟩
  intro y hy
  by_cases hK : y ∈ θ '' tsupport F
  · exact (hnear.filter_mono (nhds_le_nhdsSet hK)).eq_of_nhds
  · have hn : ψ y ∉ tsupport F := fun h => hK ⟨ψ y, h, hInv hy⟩
    have hz : F (ψ y) = 0 := image_eq_zero_of_notMem_tsupport hn
    exact (hzero y hz).trans hz.symm

omit [ConnectedSpace M] [ConnectedSpace N] [BorelSpace M] [BorelSpace N] [T2Space M] [CompactSpace N] in
theorem n4_source_pair_left (S : PreEnlarged n g g' Γ Δ ι A A' q q')
    (F : supportedSmoothScalars n M S.c₁.E) :
    ∃ P : N4SourcePair (n := n) S.c₁.E S.c₂.E S.θ, P.F₁ = F.1 := by
  obtain ⟨Ω, _, hE, hθ, _, _, hψ, hInv, _, hCap⟩ := S.θ_nbhd
  have hEO : S.c₁.E ⊆ Ω := subset_closure.trans hE
  have hmap : MapsTo S.θ S.c₁.E S.c₂.E := fun x hx => hCap ▸ mem_image_of_mem _ hx
  have hInv' : RightInvOn S.θinv S.θ S.c₂.E := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hCap.symm ▸ hy
    rw [hInv (hEO hx)]
  obtain ⟨H, hH, hHW, he⟩ := n4_transfer_source S.c₂.isOpen_E (hθ.mono hEO)
    (hψ.mono (hCap ▸ image_mono hEO)) hmap hInv' F.1.2 F.2
  refine ⟨⟨F, ⟨H, hH⟩, F.2, hHW, ?_⟩, rfl⟩
  intro x hx
  change H (S.θ x) = (F.1 : M → ℂ) x
  exact (he (hmap hx)).trans (congrArg (F.1 : M → ℂ) (hInv (hEO hx)))

omit [ConnectedSpace M] [ConnectedSpace N] [BorelSpace M] [BorelSpace N] [T2Space N] [CompactSpace M] in
theorem n4_source_pair_right (S : PreEnlarged n g g' Γ Δ ι A A' q q')
    (F : supportedSmoothScalars n N S.c₂.E) :
    ∃ P : N4SourcePair (n := n) S.c₁.E S.c₂.E S.θ, P.F₂ = F.1 := by
  obtain ⟨Ω, _, hE, hθ, _, _, hψ, hInv, _, hCap⟩ := S.θ_nbhd
  have hEO : S.c₁.E ⊆ Ω := subset_closure.trans hE
  have hmap' : MapsTo S.θinv S.c₂.E S.c₁.E := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hCap.symm ▸ hy
    rw [hInv (hEO hx)]
    exact hx
  obtain ⟨H, hH, hHW, he⟩ := n4_transfer_source S.c₁.isOpen_E
    (hψ.mono (hCap ▸ image_mono hEO)) (hθ.mono hEO) hmap' (fun x hx => hInv (hEO hx)) F.1.2 F.2
  exact ⟨⟨⟨H, hH⟩, F, hHW, F.2, he.symm⟩, rfl⟩

omit [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [MeasurableSpace N] [BorelSpace N] in
theorem n4_response_separates_on_cap (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff J Cc ∞ q) (hinj : DirichletInjective g μ A q)
    {G : M × M → ℂ} (hG : IsGreen g μ A q G)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (hVi : V ⊆ (J).interior M) :
    N4Separates ((J).interior M) (fun F : supportedSmoothScalars n M V => (R F : M → ℂ)) := by
  obtain ⟨x, hx⟩ := hVne
  obtain ⟨U, hU, hxU, hUV, _⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) hV (singleton_subset_iff.mpr hx)
  have hs := n4_response_separates hn hμ hA hq hinj hG R hR hU
    ⟨x, hxU (mem_singleton x)⟩ (hUV.trans hVi)
  let injTest (F : supportedSmoothScalars n M U) : supportedSmoothScalars n M V :=
    ⟨F, F.2.trans (subset_closure.trans hUV)⟩
  constructor
  · intro p hp
    obtain ⟨F, hF⟩ := hs.1 p hp
    exact ⟨injTest F, hF⟩
  · intro p hp r hr hpr
    obtain ⟨F, hF⟩ := hs.2 p hp r hr hpr
    exact ⟨injTest F, hF⟩


section

variable {X T H : Type*}

theorem N4Separates.of_test_lift {V : Set X} {ev : T → X → ℂ} {ev' : H → X → ℂ}
    (h : N4Separates V ev) (hlift : ∀ t, ∃ f, ev' f = ev t) :
    N4Separates V ev' := by
  constructor
  · intro x hx
    obtain ⟨t, ht⟩ := h.1 x hx
    obtain ⟨f, hft⟩ := hlift t
    exact ⟨f, by simpa only [hft] using ht⟩
  · intro x hx y hy hxy
    obtain ⟨t, ht⟩ := h.2 x hx y hy hxy
    obtain ⟨f, hft⟩ := hlift t
    exact ⟨f, by simpa only [hft] using ht⟩

end

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [MeasurableSpace M] [MeasurableSpace N] [BorelSpace M] [BorelSpace N] in
variable (n M N) in
/-- A largest connected match exists, reconstructed from the paired forward
and transpose responses and glued by interior projective point separation. -/
theorem maximalMatch : exists_maximalMatchStmt n M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ ι A A' q q' S G₁ G₂ h₁ h₂ hcap
  have hdim : 2 ≤ n := by omega
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  have hq₁ : MemLp S.q₁ ⊤ S.μ₁ :=
    S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₂ : MemLp S.q₂ ⊤ S.μ₂ :=
    S.smooth.2.2.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha₁ : SmoothForm (-S.A₁) := fun p i => (S.smooth.1 p i).neg
  have ha₂ : SmoothForm (-S.A₂) := fun p i => (S.smooth.2.1 p i).neg
  have hinj₁ := (dirichlet_solvable n M S.vol₁ S.smooth.1 hq₁ S.inj₁).1
  have hinj₂ := (dirichlet_solvable n N S.vol₂ S.smooth.2.1 hq₂ S.inj₂).1
  obtain ⟨R₁, hR₁⟩ := exists_smoothDirichletResponse S.vol₁ S.smooth.1 S.smooth.2.2.1 S.inj₁
  obtain ⟨R₂, hR₂⟩ := exists_smoothDirichletResponse S.vol₂ S.smooth.2.1 S.smooth.2.2.2 S.inj₂
  obtain ⟨Q₁, hQ₁⟩ := exists_smoothDirichletResponse S.vol₁ ha₁ S.smooth.2.2.1 hinj₁
  obtain ⟨Q₂, hQ₂⟩ := exists_smoothDirichletResponse S.vol₂ ha₂ S.smooth.2.2.2 hinj₂
  obtain ⟨G₂T, hG₂T⟩ := G11.exists_isGreen hdim S.vol₂ ha₂ hq₂ hinj₂
  let T := N4SourcePair (n := n) S.c₁.E S.c₂.E S.θ
  let u₁ (F : T) : M → ℂ := R₁ F.F₁
  let u₂ (F : T) : N → ℂ := R₂ F.F₂
  let v₁ (F : T) : M → ℂ := Q₁ F.F₁
  let v₂ (F : T) : N → ℂ := Q₂ F.F₂
  have hLift₁ (F : supportedSmoothScalars n M S.c₁.E) :
      ∃ P : T, P.F₁ = F.1 := n4_source_pair_left S F
  have hLift₂ (F : supportedSmoothScalars n N S.c₂.E) :
      ∃ P : T, P.F₂ = F.1 := n4_source_pair_right S F
  have hSep₁ : N4Separates ((J).interior M) u₁ := by
    apply (n4_response_separates_on_cap hdim S.vol₁ S.smooth.1 S.smooth.2.2.1 S.inj₁ h₁ R₁ hR₁
      S.c₁.isOpen_E S.c₁.isConnected_E.nonempty S.c₁.E_interior).of_test_lift
    intro F
    obtain ⟨P, hP⟩ := hLift₁ F
    exact ⟨P, congrArg (fun f => (R₁ f : M → ℂ)) hP⟩
  have hSep₂ : N4Separates ((J).interior N) u₂ := by
    apply (n4_response_separates_on_cap hdim S.vol₂ S.smooth.2.1 S.smooth.2.2.2 S.inj₂ h₂ R₂ hR₂
      S.c₂.isOpen_E S.c₂.isConnected_E.nonempty S.c₂.E_interior).of_test_lift
    intro F
    obtain ⟨P, hP⟩ := hLift₂ F
    exact ⟨P, congrArg (fun f => (R₂ f : N → ℂ)) hP⟩
  have hSepT₂ : N4Separates ((J).interior N) v₂ := by
    apply (n4_response_separates_on_cap hdim S.vol₂ ha₂ S.smooth.2.2.2 hinj₂ hG₂T Q₂ hQ₂
      S.c₂.isOpen_E S.c₂.isConnected_E.nonempty S.c₂.E_interior).of_test_lift
    intro F
    obtain ⟨P, hP⟩ := hLift₂ F
    exact ⟨P, congrArg (fun f => (Q₂ f : N → ℂ)) hP⟩
  have hs₁ (F : T) : support (F.F₁ : M → ℂ) ⊆ S.c₁.E := (subset_tsupport _).trans F.supp₁
  have hs₂ (F : T) : support (F.F₂ : N → ℂ) ⊆ S.c₂.E := (subset_tsupport _).trans F.supp₂
  have hF₁ (F : T) : MemLp (F.F₁ : M → ℂ) 2 S.μ₁ :=
    F.F₁.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF₂ (F : T) : MemLp (F.F₂ : N → ℂ) 2 S.μ₂ :=
    F.F₂.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu (F : T) : EqOn (u₂ F ∘ S.θ) (u₁ F) S.c₁.E :=
    n4_cap_response_from_kernel S hcap (hs₁ F) (hs₂ F) F.agree
      (R₁ F.F₁).2.continuous (R₂ F.F₂).2.continuous
      (h₁.forward _ (hF₁ F) _ _ (hR₁ F.F₁)) (h₂.forward _ (hF₂ F) _ _ (hR₂ F.F₂))
  have hv (F : T) : EqOn (v₂ F ∘ S.θ) (v₁ F) S.c₁.E :=
    n4_cap_response_from_kernel S
      (K₁ := fun z => G₁ (z.2, z.1)) (K₂ := fun z => G₂ (z.2, z.1))
      (n4_cap_kernel_swap S hcap) (hs₁ F) (hs₂ F) F.agree
      (Q₁ F.F₁).2.continuous (Q₂ F.F₂).2.continuous
      (h₁.transpose _ (hF₁ F) _ _ (hQ₁ F.F₁)) (h₂.transpose _ (hF₂ F) _ _ (hQ₂ F.F₂))
  have huMatch (C : N4Candidate S) (x : M) (hx : x ∈ C.W) (F : T) :
      u₁ F x = C.a x * u₂ F (C.map x) :=
    n4_match_forward C F.F₁.2 F.F₂.2 (R₁ F.F₁).2 (R₂ F.F₂).2
      (hR₁ F.F₁) (hR₂ F.F₂) (hs₁ F) (hs₂ F) F.agree (hu F) hx
  have hvMatch (C : N4Candidate S) (x : M) (hx : x ∈ C.W) (F : T) :
      v₁ F x = C.b x * v₂ F (C.map x) :=
    n4_match_transpose C (Q₁ F.F₁).2 (Q₂ F.F₂).2
      (hQ₁ F.F₁) (hQ₂ F.F₂) (hs₁ F) (hs₂ F) F.agree (hv F) hx
  obtain ⟨hcompat, hinj⟩ := n4_candidates_compatible hSep₁ hSep₂ hSepT₂ huMatch hvMatch
  exact n4_maximal_of_compatible (n4_cap_candidate S) hcompat hinj n4_density_of_local

end LocalCalderon.Global
