module

public import Proof.LocalCalderon.GlobalN6ContactGeometry

public import Proof.LocalCalderon.GlobalN7BoundaryJets
import Proof.LocalCalderon.GlobalN6Frames
import Proof.LocalCalderon.GlobalN6Cross
import Proof.LocalCalderon.GlobalN6Kernels
import Proof.LocalCalderon.GlobalG11Adm
import Proof.LocalCalderon.PropGermC2
import Proof.LocalCalderon.GlobalN6Enlarge
import Proof.LocalCalderon.GlobalPatchG3Alg
import Proof.LocalCalderon.ENodeC6Glue
import Proof.LocalCalderon.ENodeC8Cone
import Proof.LocalCalderon.ENodeE3H2
import Proof.LocalCalderon.GlobalPatchG5Patch
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalN7DividedResponses
import Proof.LocalCalderon.GlobalN7MatchBoundary

public section

set_option linter.unusedVariables false

namespace LocalCalderon.Global

open Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M N : Type*}
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]

local notation "J" => 𝓡∂ n

variable (n M N) in
/-- The graph property for a match with the actual cap Green responses. -/
def n6_graphStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      G₁ z = G₂ (S.θ z.1, S.θ z.2))
    {W : Set M} {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S W Φ a b),
    InjOn Prod.fst (closure (n7Graph W Φ)) ∧
      ∀ z ∈ closure (n7Graph W Φ), z.1 ∈ (J).interior M → z.2 ∈ (J).interior N

variable (n M N) in
/-- The normalized local construction and enlargement at a specified interior graph limit. -/
def contact_balanced_at_graphStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      G₁ z = G₂ (S.θ z.1, S.θ z.2))
    {W : Set M} {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S W Φ a b)
    (d : CoordPatch n M) (center : E n) (r : ℝ) (z : E n) (hr : 0 < r) (hz : z ∈ d.U)
    (hpW : d.φ z ∉ W) (hdist : dist z center = r)
    (hball : _root_.Metric.closedBall center r ⊆ d.U)
    (hside : d.φ '' _root_.Metric.ball center r ⊆ W)
    (qstar : N) (hq : qstar ∈ (J).interior N)
    (hgraph : (d.φ z, qstar) ∈ closure (n7Graph W Φ))
    (hlim : Tendsto Φ (𝓝[W] (d.φ z)) (𝓝 qstar)),
    ∃ (c : CoordPatch n M) (I : Thm21.Interface n)
      (gg : Fin 2 → E n → Matrix (Fin n) (Fin n) ℝ) (om : Fin 2 → E n → ℂ)
      (bb : Fin 2 → E n → Fin n → ℂ) (Uf Vf : Fin 2 → Fin n → E n → ℂ)
      (G H : Thm21.P n → ℂ),
      I.U = c.U ∧ I.W ⊆ c.φ ⁻¹' W ∧
      (∀ j, SmoothElliptic I.U (gg j)) ∧ (∀ j, ContDiffOn ℝ ∞ (om j) I.U) ∧
      (∀ j, ∀ x ∈ I.U, ‖om j x‖ = 1) ∧ (∀ j, om j 0 = 1) ∧
      (∀ j i, ContDiffOn ℝ ∞ (fun x => bb j x i) I.U) ∧
      (∀ j, ∀ x ∈ I.U, ∑ i, Thm21.d1 (fun z => bb j z i) i x = 0) ∧
      (∀ x ∈ I.W, Thm21.Dbal (om 0) (gg 0) x = Thm21.Dbal (om 1) (gg 1) x ∧ bb 0 x = bb 1 x) ∧
      (∀ j l, ContDiffOn ℝ ∞ (Uf j l) I.U) ∧ (∀ j l, ContDiffOn ℝ ∞ (Vf j l) I.U) ∧
      (∀ j l, ∀ x ∈ I.U,
        (Thm21.balancedOp (Thm21.Dbal (om j) (gg j)) (bb j)).app (Uf j l) x = 0) ∧
      (∀ j l, ∀ x ∈ I.U,
        (Thm21.balancedOp (Thm21.Dbal (om j) (gg j)) (bb j)).appT (Vf j l) x = 0) ∧
      (∀ l, ∀ x ∈ I.W, Uf 0 l x = Uf 1 l x) ∧ (∀ l, ∀ x ∈ I.W, Vf 0 l x = Vf 1 l x) ∧
      (∀ j l, ∀ x ∈ I.U, (Uf j l x).re = x l) ∧
      (∀ j l, Uf j l 0 = 0 ∧ ∀ k, Thm21.d1 (Uf j l) k 0 = if l = k then 1 else 0) ∧
      (∀ j l, Vf j l 0 = 0 ∧ ∀ k, Thm21.d1 (Vf j l) k 0 = if l = k then 1 else 0) ∧
      Thm21.GreenKernel (Thm21.balancedOp (Thm21.Dbal (om 0) (gg 0)) (bb 0)) I.U G ∧
      Thm21.WeakMixed (Thm21.balancedOp (Thm21.Dbal (om 0) (gg 0)) (bb 0))
        (Thm21.balancedOp (Thm21.Dbal (om 1) (gg 1)) (bb 1))
        (fun φ => (Thm21.balancedOp (Thm21.Dbal (om 1) (gg 1)) (bb 1)).app φ -
          (Thm21.balancedOp (Thm21.Dbal (om 0) (gg 0)) (bb 0)).app φ) I.X G H ∧
      I.Vanishes H ∧
      (∃ C : ℝ, ∃ V ∈ 𝓝 (0 : E n), ∀ᵐ p ∂(volume.restrict (I.X ∩ V ×ˢ V)),
        ‖H p‖ ≤ C * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n)) ∧
      ((∃ V ∈ 𝓝 (0 : E n), ∀ x ∈ V,
          Thm21.Dbal (om 0) (gg 0) x = Thm21.Dbal (om 1) (gg 1) x ∧ bb 0 x = bb 1 x) →
        ∃ (W' : Set M) (Φ' : M → N) (a' b' : M → ℂ), MatchOn S W' Φ' a' b' ∧ ¬ W' ⊆ W)

/-- An interior frontier and the graph property reduce N6 to its local construction. -/
theorem contact_balanced_data_of_graph (hgraph : n6_graphStmt n M N)
    (hcontact : contact_balanced_at_graphStmt n M N) : contact_balanced_dataStmt n M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ ι A A' q q' S G₁ G₂ h₁ h₂ hcap W Φ a b hm hne
  obtain ⟨p, hpcl, hp, hpW⟩ := n6_exists_interior_frontier hm.isOpen hm.isConnected.nonempty hm.sub hne
  obtain ⟨d, hd, -, -⟩ := GP.exists_patch hp isOpen_univ (mem_univ p)
  obtain ⟨center, r, z, hr, hz, hzW, hzcl, hdist, hball, hside⟩ :=
    n6_touching_in_patch d hm.isOpen (hd.symm ▸ hpcl) (hd.symm ▸ hpW)
  have hpim : d.φ z ∈ Prod.fst '' closure (n7Graph W Φ) := by
    rw [n6_graph_fst_image]
    exact hzcl
  obtain ⟨⟨p', qstar⟩, hzg, hp'⟩ := hpim
  change p' = d.φ z at hp'
  subst p'
  obtain ⟨hinj, htype⟩ := hgraph hn S h₁ h₂ hcap hm
  have hzi := d.image_interior (mem_image_of_mem d.φ hz)
  exact hcontact hn S h₁ h₂ hcap hm d center r z hr hz hzW hdist hball hside
    qstar (htype _ hzg hzi) hzg (n6_tendsto_of_graph hzg hinj)

/-- Mixed jets for the divided responses supply the graph premise used in continuation. -/
theorem n6_graph_of_mixed_jets
    (hjets :
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      G₁ z = G₂ (S.θ z.1, S.θ z.2))
    {W : Set M} {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S W Φ a b),
    ∃ D : N7MatchedResponses (⟨W, Φ, a, b, hm⟩ : N4Candidate S),
      N7MixedJets (n := n) (fun f => (D.u₁ f : M → ℂ)) ∧
      N7MixedJets (n := n) (fun f => (D.u₂ f : N → ℂ)) ∧
      N7MixedJets (n := n) (fun f => (D.v₁ f : M → ℂ)) ∧
      N7MixedJets (n := n) (fun f => (D.v₂ f : N → ℂ))) :
    n6_graphStmt n M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ ι A A' q q' S G₁ G₂ h₁ h₂ hcap W Φ a b hm
  obtain ⟨D, hu₁, hu₂, hv₁, hv₂⟩ := hjets hn S h₁ h₂ hcap hm
  have hScaled (x : M) (hx : x ∈ W) (f : N7MatchedTest S) :
      (D.u₁ f : M → ℂ) x = (a x * (D.t₂ (Φ x) : ℂ) / (D.t₁ x : ℂ)) *
        (D.u₂ f : N → ℂ) (Φ x) := by
    have ht₁ := Complex.ofReal_ne_zero.mpr (D.t₁_positive x (hm.sub hx)).ne'
    rw [div_mul_eq_mul_div, eq_div_iff ht₁, mul_comm ((D.u₁ f : M → ℂ) x), D.forward f x hx]
    change a x * (_ * _) = (a x * _) * _
    rw [mul_assoc]
  refine ⟨(n7_closedGraph_injective (fun f => (D.u₁ f).2.continuous)
    (fun f => (D.u₂ f).2.continuous) hu₁.separates hu₂.separates hScaled).1, ?_⟩
  intro z hz hp
  have h2 : 2 ≤ n := Nat.le_trans (by decide) hn
  exact ((n7_levels_of_mixed_jets D h2 hu₁ hu₂ hv₁ hv₂ hz).some.interior_iff hz).mp hp

/-- The exact mixed evaluation theorem gives the interior graph property
for every partial match. -/
theorem n6_graph : n6_graphStmt n M N := by
  apply n6_graph_of_mixed_jets
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ ι A A' q q' S G₁ G₂ h₁ h₂ hcap W Φ a b hm
  have hdim : 2 ≤ n := by omega
  let C : N4Candidate S := ⟨W, Φ, a, b, hm⟩
  obtain ⟨D⟩ := n7_exists_matched_responses C h₁ h₂ hcap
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
  have jetLeft (A : Form n M) (hA : SmoothForm A) (hinj : DirichletInjective S.g₁ S.μ₁ A S.q₁)
      (u : N7MatchedTest S → smoothScalars n M)
      (h : ∃ R : smoothScalars n M →ₗ[ℂ] smoothScalars n M,
        (∀ F, WeakDirichlet S.g₁ S.μ₁ A S.q₁ (R F : M → ℂ) (dform (R F : M → ℂ)) F) ∧
        ∀ f x, (R f.F₁ : M → ℂ) x = (D.t₁ x : ℂ) * (u f : M → ℂ) x) :
      N7MixedJets (n := n) (fun F => (u F : M → ℂ)) := by
    obtain ⟨R, hR, he⟩ := h
    obtain ⟨I, hI, _⟩ := n7_exists_divided_response_family S.vol₁ hA S.smooth.2.2.1 R hR
      D.t₁_smooth D.t₁_zero D.t₁_positive D.t₁_simple
    have hJ := mixedDividedResponseJets (n := n) (M := M) hdim S.vol₁ hA S.smooth.2.2.1 hinj S.c₁.isOpen_E S.c₁.isConnected_E.nonempty
      S.c₁.E_interior R hR D.t₁ D.t₁_smooth D.t₁_zero D.t₁_positive D.t₁_simple I hI
    intro s val dval
    obtain ⟨F, hF⟩ := hJ s val dval
    obtain ⟨f, hf⟩ := n4_source_pair_left S F
    have heq : (u f : M → ℂ) = I F := n7_unique_divided D.t₁_positive (u f).2.continuous
      (I F).2.continuous (fun x => (he f x).symm.trans (hf ▸ hI F x))
    refine ⟨f, ?_⟩
    simpa only [heq] using hF
  have jetRight (A : Form n N) (hA : SmoothForm A) (hinj : DirichletInjective S.g₂ S.μ₂ A S.q₂)
      (u : N7MatchedTest S → smoothScalars n N)
      (h : ∃ R : smoothScalars n N →ₗ[ℂ] smoothScalars n N,
        (∀ F, WeakDirichlet S.g₂ S.μ₂ A S.q₂ (R F : N → ℂ) (dform (R F : N → ℂ)) F) ∧
        ∀ f x, (R f.F₂ : N → ℂ) x = (D.t₂ x : ℂ) * (u f : N → ℂ) x) :
      N7MixedJets (n := n) (fun F => (u F : N → ℂ)) := by
    obtain ⟨R, hR, he⟩ := h
    obtain ⟨I, hI, _⟩ := n7_exists_divided_response_family S.vol₂ hA S.smooth.2.2.2 R hR
      D.t₂_smooth D.t₂_zero D.t₂_positive D.t₂_simple
    have hJ := mixedDividedResponseJets (n := n) (M := N) hdim S.vol₂ hA S.smooth.2.2.2 hinj S.c₂.isOpen_E S.c₂.isConnected_E.nonempty
      S.c₂.E_interior R hR D.t₂ D.t₂_smooth D.t₂_zero D.t₂_positive D.t₂_simple I hI
    intro s val dval
    obtain ⟨F, hF⟩ := hJ s val dval
    obtain ⟨f, hf⟩ := n4_source_pair_right S F
    have heq : (u f : N → ℂ) = I F := n7_unique_divided D.t₂_positive (u f).2.continuous
      (I F).2.continuous (fun x => (he f x).symm.trans (hf ▸ hI F x))
    refine ⟨f, ?_⟩
    simpa only [heq] using hF
  exact ⟨D, jetLeft S.A₁ S.smooth.1 S.inj₁ D.u₁ D.forward₁,
    jetRight S.A₂ S.smooth.2.1 S.inj₂ D.u₂ D.forward₂,
    jetLeft (-S.A₁) ha₁ hinj₁ D.v₁ D.transpose₁,
    jetRight (-S.A₂) ha₂ hinj₂ D.v₂ D.transpose₂⟩

section LocalEquations

open _root_.LocalCalderon.Thm21

variable [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem n6_patch_appT_eq_negative {g : Metric n M} {A : Form n M}
    (hA : SmoothForm A) {q : M → ℂ} (c : CoordPatch n M) {u : E n → ℂ}
    (hu : ContDiffOn ℝ ∞ u c.U) {x : E n} (hx : x ∈ c.U) :
    (patchOp c g A q).appT u x = (patchOp c g (-A) q).app u x := by
  obtain ⟨v, hv, he⟩ := n4_exists_smooth_germ hu hx
  have hAn : SmoothForm (-A) := fun p i => (hA p i).neg
  have hAl : (fun y i => -pullForm A c.φ y i) = pullForm (-A) c.φ := by
    funext y i
    simp [pullForm]
  have hvE : (patchOp c g A q).appT v x = (patchOp c g (-A) q).app v x := by
    unfold patchOp
    rw [GP.appT_magOp c.U.isOpen (pullMetric_smoothElliptic g c)
      (fun i => GP.pullForm_contDiffOn c hA i) _ hv hx, hAl]
  calc
    _ = (patchOp c g A q).appT v x := C6.appT_congr _ he.symm
    _ = _ := hvE
    _ = _ := n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl he

private theorem n6_forward_zero_of_source {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff J Cc ∞ q) (c : CoordPatch n M) {u F : smoothScalars n M}
    (hu : WeakDirichlet g μ A q u (dform (u : M → ℂ)) F)
    (hF : Disjoint (c.φ '' c.U) (tsupport (F : M → ℂ))) :
    ∀ x ∈ c.U, (patchOp c g A q).app (u ∘ c.φ) x = 0 := by
  intro x hx
  have he := n4_strong_response_patch hμ hA hq u.2 F.2 hu c hx
  change (patchOp c g A q).app (u ∘ c.φ) x = _ at he
  rw [he]
  change (Jg (pullMetric g c.φ) x : ℂ) * (F : M → ℂ) (c.φ x) = 0
  rw [image_eq_zero_of_notMem_tsupport (f := (F : M → ℂ))
    (fun h => Set.disjoint_left.mp hF (mem_image_of_mem _ hx) h), mul_zero]

private theorem n6_transpose_zero_of_source {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff J Cc ∞ q) (c : CoordPatch n M) {u F : smoothScalars n M}
    (hu : WeakDirichlet g μ (-A) q u (dform (u : M → ℂ)) F)
    (hF : Disjoint (c.φ '' c.U) (tsupport (F : M → ℂ))) :
    ∀ x ∈ c.U, (patchOp c g A q).appT (u ∘ c.φ) x = 0 := by
  intro x hx
  rw [n6_patch_appT_eq_negative hA c (u.2.comp_contMDiffOn c.smooth).contDiffOn hx]
  exact n6_forward_zero_of_source hμ (fun p i => (hA p i).neg) hq c hu hF x hx

private theorem n6_reference_forward_zero {U : Opens (E n)} {L B : Op n}
    {k l u : E n → ℂ} (hk : ContDiff ℝ ∞ k) (hu : ContDiffOn ℝ ∞ u U)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (he : ∀ x ∈ U, L.app u x = 0)
    (hB : ∀ x ∈ U, let R := n6ReferenceOp L k l
      R.a x = B.a x ∧ R.b x = B.b x ∧ R.c x = B.c x) :
    ∀ x ∈ U, B.app (fun y => u y / k y) x = 0 := by
  intro x hx
  let R := n6ReferenceOp L k l
  let w := fun y => u y / k y
  have hw : ContDiffOn ℝ ∞ w U := by
    simp only [w, div_eq_mul_inv]
    exact hu.mul (hk.contDiffOn.inv hk₀)
  have hew : (fun y => k y * w y) =ᶠ[𝓝 x] u := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    change k y * (u y / k y) = u y
    field_simp [hk₀ y hy]
  have hb : B.app w x = R.app w x := by
    have hx' := hB x hx
    change R.a x = B.a x ∧ R.b x = B.b x ∧ R.c x = B.c x at hx'
    unfold Op.app Op.jet
    rw [hx'.1, hx'.2.1, hx'.2.2]
  change B.app w x = 0
  rw [hb, n6_reference_app _ (hk.contDiffAt.of_le (by simp))
    ((hw.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp))]
  have hsame := Geom.e3_app_congr L hew
  rw [hsame, he x hx, mul_zero]

private theorem n6_reference_transpose_zero {U : Opens (E n)} {L B : Op n}
    {k l v : E n → ℂ} (hL : L.Admissible U) (hLc : ContDiffOn ℝ ∞ L.c U)
    (hk : ContDiff ℝ ∞ k) (hl : ContDiff ℝ ∞ l) (hv : ContDiffOn ℝ ∞ v U)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) (hl₀ : ∀ x ∈ U, l x ≠ 0)
    (he : ∀ x ∈ U, L.appT v x = 0)
    (hB : ∀ x ∈ U, let R := n6ReferenceOp L k l
      R.a x = B.a x ∧ R.b x = B.b x ∧ R.c x = B.c x) :
    ∀ x ∈ U, B.appT (fun y => v y / l y) x = 0 := by
  intro x hx
  let R := n6ReferenceOp L k l
  let w := fun y => v y / l y
  have hw : ContDiffOn ℝ ∞ w U := by
    simp only [w, div_eq_mul_inv]
    exact hv.mul (hl.contDiffOn.inv hl₀)
  have hew : (fun y => l y * w y) =ᶠ[𝓝 x] v := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    change l y * (v y / l y) = v y
    field_simp [hl₀ y hy]
  have hcoeff : ∀ᶠ y in 𝓝 x, R.a y = B.a y ∧ R.b y = B.b y ∧ R.c y = B.c y := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy using hB y hy
  have hb : R.appT w x = B.appT w x :=
    LocalCalderon.Global.Thm21.appT_congr_eventually
      (fun i j => hcoeff.mono fun _ h => congrFun (congrFun h.1 i) j)
      (fun i => hcoeff.mono fun _ h => congrFun h.2.1 i) (hB x hx).2.2
  change B.appT w x = 0
  rw [← hb, n6_reference_appT hL hLc hk hl.contDiffOn hk₀ hl₀ hw x hx,
    C6.appT_congr _ hew, he x hx, mul_zero]

private theorem n6_extend_nonzero_germ {U : Opens (E n)} {u : E n → ℂ}
    (hu : ContDiffOn ℝ ∞ u U) (h0 : (0 : E n) ∈ U) (hu0 : u 0 ≠ 0) :
    ∃ k : E n → ℂ, ContDiff ℝ ∞ k ∧ ∀ᶠ x in 𝓝 0, k x = u x ∧ k x ≠ 0 := by
  obtain ⟨k, hk, he⟩ := n4_exists_smooth_germ hu h0
  have hk0 : k 0 ≠ 0 := he.eq_of_nhds.trans_ne hu0
  refine ⟨k, hk, ?_⟩
  have hne : ∀ᶠ x in 𝓝 0, k x ≠ 0 :=
    hk.continuous.continuousAt.eventually_ne hk0
  filter_upwards [he, hne] with x hx hx' using ⟨hx, hx'⟩

private theorem n6_quotient_smooth {U : Opens (E n)} {u k : E n → ℂ}
    (hu : ContDiffOn ℝ ∞ u U) (hk : ContDiffOn ℝ ∞ k U)
    (hk₀ : ∀ x ∈ U, k x ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => u x / k x) U := by
  simp only [div_eq_mul_inv]
  exact hu.mul (hk.inv hk₀)

private theorem n6_mfderiv_eq_preferred {u : M → ℂ} (hu : ContMDiff J Cc ∞ u) (p : M) :
    mfderiv J Cc u p =
      fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) (extChartAt J p p) := by
  rw [mfderiv, if_pos (hu.mdifferentiableAt (by simp))]
  simp [writtenInExtChartAt, tangentSpaceCastModel]
  ext x
  rfl

private theorem n6_source_frame_jet (c : CoordPatch n M)
    {u v : M → ℂ} (hu : ContMDiff J Cc ∞ u) (hv : ContMDiff J Cc ∞ v)
    {k l : E n → ℂ} (hk : ContDiff ℝ ∞ k) (hl : ContDiff ℝ ∞ l)
    (hk0 : k 0 = 1) (hl0 : l 0 = 1)
    (hu0 : u (c.φ 0) = 0) (hv0 : v (c.φ 0) = 0) (i : Fin n)
    (hjet : ∀ j, pd (c.φ 0) u j (extChartAt J (c.φ 0) (c.φ 0)) = (if i = j then 1 else 0) ∧
      pd (c.φ 0) v j (extChartAt J (c.φ 0) (c.φ 0)) = (if i = j then 1 else 0))
    (hre : ∀ x ∈ c.U, (u (c.φ x) / k x).re = x i) :
    ∀ j, d1 (fun x => u (c.φ x) / k x) j 0 = (if i = j then 1 else 0) ∧
      d1 (fun x => v (c.φ x) / l x) j 0 = (if i = j then 1 else 0) := by
  let p := c.φ 0
  let D : E n →L[ℝ] ℂ := mfderiv J Cc u p
  let E' : E n →L[ℝ] ℂ := mfderiv J Cc v p
  let C : E n →L[ℝ] E n := mfderiv (𝓘(ℝ, E n)) J c.φ 0
  have hD (j : Fin n) : D (axis j) = (if i = j then 1 else 0) := by
    rw [show D = mfderiv J Cc u p from rfl, n6_mfderiv_eq_preferred hu p]
    exact (hjet j).1
  have hE (j : Fin n) : E' (axis j) = (if i = j then 1 else 0) := by
    rw [show E' = mfderiv J Cc v p from rfl, n6_mfderiv_eq_preferred hv p]
    exact (hjet j).2
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have he (j : Fin n) : e j = axis j := by
    simp [e, axis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hDE : D = E' := by
    have hh : D.toLinearMap = E'.toLinearMap := e.ext fun j => by
      change D (e j) = E' (e j)
      rw [he, hD, hE]
    ext x
    exact LinearMap.congr_fun hh x
  have him : Complex.imCLM.comp D = 0 := by
    have hh : (Complex.imCLM.comp D).toLinearMap = (0 : E n →L[ℝ] ℝ).toLinearMap :=
      e.ext fun j => by
        change (D (e j)).im = 0
        rw [he, hD]
        split <;> simp
    ext x
    exact LinearMap.congr_fun hh x
  have hC := (c.smooth.contMDiffAt (c.U.isOpen.mem_nhds c.zero_mem)).mdifferentiableAt (by simp)
  have huc : fderiv ℝ (u ∘ c.φ) 0 = D.comp C := by
    have h := mfderiv_comp (0 : E n) (hu.mdifferentiableAt (by simp) (x := p)) hC
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hvc : fderiv ℝ (v ∘ c.φ) 0 = E'.comp C := by
    have h := mfderiv_comp (0 : E n) (hv.mdifferentiableAt (by simp) (x := p)) hC
    rw [mfderiv_eq_fderiv] at h
    exact h
  have quotient (w : E n → ℂ) (hw : DifferentiableAt ℝ w 0)
      (hw0 : w 0 = 0) (r : E n → ℂ) (hr : ContDiff ℝ ∞ r) (hr0 : r 0 = 1) :
      fderiv ℝ (fun x => w x / r x) 0 = fderiv ℝ w 0 := by
    have hr' : DifferentiableAt ℝ (fun x => (r x)⁻¹) 0 :=
      (hr.differentiable (by simp) 0).inv (by rw [hr0]; exact one_ne_zero)
    have h := (hw.hasFDerivAt.mul hr'.hasFDerivAt).fderiv
    change fderiv ℝ (fun x => w x / r x) 0 = _
    simp only [div_eq_mul_inv]
    change fderiv ℝ (w * fun x => (r x)⁻¹) 0 = _
    rw [h, hw0, hr0, inv_one]
    ext y
    change (0 : ℂ) * _ + (1 : ℂ) * _ = _
    simp
  have hU := ((hu.comp_contMDiffOn c.smooth).contDiffOn.contDiffAt
    (c.U.isOpen.mem_nhds c.zero_mem)).differentiableAt (by simp)
  have hV := ((hv.comp_contMDiffOn c.smooth).contDiffOn.contDiffAt
    (c.U.isOpen.mem_nhds c.zero_mem)).differentiableAt (by simp)
  have hqU : fderiv ℝ (fun x => u (c.φ x) / k x) 0 = _ := quotient _ hU hu0 k hk hk0
  have hqV : fderiv ℝ (fun x => v (c.φ x) / l x) 0 = _ := quotient _ hV hv0 l hl hl0
  intro j
  have hr : (d1 (fun x => u (c.φ x) / k x) j 0).re = if i = j then 1 else 0 := by
    have hger : (fun x => (u (c.φ x) / k x).re) =ᶠ[𝓝 (0 : E n)] (EuclideanSpace.proj i : E n → ℝ) := by
      filter_upwards [c.U.isOpen.mem_nhds c.zero_mem] with x hx using hre x hx
    have hd : DifferentiableAt ℝ (fun x => u (c.φ x) / k x) 0 := by
      simp only [div_eq_mul_inv]
      exact hU.mul ((hk.differentiable (by simp) 0).inv (by rw [hk0]; exact one_ne_zero))
    have hj := DFunLike.congr_fun (hger.fderiv_eq (𝕜 := ℝ)) (axis j)
    change fderiv ℝ (Complex.reCLM ∘ fun x => u (c.φ x) / k x) 0 (axis j) = _ at hj
    rw [fderiv_comp _ Complex.reCLM.differentiableAt hd, Complex.reCLM.fderiv,
      (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv] at hj
    simpa [d1, axis, PiLp.single_apply, eq_comm] using hj
  have hw : d1 (fun x => u (c.φ x) / k x) j 0 = (if i = j then 1 else 0) := by
    apply Complex.ext
    · rw [hr]
      split <;> simp
    · have hh := DFunLike.congr_fun him (C (axis j))
      change (D (C (axis j))).im = 0 at hh
      unfold d1
      rw [hqU, huc]
      change (D (C (axis j))).im = _
      rw [hh]
      split <;> simp
  refine ⟨hw, ?_⟩
  rw [← hw]
  unfold d1
  rw [hqU, hqV, huc, hvc, hDE]

private theorem n6_d1_eq_at_contact (I : Interface n) {u v : E n → ℂ}
    (hu : ContDiffOn ℝ ∞ u I.U) (hv : ContDiffOn ℝ ∞ v I.U) (he : EqOn u v I.W)
    (j : Fin n) : d1 u j 0 = d1 v j 0 := by
  have hzero : (0 : E n) ∈ closure I.W := (Geom.C8.zero_mem_frontier_W I).1
  haveI : NeBot (𝓝[I.W] (0 : E n)) := mem_closure_iff_nhdsWithin_neBot.mp hzero
  have hwU : I.W ⊆ I.U := fun _ hx => hx.1
  have huc := (hu.fderiv_of_isOpen I.U.isOpen (by simp) : ContDiffOn ℝ ∞ _ _).continuousOn
  have hvc := (hv.fderiv_of_isOpen I.U.isOpen (by simp) : ContDiffOn ℝ ∞ _ _).continuousOn
  have hU : Tendsto (d1 u j) (𝓝[I.W] 0) (𝓝 (d1 u j 0)) :=
    (((ContinuousLinearMap.apply ℝ ℂ (axis j)).continuous.continuousAt).comp_continuousWithinAt
      (huc 0 I.zero_mem)).mono hwU
  have hV : Tendsto (d1 v j) (𝓝[I.W] 0) (𝓝 (d1 v j 0)) :=
    (((ContinuousLinearMap.apply ℝ ℂ (axis j)).continuous.continuousAt).comp_continuousWithinAt
      (hvc 0 I.zero_mem)).mono hwU
  refine tendsto_nhds_unique (hU.congr' ?_) hV
  filter_upwards [self_mem_nhdsWithin] with x hx
  apply LocalCalderon.Global.Thm21.d1_congr_eventually
  filter_upwards [(Geom.C8.W_isOpen I).mem_nhds hx] with y hy using he hy

private theorem n6_balanced_agreement {U : Opens (E n)} {Z : Set (E n)}
    (hZ : IsOpen Z) (hZU : Z ⊆ U) {R₁ R₂ B₁ B₂ : Op n}
    (h₁ : ∀ x ∈ U, R₁.a x = B₁.a x ∧ R₁.b x = B₁.b x ∧ R₁.c x = B₁.c x)
    (h₂ : ∀ x ∈ U, R₂.a x = B₂.a x ∧ R₂.b x = B₂.b x ∧ R₂.c x = B₂.c x)
    (he : ∀ x ∈ Z, R₁.a x = R₂.a x ∧ R₁.b x = R₂.b x ∧ R₁.c x = R₂.c x) :
    ∀ x ∈ Z, (B₁.a x = B₂.a x ∧ n6Drift R₁ x = n6Drift R₂ x) ∧
      B₁.a x = B₂.a x ∧ B₁.b x = B₂.b x ∧ B₁.c x = B₂.c x := by
  intro x hx
  have ha := (h₁ x (hZU hx)).1.symm.trans ((he x hx).1.trans (h₂ x (hZU hx)).1)
  have hb := (h₁ x (hZU hx)).2.1.symm.trans ((he x hx).2.1.trans (h₂ x (hZU hx)).2.1)
  have hc := (h₁ x (hZU hx)).2.2.symm.trans ((he x hx).2.2.trans (h₂ x (hZU hx)).2.2)
  refine ⟨⟨ha, ?_⟩, ha, hb, hc⟩
  funext i
  have hD (j : Fin n) : d1 (fun y => R₁.a y j i) j x = d1 (fun y => R₂.a y j i) j x := by
    apply LocalCalderon.Global.Thm21.d1_congr_eventually
    filter_upwards [hZ.mem_nhds hx] with y hy
    rw [(he y hy).1]
  unfold n6Drift
  rw [(he x hx).2.1, Finset.sum_congr rfl fun j _ => hD j]

end LocalEquations

section ContactAtPoint

open _root_.LocalCalderon.Thm21

variable [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [MeasurableSpace N] [BorelSpace N]
variable {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    {S : PreEnlarged n g g' Γ Δ ι A A' q q'}
    {W : Set M} {Φ : M → N} {a b : M → ℂ}

private theorem n6_reference_agreement_on_side (hm : MatchOn S W Φ a b)
    (c : CoordPatch n M) (d : CoordPatch n N) {Z : Set (E n)}
    (hZ : IsOpen Z) (hZc : Z ⊆ c.U) (hZd : Z ⊆ d.U)
    (hW : Z ⊆ c.φ ⁻¹' W) (hΦ : EqOn (Φ ∘ c.φ) d.φ Z)
    {k₁ l₁ k₂ l₂ : E n → ℂ} (hk₁ : ContDiff ℝ ∞ k₁) (hk₂ : ContDiff ℝ ∞ k₂)
    (hk : ∀ x ∈ Z, k₁ x = a (c.φ x) * k₂ x)
    (hl : ∀ x ∈ Z, l₁ x = b (c.φ x) * l₂ x) :
    ∀ x ∈ Z,
      let R₁ := n6ReferenceOp (patchOp c S.g₁ S.A₁ S.q₁) k₁ l₁
      let R₂ := n6ReferenceOp (patchOp d S.g₂ S.A₂ S.q₂) k₂ l₂
      R₁.a x = R₂.a x ∧ R₁.b x = R₂.b x ∧ R₁.c x = R₂.c x := by
  intro x hx
  refine n6_reference_agrees_of_gauge (a := a ∘ c.φ) hk₁ hk₂
    (GP.pullMetric_posDef S.g₁ c (hZc hx)) (GP.pullMetric_posDef S.g₂ d (hZd hx)) ?_ (hl x hx) ?_
  · filter_upwards [hZ.mem_nhds hx] with y hy using hk y hy
  intro u hu
  have hgauge := n6_density_at_of_eqOn hm.isOpen hm.smooth.1 hm.density
    (fun _ _ => ⟨rfl, rfl, rfl⟩) c u hu (hZc hx) (hW hx)
  have hm' : Φ ∘ c.φ =ᶠ[𝓝 x] d.φ := by
    filter_upwards [hZ.mem_nhds hx] with y hy using hΦ hy
  rw [n4_magOp_app_congr (n4_pullMetric_congr hm' S.g₂)
    (n4_pullForm_congr hm' S.A₂) (hm'.fun_comp S.q₂) EventuallyEq.rfl] at hgauge
  exact hgauge

private theorem n6_reference_kernels_agree_on_side (hm : MatchOn S W Φ a b)
    {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (he : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (W ×ˢ W),
      G₁ z = a z.1 * b z.2 * G₂ (Φ z.1, Φ z.2))
    (c : CoordPatch n M) (d : CoordPatch n N) {Z : Set (E n)}
    (hZ : IsOpen Z) (hZc : Z ⊆ c.U) (hW : Z ⊆ c.φ ⁻¹' W)
    (hΦ : EqOn (Φ ∘ c.φ) d.φ Z)
    {k₁ l₁ k₂ l₂ : E n → ℂ}
    (hk : ∀ x ∈ Z, k₁ x = a (c.φ x) * k₂ x)
    (hl : ∀ x ∈ Z, l₁ x = b (c.φ x) * l₂ x)
    (hk₂ : ∀ x ∈ Z, k₂ x ≠ 0) (hl₂ : ∀ x ∈ Z, l₂ x ≠ 0) :
    n6ReferenceKernel (patchKernel c G₁) k₁ l₁
      =ᵐ[volume.restrict ((Z ×ˢ Z) ∩ offDiag)] n6ReferenceKernel (patchKernel d G₂) k₂ l₂ := by
  letI : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  letI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  have hi : c.φ '' Z ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    exact hW hx
  have hr := (n6_rect_ae_iff_open_domain S.vol₁ c c hZ hZ hZc hZc).mp
    (ae_mono (Measure.restrict_mono (prod_mono hi hi) le_rfl) he)
  apply ae_mono (Measure.restrict_mono inter_subset_left le_rfl)
  filter_upwards [hr, ae_restrict_mem (hZ.prod hZ).measurableSet] with p hp hz
  have hΦ₁ : Φ (c.φ p.1) = d.φ p.1 := hΦ hz.1
  have hΦ₂ : Φ (c.φ p.2) = d.φ p.2 := hΦ hz.2
  change G₁ (c.φ p.1, c.φ p.2) =
    a (c.φ p.1) * b (c.φ p.2) * G₂ (Φ (c.φ p.1), Φ (c.φ p.2)) at hp
  simp only [n6ReferenceKernel, patchKernel]
  rw [hp, hΦ₁, hΦ₂, hk p.1 hz.1, hl p.2 hz.2]
  have h₁ := (hm.pos _ (hW hz.1)).1
  have h₂ := (hm.pos _ (hW hz.2)).2.1
  field_simp [h₁, h₂, hk₂ _ hz.1, hl₂ _ hz.2]

end ContactAtPoint

open _root_.LocalCalderon.Thm21

set_option maxHeartbeats 2000000 in
/-- Local contact data use the actual cap responses and the two actual Green kernels. -/
theorem contact_balanced_at_graph : contact_balanced_at_graphStmt n M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ ι A A' q q' S G₁ G₂ h₁ h₂ hcap W Φ a b hm
    d₀ center r z hr hz hpW hdist _hball hside qstar hq hgraph hlim
  let C : N4Candidate S := ⟨W, Φ, a, b, hm⟩
  obtain ⟨D⟩ := n7_exists_matched_responses C h₁ h₂ hcap
  have hp : d₀.φ z ∈ closure W := by
    rw [← n6_graph_fst_image (Φ := Φ)]
    exact ⟨(d₀.φ z, qstar), hgraph, rfl⟩
  obtain ⟨V, c₀, d₁, I₀, f₀, h₀, f, h, hV, hVne, hVE,
    hc₀, hd₁, hcU, hdU, hcO, hdO, hIW, hchart, hf₀V, hh₀V, hhV,
    hf₀p, hh₀p, hf₀q, hh₀q, hj, hre⟩ :=
    n6_actual_contact_charts D hn h₁ h₂ d₀ hr hz hdist hpW hside hq hp hlim
  change c₀.φ 0 = d₀.φ z at hc₀
  change d₁.φ 0 = qstar at hd₁
  have smooth₁ (F : M → ℂ) (hF : ContMDiff J (𝓘(ℝ, ℂ)) ∞ F) :
      ContDiffOn ℝ ∞ (F ∘ c₀.φ) I₀.U := hcU ▸ (hF.comp_contMDiffOn c₀.smooth).contDiffOn
  have smooth₂ (F : N → ℂ) (hF : ContMDiff J (𝓘(ℝ, ℂ)) ∞ F) :
      ContDiffOn ℝ ∞ (F ∘ d₁.φ) I₀.U := hdU ▸ (hF.comp_contMDiffOn d₁.smooth).contDiffOn
  obtain ⟨k₁, hk₁, ek₁⟩ := n6_extend_nonzero_germ (smooth₁ _ (n6u₁_smooth D f₀)) I₀.zero_mem
    (by change n6u₁ D f₀ (c₀.φ 0) ≠ 0; rw [hc₀, hf₀p]; exact one_ne_zero)
  obtain ⟨l₁, hl₁, el₁⟩ := n6_extend_nonzero_germ (smooth₁ _ (n6v₁_smooth D h₀)) I₀.zero_mem
    (by change n6v₁ D h₀ (c₀.φ 0) ≠ 0; rw [hc₀, hh₀p]; exact one_ne_zero)
  obtain ⟨k₂, hk₂, ek₂⟩ := n6_extend_nonzero_germ (smooth₂ _ (n6u₂_smooth D f₀)) I₀.zero_mem
    (by change n6u₂ D f₀ (d₁.φ 0) ≠ 0; rwa [hd₁])
  obtain ⟨l₂, hl₂, el₂⟩ := n6_extend_nonzero_germ (smooth₂ _ (n6v₂_smooth D h₀)) I₀.zero_mem
    (by change n6v₂ D h₀ (d₁.φ 0) ≠ 0; rwa [hd₁])
  have hnear : ∀ᶠ x in 𝓝 (0 : E n), x ∈ I₀.U ∧
      (k₁ x = n6u₁ D f₀ (c₀.φ x) ∧ k₁ x ≠ 0) ∧ (l₁ x = n6v₁ D h₀ (c₀.φ x) ∧ l₁ x ≠ 0) ∧
      (k₂ x = n6u₂ D f₀ (d₁.φ x) ∧ k₂ x ≠ 0) ∧ (l₂ x = n6v₂ D h₀ (d₁.φ x) ∧ l₂ x ≠ 0) := by
    filter_upwards [I₀.U.isOpen.mem_nhds I₀.zero_mem, ek₁, el₁, ek₂, el₂] with x hx h1 h2 h3 h4
    exact ⟨hx, h1, h2, h3, h4⟩
  obtain ⟨δ, hδ, hs⟩ := _root_.Metric.mem_nhds_iff.mp hnear
  let U : Opens (E n) := ⟨_root_.Metric.ball 0 δ, _root_.Metric.isOpen_ball⟩
  have hU0 : (0 : E n) ∈ U := _root_.Metric.mem_ball_self hδ
  have hUU : (U : Set (E n)) ⊆ I₀.U := fun x hx => (hs hx).1
  let c := n6_restrictPatch c₀ U (fun x hx => hcU.symm ▸ hUU hx) hU0
  let d := n6_restrictPatch d₁ U (fun x hx => hdU.symm ▸ hUU hx) hU0
  let I : Interface n := ⟨U, I₀.ρ, hU0, I₀.smooth, I₀.at_zero, I₀.regular⟩
  have hZW : I.W ⊆ c.φ ⁻¹' W := fun x hx => hIW (show x ∈ I₀.W from ⟨hUU hx.1, hx.2⟩)
  have hZU : I.W ⊆ U := fun _ hx => hx.1
  have hIWO : IsOpen I.W := Geom.C8.W_isOpen I
  have hchart' : ∀ x ∈ U, c.φ x ∈ W → Φ (c.φ x) = d.φ x :=
    fun x hx => hchart x (hUU hx)
  have hΦ : EqOn (Φ ∘ c.φ) d.φ I.W := fun x hx => hchart' x hx.1 (hZW hx)
  have hK₁ : ∀ x ∈ U, k₁ x = n6u₁ D f₀ (c.φ x) := fun x hx => (hs hx).2.1.1
  have hL₁ : ∀ x ∈ U, l₁ x = n6v₁ D h₀ (c.φ x) := fun x hx => (hs hx).2.2.1.1
  have hK₂ : ∀ x ∈ U, k₂ x = n6u₂ D f₀ (d.φ x) := fun x hx => (hs hx).2.2.2.1.1
  have hL₂ : ∀ x ∈ U, l₂ x = n6v₂ D h₀ (d.φ x) := fun x hx => (hs hx).2.2.2.2.1
  have hK₁₀ : ∀ x ∈ U, k₁ x ≠ 0 := fun x hx => (hs hx).2.1.2
  have hL₁₀ : ∀ x ∈ U, l₁ x ≠ 0 := fun x hx => (hs hx).2.2.1.2
  have hK₂₀ : ∀ x ∈ U, k₂ x ≠ 0 := fun x hx => (hs hx).2.2.2.1.2
  have hL₂₀ : ∀ x ∈ U, l₂ x ≠ 0 := fun x hx => (hs hx).2.2.2.2.2
  have hk₁0 : k₁ 0 = 1 := (hK₁ 0 hU0).trans (hc₀.symm ▸ hf₀p)
  have hl₁0 : l₁ 0 = 1 := (hL₁ 0 hU0).trans (hc₀.symm ▸ hh₀p)
  have hK (x : E n) (hx : x ∈ U) (hxW : c.φ x ∈ W) : k₁ x = a (c.φ x) * k₂ x := by
    rw [hK₁ x hx, hK₂ x hx, ← hchart' x hx hxW]
    simpa only [n6u₁, n6u₂, C] using D.forward f₀ _ hxW
  have hL (x : E n) (hx : x ∈ U) (hxW : c.φ x ∈ W) : l₁ x = b (c.φ x) * l₂ x := by
    rw [hL₁ x hx, hL₂ x hx, ← hchart' x hx hxW]
    simpa only [n6v₁, n6v₂, C] using D.transpose h₀ _ hxW
  have : IsFiniteMeasure S.μ₁ := S.vol₁.isFiniteMeasure
  have : IsFiniteMeasure S.μ₂ := S.vol₂.isFiniteMeasure
  have hq₁ : MemLp S.q₁ ⊤ S.μ₁ :=
    S.smooth.2.2.1.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₂ : MemLp S.q₂ ⊤ S.μ₂ :=
    S.smooth.2.2.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let P₁ := patchOp c S.g₁ S.A₁ S.q₁
  let P₂ := patchOp d S.g₂ S.A₂ S.q₂
  have hP₁ : P₁.Admissible U := G11.patchOp_admissible S.vol₁ c S.smooth.1 hq₁
  have hP₂ : P₂.Admissible U := G11.patchOp_admissible S.vol₂ d S.smooth.2.1 hq₂
  have hPc₁ : ContDiffOn ℝ ∞ P₁.c U := patchOp_contDiffOn_c c S.g₁ S.smooth.1 S.smooth.2.2.1
  have hPc₂ : ContDiffOn ℝ ∞ P₂.c U := patchOp_contDiffOn_c d S.g₂ S.smooth.2.1 S.smooth.2.2.2
  have hgc := pullMetric_smoothElliptic S.g₁ c
  have hgd := pullMetric_smoothElliptic S.g₂ d
  obtain ⟨R₁, hsR₁, heR₁⟩ := D.forward₁
  obtain ⟨R₂, hsR₂, heR₂⟩ := D.forward₂
  obtain ⟨T₁, hsT₁, heT₁⟩ := D.transpose₁
  obtain ⟨T₂, hsT₂, heT₂⟩ := D.transpose₂
  have hLeft (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      Disjoint (c.φ '' (U : Set (E n))) (tsupport (F.F₁ : M → ℂ)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ht
    have hn' := hcO (mem_image_of_mem c₀.φ (hcU.symm ▸ hUU hx))
    exact hn' (subset_closure (hF ht))
  have hRight (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      Disjoint (d.φ '' (U : Set (E n))) (tsupport (F.F₂ : N → ℂ)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ht
    have hn' := hdO (mem_image_of_mem d₁.φ (hdU.symm ▸ hUU hx))
    exact hn' (n6_source_support₂ F hVE hF ht)
  have hu₁ (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      ∀ x ∈ U, P₁.app (n6u₁ D F ∘ c.φ) x = 0 := by
    have he : _ = n6u₁ D F := funext fun x => by simpa only [n6u₁] using heR₁ F x
    rw [← he]
    exact n6_forward_zero_of_source S.vol₁ S.smooth.1 S.smooth.2.2.1 c (hsR₁ F.F₁) (hLeft F hF)
  have hu₂ (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      ∀ x ∈ U, P₂.app (n6u₂ D F ∘ d.φ) x = 0 := by
    have he : _ = n6u₂ D F := funext fun x => by simpa only [n6u₂] using heR₂ F x
    rw [← he]
    exact n6_forward_zero_of_source S.vol₂ S.smooth.2.1 S.smooth.2.2.2 d (hsR₂ F.F₂) (hRight F hF)
  have hv₁ (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      ∀ x ∈ U, P₁.appT (n6v₁ D F ∘ c.φ) x = 0 := by
    have he : _ = n6v₁ D F := funext fun x => by simpa only [n6v₁] using heT₁ F x
    rw [← he]
    exact n6_transpose_zero_of_source S.vol₁ S.smooth.1 S.smooth.2.2.1 c (hsT₁ F.F₁) (hLeft F hF)
  have hv₂ (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      ∀ x ∈ U, P₂.appT (n6v₂ D F ∘ d.φ) x = 0 := by
    have he : _ = n6v₂ D F := funext fun x => by simpa only [n6v₂] using heT₂ F x
    rw [← he]
    exact n6_transpose_zero_of_source S.vol₂ S.smooth.2.1 S.smooth.2.2.2 d (hsT₂ F.F₂) (hRight F hF)
  have hk₁eq : ∀ x ∈ U, P₁.app k₁ x = 0 := by
    intro x hx
    have he : k₁ =ᶠ[𝓝 x] n6u₁ D f₀ ∘ c.φ := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy using hK₁ y hy
    rw [Geom.e3_app_congr _ he]
    exact hu₁ f₀ hf₀V x hx
  have hk₂eq : ∀ x ∈ U, P₂.app k₂ x = 0 := by
    intro x hx
    have he : k₂ =ᶠ[𝓝 x] n6u₂ D f₀ ∘ d.φ := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy using hK₂ y hy
    rw [Geom.e3_app_congr _ he]
    exact hu₂ f₀ hf₀V x hx
  have hl₁eq : ∀ x ∈ U, P₁.appT l₁ x = 0 := by
    intro x hx
    have he : l₁ =ᶠ[𝓝 x] n6v₁ D h₀ ∘ c.φ := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy using hL₁ y hy
    rw [C6.appT_congr _ he]
    exact hv₁ h₀ hh₀V x hx
  have hl₂eq : ∀ x ∈ U, P₂.appT l₂ x = 0 := by
    intro x hx
    have he : l₂ =ᶠ[𝓝 x] n6v₂ D h₀ ∘ d.φ := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy using hL₂ y hy
    rw [C6.appT_congr _ he]
    exact hv₂ h₀ hh₀V x hx
  let g₁ := pullMetric S.g₁ c.φ
  let g₂ := pullMetric S.g₂ d.φ
  let A₁ := pullForm S.A₁ c.φ
  let A₂ := pullForm S.A₂ d.φ
  let q₁ := S.q₁ ∘ c.φ
  let q₂ := S.q₂ ∘ d.φ
  let PR₁ := n6ReferenceOp P₁ k₁ l₁
  let PR₂ := n6ReferenceOp P₂ k₂ l₂
  let gg₁ : E n → Matrix (Fin n) (Fin n) ℝ :=
    fun x => ‖k₁ x * l₁ x‖ ^ (2 / ((n : ℝ) - 2)) • g₁ x
  let gg₂ : E n → Matrix (Fin n) (Fin n) ℝ :=
    fun x => ‖k₂ x * l₂ x‖ ^ (2 / ((n : ℝ) - 2)) • g₂ x
  let om₁ := fun x => k₁ x * l₁ x / (‖k₁ x * l₁ x‖ : ℂ)
  let om₂ := fun x => k₂ x * l₂ x / (‖k₂ x * l₂ x‖ : ℂ)
  let B₁ := balancedOp (Dbal om₁ gg₁) (n6Drift PR₁)
  let B₂ := balancedOp (Dbal om₂ gg₂) (n6Drift PR₂)
  obtain ⟨hgg₁, hom₁, hon₁⟩ := n6_reference_metric hgc hk₁.contDiffOn hl₁.contDiffOn hK₁₀ hL₁₀
  obtain ⟨hgg₂, hom₂, hon₂⟩ := n6_reference_metric hgd hk₂.contDiffOn hl₂.contDiffOn hK₂₀ hL₂₀
  obtain ⟨hbb₁, hdiv₁, hB₁⟩ := n6_reference_balanced hn hgc hP₁ hPc₁ hk₁ hl₁.contDiffOn hK₁₀ hL₁₀ hk₁eq hl₁eq
  obtain ⟨hbb₂, hdiv₂, hB₂⟩ := n6_reference_balanced hn hgd hP₂ hPc₂ hk₂ hl₂.contDiffOn hK₂₀ hL₂₀ hk₂eq hl₂eq
  have hPR : ∀ x ∈ I.W, PR₁.a x = PR₂.a x ∧ PR₁.b x = PR₂.b x ∧ PR₁.c x = PR₂.c x :=
    n6_reference_agreement_on_side hm c d hIWO hZU hZU hZW hΦ hk₁ hk₂
      (fun x hx => hK x hx.1 (hZW hx)) (fun x hx => hL x hx.1 (hZW hx))
  have hBside := n6_balanced_agreement hIWO hZU hB₁ hB₂ hPR
  have hom₁₀ : om₁ 0 = 1 := by simp [om₁, hk₁0, hl₁0]
  have hom₂₀ : om₂ 0 = 1 := by
    have he := n6_reference_product_limit (C := C) hp hlim
      (n6u₁_smooth D f₀).continuous (n6v₁_smooth D h₀).continuous
      (n6u₂_smooth D f₀).continuous (n6v₂_smooth D h₀).continuous
      hf₀p hh₀p hf₀q hh₀q (fun x hx => by simpa only [n6u₁, n6u₂] using D.forward f₀ x hx)
      (fun x hx => by simpa only [n6v₁, n6v₂] using D.transpose h₀ x hx)
    unfold om₂
    rw [hK₂ 0 hU0, hL₂ 0 hU0]
    change (n6u₂ D f₀ (d₁.φ 0) * n6v₂ D h₀ (d₁.φ 0)) /
      (‖n6u₂ D f₀ (d₁.φ 0) * n6v₂ D h₀ (d₁.φ 0)‖ : ℂ) = 1
    rw [hd₁]
    exact he.2.2.2
  let U₁ (F : N7MatchedTest S) (x : E n) := n6u₁ D F (c.φ x) / k₁ x
  let U₂ (F : N7MatchedTest S) (x : E n) := n6u₂ D F (d.φ x) / k₂ x
  let V₁ (F : N7MatchedTest S) (x : E n) := n6v₁ D F (c.φ x) / l₁ x
  let V₂ (F : N7MatchedTest S) (x : E n) := n6v₂ D F (d.φ x) / l₂ x
  have hsU₁ (F) : ContDiffOn ℝ ∞ (U₁ F) U :=
    n6_quotient_smooth ((smooth₁ _ (n6u₁_smooth D F)).mono hUU) hk₁.contDiffOn hK₁₀
  have hsU₂ (F) : ContDiffOn ℝ ∞ (U₂ F) U :=
    n6_quotient_smooth ((smooth₂ _ (n6u₂_smooth D F)).mono hUU) hk₂.contDiffOn hK₂₀
  have hsV₁ (F) : ContDiffOn ℝ ∞ (V₁ F) U :=
    n6_quotient_smooth ((smooth₁ _ (n6v₁_smooth D F)).mono hUU) hl₁.contDiffOn hL₁₀
  have hsV₂ (F) : ContDiffOn ℝ ∞ (V₂ F) U :=
    n6_quotient_smooth ((smooth₂ _ (n6v₂_smooth D F)).mono hUU) hl₂.contDiffOn hL₂₀
  have heU₁ (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      ∀ x ∈ U, B₁.app (U₁ F) x = 0 :=
    n6_reference_forward_zero hk₁ ((smooth₁ _ (n6u₁_smooth D F)).mono hUU) hK₁₀ (hu₁ F hF) hB₁
  have heU₂ (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      ∀ x ∈ U, B₂.app (U₂ F) x = 0 :=
    n6_reference_forward_zero hk₂ ((smooth₂ _ (n6u₂_smooth D F)).mono hUU) hK₂₀ (hu₂ F hF) hB₂
  have heV₁ (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      ∀ x ∈ U, B₁.appT (V₁ F) x = 0 :=
    n6_reference_transpose_zero hP₁ hPc₁ hk₁ hl₁ ((smooth₁ _ (n6v₁_smooth D F)).mono hUU)
      hK₁₀ hL₁₀ (hv₁ F hF) hB₁
  have heV₂ (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
      ∀ x ∈ U, B₂.appT (V₂ F) x = 0 :=
    n6_reference_transpose_zero hP₂ hPc₂ hk₂ hl₂ ((smooth₂ _ (n6v₂_smooth D F)).mono hUU)
      hK₂₀ hL₂₀ (hv₂ F hF) hB₂
  have eU (F : N7MatchedTest S) (x : E n) (hx : x ∈ U) (hxW : c.φ x ∈ W) :
      U₁ F x = U₂ F x := by
    have he : n6u₁ D F (c.φ x) = a (c.φ x) * n6u₂ D F (d.φ x) := by
      rw [← hchart' x hx hxW]
      simpa only [n6u₁, n6u₂, C] using D.forward F _ hxW
    unfold U₁ U₂
    rw [he, hK x hx hxW]
    exact mul_div_mul_left _ _ (hm.pos _ hxW).1
  have eV (F : N7MatchedTest S) (x : E n) (hx : x ∈ U) (hxW : c.φ x ∈ W) :
      V₁ F x = V₂ F x := by
    have he : n6v₁ D F (c.φ x) = b (c.φ x) * n6v₂ D F (d.φ x) := by
      rw [← hchart' x hx hxW]
      simpa only [n6v₁, n6v₂, C] using D.transpose F _ hxW
    unfold V₁ V₂
    rw [he, hL x hx hxW]
    exact mul_div_mul_left _ _ (hm.pos _ hxW).2.1
  have hrU (x : E n) (hx : x ∈ U) (i : Fin n) :
      (U₁ (f i) x).re = x i ∧ (U₂ (f i) x).re = x i := by
    unfold U₁ U₂
    rw [hK₁ x hx, hK₂ x hx]
    exact hre x (hUU hx) i
  have hJets₁ (i : Fin n) : U₁ (f i) 0 = 0 ∧ V₁ (h i) 0 = 0 ∧
      ∀ j, d1 (U₁ (f i)) j 0 = (if i = j then 1 else 0) ∧
        d1 (V₁ (h i)) j 0 = (if i = j then 1 else 0) := by
    have hf₀ : n6u₁ D (f i) (c.φ 0) = 0 := hc₀.symm ▸ (hj i).1
    have hh₀ : n6v₁ D (h i) (c.φ 0) = 0 := hc₀.symm ▸ (hj i).2.1
    refine ⟨by simp [U₁, hf₀], by simp [V₁, hh₀], ?_⟩
    exact n6_source_frame_jet c (n6u₁_smooth D _) (n6v₁_smooth D _) hk₁ hl₁ hk₁0 hl₁0 hf₀ hh₀ i
      (hc₀.symm ▸ (hj i).2.2.2.2) (fun x hx => (hrU x hx i).1)
  have hJets₂ (i : Fin n) : U₂ (f i) 0 = 0 ∧ V₂ (h i) 0 = 0 ∧
      ∀ j, d1 (U₂ (f i)) j 0 = (if i = j then 1 else 0) ∧
        d1 (V₂ (h i)) j 0 = (if i = j then 1 else 0) := by
    have hf₀ : n6u₂ D (f i) (d.φ 0) = 0 := hd₁.symm ▸ (hj i).2.2.1
    have hh₀ : n6v₂ D (h i) (d.φ 0) = 0 := hd₁.symm ▸ (hj i).2.2.2.1
    refine ⟨by simp [U₂, hf₀], by simp [V₂, hh₀], fun j => ?_,⟩
    exact ⟨(n6_d1_eq_at_contact I (hsU₁ _) (hsU₂ _) (fun x hx => eU _ x hx.1 (hZW hx)) j).symm.trans
      ((hJets₁ i).2.2 j).1,
      (n6_d1_eq_at_contact I (hsV₁ _) (hsV₂ _) (fun x hx => eV _ x hx.1 (hZW hx)) j).symm.trans
        ((hJets₁ i).2.2 j).2⟩
  let gg : Fin 2 → E n → Matrix (Fin n) (Fin n) ℝ := ![gg₁, gg₂]
  let om : Fin 2 → E n → ℂ := ![om₁, om₂]
  let bb : Fin 2 → E n → Fin n → ℂ := ![n6Drift PR₁, n6Drift PR₂]
  let Uf : Fin 2 → Fin n → E n → ℂ := ![fun i => U₁ (f i), fun i => U₂ (f i)]
  let Vf : Fin 2 → Fin n → E n → ℂ := ![fun i => V₁ (h i), fun i => V₂ (h i)]
  let AA : Fin 2 → Op n := ![P₁, P₂]
  let BB : Fin 2 → Op n := fun j => balancedOp (Dbal (om j) (gg j)) (bb j)
  let KK : Fin 2 → P n → ℂ := ![patchKernel c G₁, patchKernel d G₂]
  let Kref : Fin 2 → E n → ℂ := ![k₁, k₂]
  let Lref : Fin 2 → E n → ℂ := ![l₁, l₂]
  have hKernel := n6_reference_kernels_agree_on_side hm (n6_match_green hn S h₁ h₂ hcap hm)
    c d hIWO hZU hZW hΦ (fun x hx => hK x hx.1 (hZW hx)) (fun x hx => hL x hx.1 (hZW hx))
    (fun x hx => hK₂₀ x hx.1) (fun x hx => hL₂₀ x hx.1)
  have hcross := n6_cross_from_reference_kernels hn I AA BB KK Kref Lref
    (by intro j; fin_cases j; exact hP₁; exact hP₂)
    (by intro j; fin_cases j; exact hPc₁; exact hPc₂)
    (by intro j; fin_cases j; exact h₁.patch c; exact h₂.patch d)
    (by intro j; fin_cases j; exact hk₁; exact hk₂)
    (by intro j; fin_cases j; exact hl₁; exact hl₂)
    (by intro j; fin_cases j; exact hK₁₀; exact hK₂₀)
    (by intro j; fin_cases j; exact hL₁₀; exact hL₂₀)
    (by intro j; fin_cases j; exact hB₁; exact hB₂)
    (fun x hx => (hBside x hx).2) hKernel
  let G := n6ReferenceKernel (KK 0) (Kref 0) (Lref 0)
  let H := n6CrossDifference I G (n6ReferenceKernel (KK 1) (Kref 1) (Lref 1))
  refine ⟨c, I, gg, om, bb, Uf, Vf, G, H, rfl, hZW, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcross.1, hcross.2.1, hcross.2.2.1, hcross.2.2.2, ?_⟩
  · intro j; fin_cases j; exact hgg₁; exact hgg₂
  · intro j; fin_cases j; exact hom₁; exact hom₂
  · intro j; fin_cases j; exact hon₁; exact hon₂
  · intro j; fin_cases j; exact hom₁₀; exact hom₂₀
  · intro j; fin_cases j; exact hbb₁; exact hbb₂
  · intro j; fin_cases j; exact hdiv₁; exact hdiv₂
  · exact fun x hx => (hBside x hx).1
  · intro j i; fin_cases j; exact hsU₁ _; exact hsU₂ _
  · intro j i; fin_cases j; exact hsV₁ _; exact hsV₂ _
  · intro j i; fin_cases j
    · exact heU₁ _ (hhV i).1
    · exact heU₂ _ (hhV i).1
  · intro j i; fin_cases j
    · exact heV₁ _ (hhV i).2
    · exact heV₂ _ (hhV i).2
  · exact fun i x hx => eU _ x hx.1 (hZW hx)
  · exact fun i x hx => eV _ x hx.1 (hZW hx)
  · intro j i x hx; fin_cases j
    · exact (hrU x hx i).1
    · exact (hrU x hx i).2
  · intro j i; fin_cases j
    · exact ⟨(hJets₁ i).1, fun k => ((hJets₁ i).2.2 k).1⟩
    · exact ⟨(hJets₂ i).1, fun k => ((hJets₂ i).2.2 k).1⟩
  · intro j i; fin_cases j
    · exact ⟨(hJets₁ i).2.1, fun k => ((hJets₁ i).2.2 k).2⟩
    · exact ⟨(hJets₂ i).2.1, fun k => ((hJets₂ i).2.2 k).2⟩
  · intro ⟨Y, hY, hBe⟩
    have hY' : ∀ᶠ x in 𝓝 (0 : E n), x ∈ U ∧ B₁.a x = B₂.a x ∧ n6Drift PR₁ x = n6Drift PR₂ x := by
      filter_upwards [U.isOpen.mem_nhds hU0, hY] with x hx hxY
      exact ⟨hx, hBe x hxY⟩
    obtain ⟨ε, hε, hEu⟩ := _root_.Metric.mem_nhds_iff.mp hY'
    let U' : Opens (E n) := ⟨_root_.Metric.ball 0 ε, _root_.Metric.isOpen_ball⟩
    have h0' : (0 : E n) ∈ U' := _root_.Metric.mem_ball_self hε
    have hU'U : (U' : Set (E n)) ⊆ U := fun x hx => (hEu hx).1
    have hB' (x : E n) (hx : x ∈ U') :
        B₁.a x = B₂.a x ∧ B₁.b x = B₂.b x ∧ B₁.c x = B₂.c x := by
      refine ⟨(hEu hx).2.1, ?_, rfl⟩
      funext i
      have he (j : Fin n) : d1 (fun y => B₁.a y j i) j x = d1 (fun y => B₂.a y j i) j x := by
        apply LocalCalderon.Global.Thm21.d1_congr_eventually
        filter_upwards [U'.isOpen.mem_nhds hx] with y hy
        rw [(hEu hy).2.1]
      change -(∑ j, d1 (fun y => B₁.a y j i) j x) + n6Drift PR₁ x i =
        -(∑ j, d1 (fun y => B₂.a y j i) j x) + n6Drift PR₂ x i
      rw [Finset.sum_congr rfl fun j _ => he j, (hEu hx).2.2]
    have hPR' (x : E n) (hx : x ∈ U') :
        PR₁.a x = PR₂.a x ∧ PR₁.b x = PR₂.b x ∧ PR₁.c x = PR₂.c x :=
      ⟨(hB₁ x (hU'U hx)).1.trans ((hB' x hx).1.trans (hB₂ x (hU'U hx)).1.symm),
       (hB₁ x (hU'U hx)).2.1.trans ((hB' x hx).2.1.trans (hB₂ x (hU'U hx)).2.1.symm),
       (hB₁ x (hU'U hx)).2.2.trans ((hB' x hx).2.2.trans (hB₂ x (hU'U hx)).2.2.symm)⟩
    let c' := n6_restrictPatch c U' hU'U h0'
    let d' := n6_restrictPatch d U' hU'U h0'
    let X := c'.φ '' (U' : Set (E n))
    let Θ := d'.φ ∘ c'.ψ
    let a' := fun x => k₁ (c'.ψ x) / k₂ (c'.ψ x)
    let b' := fun x => l₁ (c'.ψ x) / l₂ (c'.ψ x)
    have hΘφ (x : E n) (hx : x ∈ U') : Θ (c'.φ x) = d'.φ x := by
      change d'.φ (c'.ψ (c'.φ x)) = d'.φ x
      rw [c'.left_inv x hx]
    have ha'φ (x : E n) (hx : x ∈ U') : a' (c'.φ x) = k₁ x / k₂ x := by
      unfold a'; rw [c'.left_inv x hx]
    have hb'φ (x : E n) (hx : x ∈ U') : b' (c'.φ x) = l₁ x / l₂ x := by
      unfold b'; rw [c'.left_inv x hx]
    have hΘim : Θ '' X = d'.φ '' (U' : Set (E n)) := by
      rw [image_image]
      apply EqOn.image_eq
      exact hΘφ
    have hψ (x : M) (hx : x ∈ X) : c'.ψ x ∈ U' := by
      obtain ⟨z, hz, rfl⟩ := hx
      rw [c'.left_inv z hz]
      exact hz
    have hΘs : ContMDiffOn J J ∞ Θ X := d'.smooth.comp c'.inv_smooth hψ
    have hΘi : Θ '' X ⊆ (J).interior N := hΘim ▸ d'.image_interior
    have hΘo : IsOpen (Θ '' X) := hΘim ▸ d'.isOpen_image
    have hΘj : InjOn Θ X := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
      rw [hΘφ x hx, hΘφ y hy] at he
      have hd' := congrArg d'.ψ he
      rw [d'.left_inv x hx, d'.left_inv y hy] at hd'
      exact congrArg c'.φ hd'
    have hΘl : ∃ Ψ : N → M, ContMDiffOn J J ∞ Ψ (Θ '' X) ∧ LeftInvOn Ψ Θ X := by
      refine ⟨c'.φ ∘ d'.ψ, ?_, ?_⟩
      · rw [hΘim]
        apply c'.smooth.comp d'.inv_smooth
        rintro _ ⟨x, hx, rfl⟩
        change d'.ψ (d'.φ x) ∈ U'
        rwa [d'.left_inv x hx]
      · rintro _ ⟨x, hx, rfl⟩
        change c'.φ (d'.ψ (Θ (c'.φ x))) = _
        rw [hΘφ x hx, d'.left_inv x hx]
    have hsa' : ContMDiffOn J (𝓘(ℝ, ℂ)) ∞ a' X :=
      (n6_quotient_smooth hk₁.contDiffOn hk₂.contDiffOn (fun x hx => hK₂₀ x (hU'U hx))).contMDiffOn.comp
        c'.inv_smooth hψ
    have hsb' : ContMDiffOn J (𝓘(ℝ, ℂ)) ∞ b' X :=
      (n6_quotient_smooth hl₁.contDiffOn hl₂.contDiffOn (fun x hx => hL₂₀ x (hU'U hx))).contMDiffOn.comp
        c'.inv_smooth hψ
    have hpositive : ∀ x ∈ X, a' x ≠ 0 ∧ b' x ≠ 0 ∧ 0 < (a' x * b' x).re ∧ (a' x * b' x).im = 0 := by
      rintro _ ⟨x, hx, rfl⟩
      rw [ha'φ x hx, hb'φ x hx]
      have hxU := hU'U hx
      exact ⟨div_ne_zero (hK₁₀ x hxU) (hK₂₀ x hxU), div_ne_zero (hL₁₀ x hxU) (hL₂₀ x hxU),
        n6_reference_product_positive (hgc.2 x hxU) (hgd.2 x hxU) (hK₂₀ x hxU) (hL₂₀ x hxU) (hPR' x hx).1⟩
    have hGauge : ∀ u : E n → ℂ, ContDiff ℝ ∞ u → ∀ x ∈ U',
        (patchOp d' S.g₂ S.A₂ S.q₂).app u x =
          b' (c'.φ x) * (patchOp c' S.g₁ S.A₁ S.q₁).app (fun y => a' (c'.φ y) * u y) x := by
      intro u hu x hx
      rw [hb'φ x hx]
      have he : (fun y => a' (c'.φ y) * u y) =ᶠ[𝓝 x] (fun y => k₁ y / k₂ y * u y) := by
        filter_upwards [U'.isOpen.mem_nhds hx] with y hy
        rw [ha'φ y hy]
      rw [Geom.e3_app_congr _ he]
      exact n6_reference_denormalize hk₁.contDiffOn hk₂.contDiffOn hK₂₀ hL₂₀ hu.contDiffOn (hU'U hx) (hPR' x hx)
    have hDensity := n6_density_of_common_chart S.vol₁ S.vol₂ hq₁ hq₂ c' d' rfl hΘs hΘj hΘφ
      hΘi hΘo hΘl hsa' hsb' hGauge
    have hoverlap : ∀ x ∈ W ∩ X, Φ x = Θ x ∧ a x = a' x ∧ b x = b' x := by
      rintro _ ⟨hxW, x, hx, rfl⟩
      rw [hΘφ x hx, ha'φ x hx, hb'φ x hx]
      exact ⟨hchart' x (hU'U hx) hxW, (eq_div_iff (hK₂₀ x (hU'U hx))).2 (hK x (hU'U hx) hxW).symm,
        (eq_div_iff (hL₂₀ x (hU'U hx))).2 (hL x (hU'U hx) hxW).symm⟩
    have hnew : ¬ X ⊆ W := by
      intro hX
      exact hpW (hc₀ ▸ hX (mem_image_of_mem c'.φ h0'))
    let Z := I.W ∩ (U' : Set (E n))
    have hZo : IsOpen Z := hIWO.inter U'.isOpen
    have hZne : Z.Nonempty := by
      have hcl : (0 : E n) ∈ closure I.W := (Geom.C8.zero_mem_frontier_W I).1
      have hh := mem_closure_iff_nhdsWithin_neBot.mp hcl
      exact nonempty_of_mem (inter_mem (self_mem_nhdsWithin : I.W ∈ 𝓝[I.W] (0 : E n))
        (mem_nhdsWithin_of_mem_nhds (U'.isOpen.mem_nhds h0'))) 
    have hover : (W ∩ X).Nonempty := by
      obtain ⟨x, hx, hx'⟩ := hZne
      exact ⟨c'.φ x, hZW hx, mem_image_of_mem c'.φ hx'⟩
    have hConn : IsConnected (U' : Set (E n)) := (convex_ball 0 ε).isConnected ⟨0, h0'⟩
    obtain ⟨hPRadm, _⟩ := n6_reference_admissible hP₁ hPc₁ hk₁.contDiffOn hl₁.contDiffOn hK₁₀ hL₁₀
    have hBadm : B₁.Admissible U' := PG.admissible_mono (n6_admissible_congr hPRadm hB₁) hU'U
    have hUcp (F : N7MatchedTest S) (hF : tsupport (F.F₁ : M → ℂ) ⊆ V) :
        EqOn (U₁ F) (U₂ F) U' ∧ EqOn (V₁ F) (V₂ F) U' := by
      have hcell : EqOn (B₁.app (U₂ F)) 0 U' := by
        intro x hx
        have h := hB' x hx
        unfold Op.app Op.jet
        rw [h.1, h.2.1, h.2.2]
        exact heU₂ F hF x (hU'U hx)
      have htcell : EqOn (B₁.appT (V₂ F)) 0 U' := by
        intro x hx
        have he : ∀ᶠ y in 𝓝 x, B₁.a y = B₂.a y ∧ B₁.b y = B₂.b y ∧ B₁.c y = B₂.c y := by
          filter_upwards [U'.isOpen.mem_nhds hx] with y hy using hB' y hy
        rw [LocalCalderon.Global.Thm21.appT_congr_eventually
          (fun i j => he.mono fun _ h => congrFun (congrFun h.1 i) j)
          (fun i => he.mono fun _ h => congrFun h.2.1 i) (hB' x hx).2.2]
        exact heV₂ F hF x (hU'U hx)
      exact n6_continue_reference_responses hConn hBadm ((hsU₁ F).mono hU'U) ((hsU₂ F).mono hU'U)
        ((hsV₁ F).mono hU'U) ((hsV₂ F).mono hU'U)
        (fun x hx => heU₁ F hF x (hU'U hx)) hcell (fun x hx => heV₁ F hF x (hU'U hx)) htcell
        hZo hZne inter_subset_right
        (fun x hx => eU F x (hZU hx.1) (hZW hx.1))
        (fun x hx => eV F x (hZU hx.1) (hZW hx.1))
    let Test := {F : N7MatchedTest S // tsupport (F.F₁ : M → ℂ) ⊆ V}
    have hSep := n4_response_separates (show 2 ≤ n by omega) S.vol₁ S.smooth.1
      S.smooth.2.2.1 S.inj₁ h₁ R₁ hsR₁ hV hVne (hVE.trans S.c₁.E_interior)
    have hLift (F : supportedSmoothScalars n M V) :
        ∃ f : Test, ∀ x, n6u₁ D f.1 x = (R₁ F : M → ℂ) x := by
      obtain ⟨u, hu⟩ := n4_source_pair_left S ⟨F.1, F.2.trans (subset_closure.trans hVE)⟩
      have hu' : u.F₁ = F.1 := hu
      refine ⟨⟨u, ?_⟩, fun x => ?_⟩
      · rw [hu']; exact F.2
      · have he : (R₁ u.F₁ : M → ℂ) x = n6u₁ D u x := by
          simpa only [n6u₁] using heR₁ u x
        rw [← he, hu']
    have hSeparation : N4Separates ((J).interior M) (fun f : Test => n6u₁ D f.1) := by
      constructor
      · intro x hx
        obtain ⟨F, hF⟩ := hSep.1 x hx
        obtain ⟨u, hu⟩ := hLift F
        exact ⟨u, (hu x).trans_ne hF⟩
      · intro x hx y hy hxy
        obtain ⟨F, hF₁, hF₂⟩ := hSep.2 x hx y hy hxy
        obtain ⟨u, hu⟩ := hLift F
        exact ⟨u, (hu x).trans hF₁, (hu y).trans hF₂⟩
    refine n6_enlarge_of_local_match (u₂ := fun F : Test => n6u₂ D F.1) hm c'.isOpen_image (hConn.image _ c'.smooth.continuousOn) c'.image_interior
      hover hnew hΘs hsa' hsb' hΘi hΘo hΘl hpositive hDensity hoverlap hSeparation ?_ ?_
    · intro x hx F
      simpa only [n6u₁, n6u₂, C] using D.forward F.1 x hx
    · rintro _ ⟨x, hx, rfl⟩ F
      rw [ha'φ x hx, hΘφ x hx]
      have he := (hUcp F.1 F.2).1 hx
      change n6u₁ D F.1 (c.φ x) / k₁ x = n6u₂ D F.1 (d.φ x) / k₂ x at he
      apply (div_eq_iff (hK₁₀ x (hU'U hx))).mp at he
      change n6u₁ D F.1 (c.φ x) = (k₁ x / k₂ x) * n6u₂ D F.1 (d.φ x)
      rw [he]
      ring


/-- N6, from the actual Green kernels and an arbitrary proper match. -/
theorem contact_balanced_data : contact_balanced_dataStmt n M N :=
  contact_balanced_data_of_graph n6_graph contact_balanced_at_graph

end LocalCalderon.Global
