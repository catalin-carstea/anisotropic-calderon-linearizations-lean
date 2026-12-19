module

public import Proof.LocalCalderon.GlobalN7BoundaryJets
import Proof.LocalCalderon.GlobalG10

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Set Function MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

variable {n : ℕ} [NeZero n]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace n) M] [ChartedSpace (EuclideanHalfSpace n) N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

variable (n M) in
/-- Mixed interior and boundary L1, stated on the smooth divided Dirichlet
responses used by the nonlinear matching argument. -/
def mixedDividedResponseJetsStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M],
    ∀ (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
      {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
      (hinj : DirichletInjective g μ A q) {E : Set M} (hE : IsOpen E)
      (hne : E.Nonempty) (hEi : E ⊆ (J).interior M)
      (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
      (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (R F : M → ℂ)) F)
      (t : M → ℝ) (ht : ContMDiff J Rr ∞ t) (ht₀ : EqOn t 0 ((J).boundary M))
      (htp : ∀ x ∈ (J).interior M, 0 < t x) (htd : ∀ x ∈ (J).boundary M, mfderiv J Rr t x ≠ 0)
      (r : smoothScalars n M → smoothScalars n M)
      (hr : ∀ F x, (R F : M → ℂ) x = (t x : ℂ) * (r F : M → ℂ) x),
      N7MixedJets (n := n) (fun F : supportedSmoothScalars n M E => (r F : M → ℂ))

/-- Mixed raw jets of smooth Dirichlet responses give the prescribed divided
response jets by an invertible triangular change at each sample point. -/
theorem mixedDividedResponseJets : mixedDividedResponseJetsStmt n M := by
  intro _ _ _ _ _ _ hn g μ hμ A hA q hq hinj E hE hne hEi R hR t ht ht₀ htp htd r hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact n7_mixed_divided_interpolation_succ hn hμ hA hq hinj hE hne hEi
    R hR t ht ht₀ htp htd r hr

variable [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N]

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N] in
theorem n7_unique_divided {t : M → ℝ} {u v : M → ℂ}
    (ht : ∀ x ∈ (J).interior M, 0 < t x) (hu : Continuous u) (hv : Continuous v)
    (he : ∀ x, (t x : ℂ) * u x = (t x : ℂ) * v x) : u = v := by
  have h : EqOn u v ((J).interior M) := fun x hx =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ht x hx).ne') (he x)
  exact funext (fun x => h.closure hu hv ((J).dense_interior_of_finiteDimensional x))

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N] in
theorem match_boundary_smooth_of_mixed_jets
    (hM : mixedDividedResponseJetsStmt n M) (hN : mixedDividedResponseJetsStmt n N) :
    match_boundary_smoothStmt n M N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' Γ Δ ι A A' q q' S G₁ G₂ h₁ h₂ hcap Φ a b hm
  have hdim : 2 ≤ n := by omega
  let C : N4Candidate S := ⟨(J).interior M, Φ, a, b, hm⟩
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
    have hJ := hM hdim S.vol₁ hA S.smooth.2.2.1 hinj S.c₁.isOpen_E S.c₁.isConnected_E.nonempty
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
    have hJ := hN hdim S.vol₂ hA S.smooth.2.2.2 hinj S.c₂.isOpen_E S.c₂.isConnected_E.nonempty
      S.c₂.E_interior R hR D.t₂ D.t₂_smooth D.t₂_zero D.t₂_positive D.t₂_simple I hI
    intro s val dval
    obtain ⟨F, hF⟩ := hJ s val dval
    obtain ⟨f, hf⟩ := n4_source_pair_right S F
    have heq : (u f : N → ℂ) = I F := n7_unique_divided D.t₂_positive (u f).2.continuous
      (I F).2.continuous (fun x => (he f x).symm.trans (hf ▸ hI F x))
    refine ⟨f, ?_⟩
    simpa only [heq] using hF
  exact n7_match_boundary_of_mixed_jets hdim hm D
    (jetLeft S.A₁ S.smooth.1 S.inj₁ D.u₁ D.forward₁)
    (jetRight S.A₂ S.smooth.2.1 S.inj₂ D.u₂ D.forward₂)
    (jetLeft (-S.A₁) ha₁ hinj₁ D.v₁ D.transpose₁)
    (jetRight (-S.A₂) ha₂ hinj₂ D.v₂ D.transpose₂)

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- The interior match, its inverse, and both response factors extend smoothly
to the compact manifolds with boundary. -/
theorem match_boundary_smooth : match_boundary_smoothStmt n M N :=
  match_boundary_smooth_of_mixed_jets mixedDividedResponseJets mixedDividedResponseJets

end LocalCalderon.Global
