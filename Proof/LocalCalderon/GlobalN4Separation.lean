module

public import Proof.LocalCalderon.GlobalL1InteriorDual
import Proof.LocalCalderon.GlobalL1Interior

@[expose] public section
noncomputable section

namespace LocalCalderon.Global

open Set MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- The response evaluations at interior points have arbitrary values on a finite set. -/
theorem n4_response_values (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff J Cc ∞ q) (hinj : DirichletInjective g μ A q)
    {G : M × M → ℂ} (hG : IsGreen g μ A q G)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (hVi : closure V ⊆ (J).interior M)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M) (val : M → ℂ) :
    ∃ F : supportedSmoothScalars n M V, ∀ p ∈ s, (R F : M → ℂ) p = val p := by
  obtain ⟨f, w, hf, hfV, hw, hW, heval⟩ :=
    interior_jet_evaluation hn hμ hA hq hinj hV hVne hVi s hs val 0
  let F : smoothScalars n M := ⟨f, hf⟩
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun U hU hUne => (hμ.pos_of_isOpen hU hUne).ne'⟩
  have hfLp : MemLp f 2 μ := hf.continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hEq : (R F : M → ℂ) = w := ((R F).2.continuous.ae_eq_iff_eq μ hw.continuous).1
    ((hG.forward f hfLp _ _ (hR F)).trans (hG.forward f hfLp _ _ hW).symm)
  exact ⟨⟨F, hfV⟩, fun p hp => (congrFun hEq p).trans (heval p hp).1⟩


/-- Point evaluations separate interior points projectively. -/
def N4Separates {T : Type*} (P : Set M) (ev : T → M → ℂ) : Prop :=
  (∀ x ∈ P, ∃ f, ev f x ≠ 0) ∧
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ f, ev f x = 1 ∧ ev f y = 0

theorem n4_response_separates (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : ContMDiff J Cc ∞ q) (hinj : DirichletInjective g μ A q)
    {G : M × M → ℂ} (hG : IsGreen g μ A q G)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    {V : Set M} (hV : IsOpen V) (hVne : V.Nonempty) (hVi : closure V ⊆ (J).interior M) :
    N4Separates ((J).interior M) (fun F : supportedSmoothScalars n M V => (R F : M → ℂ)) := by
  classical
  have hv := n4_response_values hn hμ hA hq hinj hG R hR hV hVne hVi
  constructor
  · intro x hx
    obtain ⟨F, hF⟩ := hv {x} (by simpa using hx) (fun _ => 1)
    exact ⟨F, (hF x (by simp)).trans_ne one_ne_zero⟩
  · intro x hx y hy hxy
    obtain ⟨F, hF⟩ := hv {x, y} (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hx
      · exact hy) (fun p => if p = x then 1 else 0)
    exact ⟨F, by simpa using hF x (by simp), by simpa [hxy.symm] using hF y (by simp)⟩

omit [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace M] in
theorem N4Separates.eq_of_scaled {T : Type*} {P : Set M} {ev : T → M → ℂ}
    (h : N4Separates P ev) {x y : M} (hx : x ∈ P) (hy : y ∈ P)
    {a b : ℂ} (ha : a ≠ 0) (heq : ∀ f, a * ev f x = b * ev f y) :
    x = y ∧ a = b := by
  have hxy : x = y := by
    by_contra hxy
    obtain ⟨f, hfx, hfy⟩ := h.2 x hx y hy hxy
    exact ha (by simpa [hfx, hfy] using heq f)
  subst y
  obtain ⟨f, hf⟩ := h.1 x hx
  exact ⟨rfl, mul_right_cancel₀ hf (heq f)⟩

end LocalCalderon.Global
