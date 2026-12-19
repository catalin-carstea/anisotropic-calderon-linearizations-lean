module

public import Proof.LocalCalderon.GlobalCapPotential
import Proof.LocalCalderon.GlobalCapPotentialRank
import Proof.LocalCalderon.H10Compact
import Mathlib

/-! # N2: a common cap perturbation for two Dirichlet operators -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Set Filter MeasureTheory FinAtlas CapPotential
open scoped ContDiff Manifold ENNReal Topology

variable {m : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
  [IsManifold (𝓡∂ (m + 1)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (m + 1)) N]
  [IsManifold (𝓡∂ (m + 1)) ∞ N] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

local notation "J" => 𝓡∂ (m + 1)
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "dim" => m + 1

/-- Pairs of real test potentials that agree under the cap identification. -/
def coupledTests (E₁ : Set M) (E₂ : Set N) (θ : M → N) :
    Submodule ℝ (capTests (m := m) E₁ × capTests (m := m) E₂) where
  carrier := {u | ∀ x ∈ E₁, u.1.1 x = u.2.1 (θ x)}
  zero_mem' := fun _ _ => rfl
  add_mem' ha hb := fun x hx => congrArg₂ (· + ·) (ha x hx) (hb x hx)
  smul_mem' t _ ha := fun x hx => congrArg (t * ·) (ha x hx)

private theorem pairing_bases {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace dim) P] [IsManifold J ∞ P]
    [MeasurableSpace P] [BorelSpace P] [T2Space P] [CompactSpace P]
    {g : Metric dim P} {μ : Measure P} [IsFiniteMeasure μ] (hμ : MetricVolume g μ)
    {𝒜 : FinAtlas dim P} {A : Form dim P} {q : P → ℂ} {Λ Q : ℝ}
    (h : 𝒜.Coeffs g μ A q Λ Q) :
    ∃ (k : ℕ) (e f : Fin k → 𝒜.H μ),
      (∀ i v, h.BH (e i) v = 0) ∧ LinearIndependent ℂ e ∧
      (∀ u, (∀ v, h.BH u v = 0) → ∃ c : Fin k → ℂ, u = ∑ i, c i • e i) ∧
      (∀ j u, h.BH u (f j) = 0) ∧ LinearIndependent ℂ f := by
  obtain ⟨k, e, f, hey, he, hs, hfy, hf, _, _⟩ :=
    bilinear_fredholm_alternative (𝒜.σ μ) (𝒜.σ_σ μ) h.BH (KH 𝒜 μ)
    (𝒜.isCompactOperator_KH hμ (manifoldRellich g hμ) (fun x i j => (h.hΛ x i j).2.1))
    h.cG_pos h.CG_nonneg (fun z => h.garding (z : Lp (Jet dim) 2 μ))
  exact ⟨k, e, f, hey, he, hs, hfy, hf⟩

/-- Surjective restriction of the space of coupled tests to each cap suffices to choose one
perturbation on both caps, even when the ambient manifolds and metric volumes differ. -/
theorem exists_coupled_potential_of_surjective (hn : 2 ≤ dim)
    {E₁ : Set M} {E₂ : Set N} {θ : M → N}
    (hE₁ : IsOpen E₁) (hn₁ : E₁.Nonempty) (hi₁ : E₁ ⊆ (J).interior M)
    (hE₂ : IsOpen E₂) (hn₂ : E₂.Nonempty) (hi₂ : E₂ ⊆ (J).interior N)
    (h₁ : Function.Surjective fun u : coupledTests (m := m) E₁ E₂ θ => u.1.1)
    (h₂ : Function.Surjective fun u : coupledTests (m := m) E₁ E₂ θ => u.1.2)
    {g₁ : Metric dim M} {g₂ : Metric dim N} {μ₁ : Measure M} {μ₂ : Measure N}
    (hμ₁ : MetricVolume g₁ μ₁) (hμ₂ : MetricVolume g₂ μ₂)
    {A₁ : Form dim M} {A₂ : Form dim N} (hA₁ : SmoothForm A₁) (hA₂ : SmoothForm A₂)
    {q₁ : M → ℂ} {q₂ : N → ℂ} (hq₁ : MemLp q₁ ⊤ μ₁) (hq₂ : MemLp q₂ ⊤ μ₂) :
    ∃ (η₁ : M → ℝ) (η₂ : N → ℝ),
      ContMDiff J Rr ∞ η₁ ∧ tsupport η₁ ⊆ E₁ ∧ ContMDiff J Rr ∞ η₂ ∧ tsupport η₂ ⊆ E₂ ∧
      (∀ x ∈ E₁, η₁ x = η₂ (θ x)) ∧
      DirichletInjective g₁ μ₁ A₁ (fun x => q₁ x + η₁ x) ∧
      DirichletInjective g₂ μ₂ A₂ (fun x => q₂ x + η₂ x) := by
  let : IsFiniteMeasure μ₁ := hμ₁.isFiniteMeasure
  let : IsFiniteMeasure μ₂ := hμ₂.isFiniteMeasure
  obtain ⟨ℱ₁⟩ := exists_finAtlas (n := dim) (M := M)
  obtain ⟨ℱ₂⟩ := exists_finAtlas (n := dim) (M := N)
  obtain ⟨_, c₁⟩ := ℱ₁.exists_coeffs g₁ hA₁ hq₁
  obtain ⟨_, c₂⟩ := ℱ₂.exists_coeffs g₂ hA₂ hq₂
  obtain ⟨k, e, f, hej, he, he', hfj, hf⟩ := pairing_bases hμ₁ c₁
  obtain ⟨l, v, w, hvj, hv, hv', hwj, hw⟩ := pairing_bases hμ₂ c₂
  obtain ⟨a₀, ha₀⟩ := exists_pairing_matrix hn hμ₁ c₁ hE₁ hn₁ hi₁ e f hej he hfj hf
  obtain ⟨b₀, hb₀⟩ := exists_pairing_matrix hn hμ₂ c₂ hE₂ hn₂ hi₂ v w hvj hv hwj hw
  obtain ⟨a, ha⟩ := h₁ a₀
  obtain ⟨b, hb⟩ := h₂ b₀
  change a.1.1 = a₀ at ha
  change b.1.2 = b₀ at hb
  let V := coupledTests (m := m) E₁ E₂ θ
  let F : V →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ :=
    (pairingMatrix c₁ e f).comp ((LinearMap.fst ℝ _ _).comp V.subtype)
  let G : V →ₗ[ℝ] Matrix (Fin l) (Fin l) ℂ :=
    (pairingMatrix c₂ v w).comp ((LinearMap.snd ℝ _ _).comp V.subtype)
  have hFa : (F a).det ≠ 0 := by
    change (pairingMatrix c₁ e f a.1.1).det ≠ 0
    rwa [ha]
  have hGb : (G b).det ≠ 0 := by
    change (pairingMatrix c₂ v w b.1.2).det ≠ 0
    rwa [hb]
  obtain ⟨t, ht₁, ht₂⟩ := common_nonsingular F G a b hFa hGb
  let φ : V := a + t • (b - a)
  let p₁ := φ.1.1
  let p₂ := φ.1.2
  have hp₁ : ContMDiff J Rr ∞ p₁.1 ∧ tsupport p₁.1 ⊆ E₁ := p₁.2
  have hp₂ : ContMDiff J Rr ∞ p₂.1 ∧ tsupport p₂.1 ⊆ E₂ := p₂.2
  have hp : ∀ x ∈ E₁, p₁.1 x = p₂.1 (θ x) := φ.2
  obtain ⟨_, c₁'⟩ := ℱ₁.exists_coeffs g₁ hA₁ (hq₁.add (continuous_memLp_top hp₁.1.continuous))
  obtain ⟨_, c₂'⟩ := ℱ₂.exists_coeffs g₂ hA₂ (hq₂.add (continuous_memLp_top hp₂.1.continuous))
  obtain ⟨ε₁, hε₁, hpert₁⟩ := small_dirichlet_perturbation hμ₁ c₁ hp₁.1.continuous c₁'
    (pairingMatrix_detects c₁ he' hfj p₁ ht₁ c₁')
  obtain ⟨ε₂, hε₂, hpert₂⟩ := small_dirichlet_perturbation hμ₂ c₂ hp₂.1.continuous c₂'
    (pairingMatrix_detects c₂ hv' hwj p₂ ht₂ c₂')
  let ε := min ε₁ ε₂ / 2
  have hε : 0 < ε := half_pos (lt_min hε₁ hε₂)
  have hε' : ε < min ε₁ ε₂ := half_lt_self (lt_min hε₁ hε₂)
  refine ⟨fun x => ε * p₁.1 x, fun x => ε * p₂.1 x, contMDiff_const.mul hp₁.1,
    (tsupport_mul_subset_right (f := fun _ => ε)).trans hp₁.2, contMDiff_const.mul hp₂.1,
    (tsupport_mul_subset_right (f := fun _ => ε)).trans hp₂.2,
    fun x hx => congrArg (ε * ·) (hp x hx), ?_, ?_⟩
  · simpa only [Complex.ofReal_mul] using hpert₁ ε hε (hε'.trans_le (min_le_left ..))
  · simpa only [Complex.ofReal_mul] using hpert₂ ε hε (hε'.trans_le (min_le_right ..))

/-- A smooth test supported inside one open cap transports to the other and can be
extended by zero. Compactness keeps its support away from the edge of the cap. -/
private theorem exists_cap_test_push {E₁ : Set M} {E₂ : Set N} {θ : M → N} {ψ : N → M}
    (hE₂ : IsOpen E₂) (hθ : ContMDiffOn J J ∞ θ E₁) (hψ : ContMDiffOn J J ∞ ψ E₂)
    (hθm : MapsTo θ E₁ E₂) (hψm : MapsTo ψ E₂ E₁)
    (hInv : LeftInvOn θ ψ E₂) (hη : capTests (m := m) E₁) :
    ∃ u : capTests (m := m) E₂, ∀ x ∈ E₂, u.1 x = hη.1 (ψ x) := by
  classical
  let η := hη.1
  obtain ⟨hηs, hηE⟩ : ContMDiff J Rr ∞ η ∧ tsupport η ⊆ E₁ := hη.2
  let K := θ '' tsupport η
  have hK : IsClosed K := (isClosed_tsupport η).isCompact.image_of_continuousOn
    (hθ.continuousOn.mono hηE) |>.isClosed
  have hKE : K ⊆ E₂ := image_subset_iff.2 (fun _ hx => hθm (hηE hx))
  let u := E₂.indicator (η ∘ ψ)
  have hzero (x : N) (hx : x ∉ K) : u x = 0 := by
    change E₂.indicator (η ∘ ψ) x = 0
    by_cases h : x ∈ E₂
    · rw [indicator_of_mem h]
      change η (ψ x) = 0
      exact image_eq_zero_of_notMem_tsupport (fun hh => hx ⟨ψ x, hh, hInv h⟩)
    · exact indicator_of_notMem h _
  have hu : ContMDiff J Rr ∞ u := by
    intro x
    by_cases hx : x ∈ E₂
    · have hp : ContMDiffOn J Rr ∞ (η ∘ ψ) E₂ :=
        (show ContMDiffOn J Rr ∞ η E₁ from hηs.contMDiffOn).comp hψ hψm
      refine ((hp x hx).contMDiffAt (hE₂.mem_nhds hx)).congr_of_eventuallyEq ?_
      exact mem_of_superset (hE₂.mem_nhds hx) (fun y hy => indicator_of_mem hy _)
    · have hxK : x ∉ K := fun h => hx (hKE h)
      exact contMDiffAt_const.congr_of_eventuallyEq (mem_of_superset
        (hK.isOpen_compl.mem_nhds hxK) (fun y hy => hzero y hy))
  have hsu : tsupport u ⊆ K := closure_minimal
    (fun x hx => by_contra fun hn => hx (hzero x hn)) hK
  exact ⟨⟨u, hu, hsu.trans hKE⟩, fun x hx => indicator_of_mem hx _⟩

/-- A perturbation supported inside the common cap makes both enlarged Dirichlet
operators injective. The two perturbations agree pointwise under the identification. -/
theorem exists_coupled_potential (hn : 2 ≤ dim)
    {E₁ : Set M} {E₂ : Set N} {θ : M → N} {ψ : N → M}
    (hE₁ : IsOpen E₁) (hn₁ : E₁.Nonempty) (hi₁ : E₁ ⊆ (J).interior M)
    (hE₂ : IsOpen E₂) (hn₂ : E₂.Nonempty) (hi₂ : E₂ ⊆ (J).interior N)
    (hθ : ContMDiffOn J J ∞ θ E₁) (hψ : ContMDiffOn J J ∞ ψ E₂)
    (hθm : MapsTo θ E₁ E₂) (hψm : MapsTo ψ E₂ E₁)
    (hL : LeftInvOn ψ θ E₁) (hR : LeftInvOn θ ψ E₂)
    {g₁ : Metric dim M} {g₂ : Metric dim N} {μ₁ : Measure M} {μ₂ : Measure N}
    (hμ₁ : MetricVolume g₁ μ₁) (hμ₂ : MetricVolume g₂ μ₂)
    {A₁ : Form dim M} {A₂ : Form dim N} (hA₁ : SmoothForm A₁) (hA₂ : SmoothForm A₂)
    {q₁ : M → ℂ} {q₂ : N → ℂ} (hq₁ : MemLp q₁ ⊤ μ₁) (hq₂ : MemLp q₂ ⊤ μ₂) :
    ∃ (η₁ : M → ℝ) (η₂ : N → ℝ),
      ContMDiff J Rr ∞ η₁ ∧ tsupport η₁ ⊆ E₁ ∧ ContMDiff J Rr ∞ η₂ ∧ tsupport η₂ ⊆ E₂ ∧
      (∀ x ∈ E₁, η₁ x = η₂ (θ x)) ∧
      DirichletInjective g₁ μ₁ A₁ (fun x => q₁ x + η₁ x) ∧
      DirichletInjective g₂ μ₂ A₂ (fun x => q₂ x + η₂ x) := by
  refine exists_coupled_potential_of_surjective hn hE₁ hn₁ hi₁ hE₂ hn₂ hi₂ ?_ ?_
    hμ₁ hμ₂ hA₁ hA₂ hq₁ hq₂
  · intro v
    obtain ⟨w, hw⟩ := exists_cap_test_push hE₂ hθ hψ hθm hψm hR v
    exact ⟨⟨⟨v, w⟩, fun x hx => ((hw _ (hθm hx)).trans (congrArg v.1 (hL hx))).symm⟩, rfl⟩
  · intro w
    obtain ⟨v, hv⟩ := exists_cap_test_push hE₁ hψ hθ hψm hθm hL w
    exact ⟨⟨⟨v, w⟩, hv⟩, rfl⟩

end LocalCalderon.Global.N2
