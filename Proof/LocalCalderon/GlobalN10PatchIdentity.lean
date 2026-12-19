module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalN10PointTrace
import TauCeti.Geometry.Manifold.Boundary.Invariance
import Mathlib

/-! # N10: determine the identification and input factor on the full observation patch -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Set MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace n) N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

private theorem diffeomorph_boundary (Φ : M ≃ₘ⟮J, J⟯ N) {x : M}
    (hx : x ∈ (J).boundary M) : Φ x ∈ (J).boundary N := by
  refine ((J).isBoundaryPoint_iff_not_isInteriorPoint _).2 fun hi => ?_
  exact ((J).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx
    ((Φ.toHomeomorph.isInteriorPoint_iff J x).1 hi)

/-- If transported admissible traces agree through both the measured map and the
enlarged diffeomorphism, local point tests force the maps to agree and the input
factor to be one on the whole measured patch. -/
theorem patch_identity_of_admissible_responses (hn : 2 ≤ n)
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {Γ : Set M} {Δ : Set N} (hΓ : Patch n Γ) {ι : M → N} (hι : PatchMap n Γ Δ ι)
    (Φ : M ≃ₘ⟮J, J⟯ N) (a : M → ℂ)
    (hresp : ∀ u Du h, SolutionWithTrace g μ Γ A q u Du h →
      ∃ l, TestTrace n Δ l ∧ EqOn h (l ∘ ι) Γ ∧
        ∀ x ∈ Γ, h x = a x * l (Φ x)) :
    EqOn Φ ι Γ ∧ EqOn a 1 Γ := by
  have h Φx : Φx ∈ (J).boundary N → ∀ {l : N → ℂ}, TestTrace n Δ l → l Φx ≠ 0 → Φx ∈ Δ := by
    intro hx l hl hne
    have hh : (⟨Φx, hx⟩ : (J).boundary N) ∈ tsupport (fun p : (J).boundary N => l p) :=
      subset_tsupport _ hne
    exact hl.2 hh
  have hmap (x : M) (hx : x ∈ Γ) : Φ x = ι x := by
    obtain ⟨u, Du, f, hf, hf₁⟩ := exists_point_trace hn hμ hA hq hΓ hx 1
    obtain ⟨l, hl, hmeas, hΦ⟩ := hresp u Du f hf
    have hnon : l (Φ x) ≠ 0 := by
      intro hz
      exact one_ne_zero (hf₁.symm.trans ((hΦ x hx).trans (by rw [hz, mul_zero])))
    have hxΔ := h (Φ x) (diffeomorph_boundary Φ (hΓ.2.1 hx)) hl hnon
    obtain ⟨y, hy, hyι⟩ := hι.1.surjOn hxΔ
    by_contra hne
    have hxy : x ≠ y := fun he => hne (hyι.symm.trans (congrArg ι he.symm))
    obtain ⟨v, Dv, f', hf', hf'₁, hzero⟩ := exists_point_trace_avoiding hn hμ hA hq hΓ
      (K := {y}) isClosed_singleton hx hxy 1
    obtain ⟨l', _, hmeas', hΦ'⟩ := hresp v Dv f' hf'
    have hyl : l' (Φ x) = 0 := by
      have he := hmeas' hy
      change f' y = l' (ι y) at he
      rw [hyι] at he
      exact he.symm.trans (hzero ⟨rfl, hΓ.2.1 hy⟩)
    exact one_ne_zero (hf'₁.symm.trans ((hΦ' x hx).trans (by rw [hyl, mul_zero])))
  refine ⟨hmap, fun x hx => ?_⟩
  obtain ⟨u, Du, f, hf, hf₁⟩ := exists_point_trace hn hμ hA hq hΓ hx 1
  obtain ⟨l, _, hmeas, hΦ⟩ := hresp u Du f hf
  have he := hmeas hx
  change f x = l (ι x) at he
  have hval : l (Φ x) = 1 := (congrArg l (hmap x hx)).trans (he.symm.trans hf₁)
  have hfinal := hf₁.symm.trans (hΦ x hx)
  rw [hval, mul_one] at hfinal
  exact hfinal.symm

end LocalCalderon.Global.N10
