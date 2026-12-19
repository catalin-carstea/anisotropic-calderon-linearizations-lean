module

public import Proof.LocalCalderon.GlobalCap
import Mathlib

/-! # T13: choose the cap exterior to be the full interior complement -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n

/-- A cap covers every enlarged interior point outside the embedded manifold. -/
def CoversExterior {Γ : Set M} (c : Cap n Γ) : Prop :=
  c.E = (J).interior M \ range c.emb

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ n) ∞ M] in
theorem exterior_subset_closure {Γ : Set M} (c : Cap n Γ) :
    (J).interior M \ range c.emb ⊆ closure c.E := by
  intro x hx
  by_contra h
  have he : x ∈ c.emb '' (J).interior M := c.range_interior.symm ▸ ⟨hx.1, h⟩
  exact hx.2 ((image_subset_range _ _) he)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ n) ∞ M] in
theorem cap_subset_exterior {Γ : Set M} (c : Cap n Γ) :
    c.E ⊆ (J).interior M \ range c.emb := by
  intro x hx
  refine ⟨c.E_interior hx, ?_⟩
  intro hxr
  obtain ⟨p, hp⟩ := hxr
  by_cases hpi : p ∈ (J).interior M
  · have hx' : x ∈ c.emb '' (J).interior M := ⟨p, hpi, hp⟩
    rw [c.range_interior] at hx'
    exact hx'.2 (subset_closure hx)
  · have hpb : p ∈ (J).boundary M := (ModelWithCorners.compl_interior (I := J) (M := M)) ▸ hpi
    have hx' := c.boundary_image ⟨p, hpb, hp⟩
    rcases hx' with hxb | hxf
    · exact disjoint_left.mp (J).disjoint_interior_boundary (c.E_interior hx) hxb
    · exact hxf.2 (c.isOpen_E.interior_eq.symm ▸ hx)

/-- Enlarge the exterior set to the entire interior complement, keeping the embedding and its
attachment. The old exterior is connected and dense in this larger open set. -/
def withFullExterior {Γ : Set M} (c : Cap n Γ) : Cap n Γ := by
  let U := (J).interior M \ range c.emb
  have hC : closure U = closure c.E :=
    subset_antisymm (closure_minimal (exterior_subset_closure c) isClosed_closure)
      (closure_mono (cap_subset_exterior c))
  have hU : IsOpen U := ((J).isOpen_interior (M := M) (n := ∞) (by simp)).sdiff
    (isCompact_range c.smooth.continuous).isClosed
  have hbd : c.emb '' (J).boundary M ⊆ (J).boundary M ∪ frontier U := by
    rintro x ⟨y, hy, rfl⟩
    rcases c.boundary_image ⟨y, hy, rfl⟩ with hb | hf
    · exact Or.inl hb
    · exact Or.inr ⟨hC.symm ▸ hf.1, fun hi => (interior_subset hi).2 (mem_range_self y)⟩
  refine { c with
    E := U
    isOpen_E := hU
    isConnected_E := c.isConnected_E.subset_closure (cap_subset_exterior c) (exterior_subset_closure c)
    E_interior := sdiff_subset
    range_interior := ?_
    boundary_image := hbd
    seam := ?_ }
  · rw [hC]
    exact c.range_interior
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨hi, hf⟩ := c.seam ⟨y, hy, rfl⟩
    exact ⟨hi, hC.symm ▸ hf.1, fun hu => (interior_subset hu).2 (mem_range_self y)⟩

theorem withFullExterior_covers {Γ : Set M} (c : Cap n Γ) : c.withFullExterior.CoversExterior :=
  rfl

theorem exists_fullExterior {Γ : Set M} (hΓ : Patch n Γ) :
    ∃ c : Cap n Γ, c.CoversExterior := by
  obtain ⟨c⟩ := nonempty_cap hΓ
  exact ⟨c.withFullExterior, c.withFullExterior_covers⟩

end LocalCalderon.Global.Cap
