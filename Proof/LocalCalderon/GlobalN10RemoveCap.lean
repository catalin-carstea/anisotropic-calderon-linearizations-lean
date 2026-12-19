module

public import Proof.LocalCalderon.GlobalDefs
import TauCeti.Geometry.Manifold.Boundary.Invariance
import Mathlib

/-! # N10: remove the common cap from an enlarged diffeomorphism -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set Topology
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
  {M N : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n

private theorem closure_embInterior {Γ : Set M} (c : Cap n Γ) :
    closure (c.emb '' (J).interior M) = range c.emb := by
  refine le_antisymm (closure_minimal (image_subset_range _ _)
    (isCompact_range c.smooth.continuous).isClosed) ?_
  have h := image_closure_subset_closure_image (s := (J).interior M) c.smooth.continuous
  rw [((J).dense_interior_of_finiteDimensional (M := M)).closure_eq, image_univ] at h
  exact h

private theorem image_interior (Φ : M ≃ₘ⟮J, J⟯ N) :
    Φ '' (J).interior M = (J).interior N := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (Φ.toHomeomorph.isInteriorPoint_iff J y).2 hy
  · intro hx
    refine ⟨Φ.symm x, (Φ.toHomeomorph.isInteriorPoint_iff J (Φ.symm x)).1 ?_, Φ.apply_symm_apply x⟩
    rwa [show Φ.toHomeomorph (Φ.symm x) = x from Φ.apply_symm_apply x]

/-- An enlarged diffeomorphism that identifies the open caps restricts to the original
manifolds. The commutative square identifies the exact restriction and its derivatives. -/
theorem exists_remove_cap {Γ : Set M} {Δ : Set N} (c₁ : Cap n Γ) (c₂ : Cap n Δ)
    (Φ : M ≃ₘ⟮J, J⟯ N) (hE : Φ '' c₁.E = c₂.E) :
    ∃ F : M ≃ₘ⟮J, J⟯ N, ∀ x, c₂.emb (F x) = Φ (c₁.emb x) := by
  have hcl : Φ '' closure c₁.E = closure c₂.E := by
    change Φ.toHomeomorph '' closure c₁.E = closure c₂.E
    rw [Φ.toHomeomorph.image_closure]
    change closure (Φ '' c₁.E) = _
    rw [hE]
  have hEmbInt : Φ '' (c₁.emb '' (J).interior M) = c₂.emb '' (J).interior N := by
    rw [c₁.range_interior, c₂.range_interior,
      Set.image_sdiff (f := (Φ : M → N)) Φ.injective, image_interior Φ, hcl]
  have hR : Φ '' range c₁.emb = range c₂.emb := by
    rw [← closure_embInterior c₁, ← closure_embInterior c₂]
    change Φ.toHomeomorph '' closure (c₁.emb '' (J).interior M) = _
    rw [Φ.toHomeomorph.image_closure]
    change closure (Φ '' (c₁.emb '' (J).interior M)) = _
    rw [hEmbInt]
  let f : M → N := c₂.inv ∘ Φ ∘ c₁.emb
  let g : N → M := c₁.inv ∘ Φ.symm ∘ c₂.emb
  have hfM (x : M) : Φ (c₁.emb x) ∈ range c₂.emb :=
    hR ▸ mem_image_of_mem Φ (mem_range_self x)
  have hgM (y : N) : Φ.symm (c₂.emb y) ∈ range c₁.emb := by
    have hy : c₂.emb y ∈ Φ '' range c₁.emb := hR.symm ▸ mem_range_self y
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy, Φ.symm_apply_apply]
    exact hx
  have hfE (x : M) : c₂.emb (f x) = Φ (c₁.emb x) := by
    obtain ⟨y, hy⟩ := hfM x
    change c₂.emb (c₂.inv (Φ (c₁.emb x))) = Φ (c₁.emb x)
    rw [← hy, c₂.left_inv y]
  have hgE (y : N) : c₁.emb (g y) = Φ.symm (c₂.emb y) := by
    obtain ⟨x, hx⟩ := hgM y
    change c₁.emb (c₁.inv (Φ.symm (c₂.emb y))) = Φ.symm (c₂.emb y)
    rw [← hx, c₁.left_inv x]
  have hfg : Function.LeftInverse g f := by
    intro x
    change c₁.inv (Φ.symm (c₂.emb (f x))) = x
    rw [hfE, Φ.symm_apply_apply, c₁.left_inv]
  have hgf : Function.RightInverse g f := by
    intro y
    change c₂.inv (Φ (c₁.emb (g y))) = y
    rw [hgE, Φ.apply_symm_apply, c₂.left_inv]
  have hf : ContMDiff J J ∞ f := c₂.inv_smooth.comp_contMDiff (Φ.contMDiff.comp c₁.smooth) hfM
  have hg : ContMDiff J J ∞ g := c₁.inv_smooth.comp_contMDiff (Φ.symm.contMDiff.comp c₂.smooth) hgM
  exact ⟨⟨⟨f, g, hfg, hgf⟩, hf, hg⟩, hfE⟩

private theorem eqOn_closure_local {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {s U : Set X} {f g : X → Y} (hU : closure s ⊆ U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (he : EqOn f g s) : EqOn f g (closure s) := by
  let S : Set U := Subtype.val ⁻¹' s
  have himg : Subtype.val '' S = s :=
    image_preimage_eq_of_subset fun x hx => ⟨⟨x, hU (subset_closure hx)⟩, rfl⟩
  have hcl : closure S = Subtype.val ⁻¹' closure s := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, himg]
  have h' : EqOn (f ∘ (Subtype.val : U → X)) (g ∘ Subtype.val) S := fun x hx => he hx
  intro x hx
  exact (h'.closure hf.domRestrict hg.domRestrict) (hcl.symm ▸ (show (⟨x, hU hx⟩ : U) ∈
    Subtype.val ⁻¹' closure s from hx))

/-- The restricted diffeomorphism agrees with the measured identification on the seam. -/
theorem remove_cap_identifies_seam
    [MeasurableSpace M] [MeasurableSpace N]
    {g₀ : Metric n M} {g₀' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A₀ : Form n M} {A₀' : Form n N} {q₀ : M → ℂ} {q₀' : N → ℂ}
    (S : PreEnlarged n g₀ g₀' Γ Δ ι A₀ A₀' q₀ q₀') (Φ : M ≃ₘ⟮J, J⟯ N)
    (hΘ : EqOn Φ S.θ S.c₁.E) :
    ∃ F : M ≃ₘ⟮J, J⟯ N, (∀ x, S.c₂.emb (F x) = Φ (S.c₁.emb x)) ∧ EqOn F ι S.c₁.Γstar := by
  obtain ⟨U, hU, hE, hθ, _, _, _, _, _, hcap⟩ := S.θ_nbhd
  have hImg : Φ '' S.c₁.E = S.c₂.E := hΘ.image_eq.trans hcap
  obtain ⟨F, hF⟩ := exists_remove_cap S.c₁ S.c₂ Φ hImg
  have hCl := eqOn_closure_local hE Φ.continuous.continuousOn hθ.continuousOn hΘ
  refine ⟨F, hF, fun x hx => ?_⟩
  apply S.c₂.left_inv.injective
  rw [hF]
  have hc : S.c₁.emb x ∈ closure S.c₁.E := frontier_subset_closure
    (S.c₁.seam (mem_image_of_mem _ hx)).2
  exact (hCl hc).trans (S.seam.2 x hx)

end LocalCalderon.Global.N10
