module

public import Proof.LocalCalderon.GlobalCapChart
import Proof.LocalCalderon.GlobalCapShift
import TauCeti.Geometry.Manifold.Boundary.Invariance
import Mathlib

/-! # N2: common product coordinates and compatible shifted caps -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Set Filter _root_.Metric Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M N : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, Zt n × ℝ)
local notation "H" => Set.prod (univ : Set (Zt n)) (Ici (0 : ℝ))

/-- Restrict the product chart to an open signed domain. Adapted from the earlier Calderón
formalization's restriction of a product boundary chart. -/
def restrictAmbient (D : ProductBoundaryChart n M)
    {W : Set (Zt n × ℝ)} (hW : IsOpen W) (hWD : W ⊆ D.ambient) :
    ProductBoundaryChart n M := by
  let c := D.coord
  let U := c.source ∩ c ⁻¹' W
  let V := W ∩ H
  have hV : V ⊆ c.target := D.target_eq.symm ▸ inter_subset_inter_left _ hWD
  let d : PartialEquiv M (Zt n × ℝ) :=
    { toFun := c
      invFun := c.symm
      source := U
      target := V
      map_source' := fun x hx => ⟨hx.2, (D.target_eq ▸ c.map_source hx.1 : _ ∈ D.ambient ∩ H).2⟩
      map_target' := fun x hx => ⟨c.map_target (hV hx), by
        change c (c.symm x) ∈ W
        rw [c.right_inv (hV hx)]
        exact hx.1⟩
      left_inv' := fun x hx => c.left_inv hx.1
      right_inv' := fun x hx => c.right_inv (hV hx) }
  have hU : IsOpen U := D.smooth.continuousOn.isOpen_inter_preimage D.open_source hW
  exact ⟨d, hU, W, hW, rfl, D.smooth.mono inter_subset_left, D.smooth_inverse.mono hV,
    fun x hx => D.interior_iff x hx.1⟩

theorem chart_height_at_boundary (D : ProductBoundaryChart n M) {x : M}
    (hx : x ∈ D.coord.source) (hb : x ∈ (J).boundary M) : (D.coord x).2 = 0 := by
  have hnn := (D.target_eq ▸ D.coord.map_source hx : D.coord x ∈ D.ambient ∩ H).2.2
  exact le_antisymm (le_of_not_gt fun h => ((J).isBoundaryPoint_iff_not_isInteriorPoint x).1 hb
    ((D.interior_iff x hx).2 h)) hnn

/-- The same signed product domain describes both sides after applying a smooth local
identification on the original, unshifted manifolds. -/
def pairedChart (D : ProductBoundaryChart n M)
    {O : Set M} {Θ : M → N} {Ψ : N → M}
    (hO : IsOpen O) (hDO : D.coord.source ⊆ O)
    (hΘ : ContMDiffOn J J ∞ Θ O) (hΘi : InjOn Θ O)
    (hImage : IsOpen (Θ '' O)) (hΨ : ContMDiffOn J J ∞ Ψ (Θ '' O))
    (hLeft : LeftInvOn Ψ Θ O) : ProductBoundaryChart n N := by
  let c := D.coord
  let U := Θ '' c.source
  have hR : LeftInvOn Θ Ψ (Θ '' O) := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg Θ (hLeft hx)
  have hU : U = (Θ '' O) ∩ Ψ ⁻¹' c.source := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hDO hx, rfl⟩, by change Ψ (Θ x) ∈ c.source; rwa [hLeft (hDO hx)]⟩
    · intro hy
      exact ⟨Ψ y, hy.2, hR hy.1⟩
  have hUo : IsOpen U := hU.symm ▸ hΨ.continuousOn.isOpen_inter_preimage hImage D.open_source
  have hΨm : MapsTo Ψ U c.source := fun _ hy => (hU ▸ hy).2
  have hUImage : U ⊆ Θ '' O := image_mono hDO
  have hΘInterior (x : M) (hx : x ∈ O) :
      x ∈ (J).interior M ↔ Θ x ∈ (J).interior N := by
    constructor
    · intro h
      exact hΘ.continuousOn.isInteriorPoint_of_injOn (I := J) (I' := J) rfl
        (hO.mem_nhds hx) hΘi h
    · intro h
      have hx' : Θ x ∈ Θ '' O := ⟨x, hx, rfl⟩
      have hΨi : InjOn Ψ (Θ '' O) := fun x₁ hx₁ x₂ hx₂ he =>
        (hR hx₁).symm.trans ((congrArg Θ he).trans (hR hx₂))
      have hh := hΨ.continuousOn.isInteriorPoint_of_injOn (I := J) (I' := J) rfl
        (hImage.mem_nhds hx') hΨi h
      rwa [hLeft hx] at hh
  let d : PartialEquiv N (Zt n × ℝ) :=
    { toFun := c ∘ Ψ
      invFun := Θ ∘ c.symm
      source := U
      target := c.target
      map_source' := fun y hy => c.map_source (hΨm hy)
      map_target' := fun z hz => ⟨c.symm z, c.map_target hz, rfl⟩
      left_inv' := fun y hy => by
        change Θ (c.symm (c (Ψ y))) = y
        rw [c.left_inv (hΨm hy), hR (hUImage hy)]
      right_inv' := fun z hz => by
        change c (Ψ (Θ (c.symm z))) = z
        rw [hLeft (hDO (c.map_target hz)), c.right_inv hz] }
  refine ⟨d, hUo, D.ambient, D.open_ambient, D.target_eq,
    D.smooth.comp (hΨ.mono hUImage) hΨm,
    hΘ.comp D.smooth_inverse (fun _ hz => hDO (c.map_target hz)), ?_⟩
  intro y hy
  have h := hΘInterior (Ψ y) (hDO (hΨm hy))
  rw [hR (hUImage hy)] at h
  exact h.symm.trans (D.interior_iff _ (hΨm hy))

/-- A cap and its coordinates inside the product chart used to shift the boundary. -/
structure ShiftedCapChart (D : ProductBoundaryChart n M) (Γ : Set M) (b : Zt n → ℝ)
    (e : (Zt n × ℝ) ≃ (Zt n × ℝ)) (z₀ : Zt n) (r : ℝ) where
  cap : Cap n Γ
  cap_eq : cap.E = D.coord.symm '' pushedCap b
  closure_sub : closure cap.E ⊆ D.coord.source
  patch_eq : cap.Γstar = D.coord.symm '' (ball z₀ r ×ˢ ({0} : Set ℝ))
  emb_mem : ∀ x, cap.emb x ∈ D.coord.source ↔ x ∈ D.coord.source
  emb_coord : ∀ x ∈ D.coord.source, D.coord (cap.emb x) = e (D.coord x)
  range_iff : ∀ y ∈ D.coord.source, y ∈ range cap.emb ↔ b (D.coord y).1 ≤ (D.coord y).2

/-- Shared vertical shift and coordinates for the two enlarged caps. -/
structure PairedCaps (D₁ : ProductBoundaryChart n M) (D₂ : ProductBoundaryChart n N)
    (Γ : Set M) (Δ : Set N) (z₀ : Zt n) where
  radius : ℝ
  radius_pos : 0 < radius
  height : Zt n → ℝ
  push : (Zt n × ℝ) ≃ (Zt n × ℝ)
  smooth_height : ContDiff ℝ ∞ height
  height_bound : ∀ z, 0 ≤ height z ∧ height z < radius
  height_support : {z | 0 < height z} = ball z₀ radius
  smooth_push : ContDiff ℝ ∞ push
  smooth_inv : ContDiff ℝ ∞ push.symm
  push_fixed : EqOn push id (ball z₀ radius ×ˢ Ioo (-radius) radius)ᶜ
  push_seam : ∀ z, push (z, 0) = (z, height z)
  push_tangential : ∀ p, (push p).1 = p.1
  push_boundary : ∀ z, push (z, -height z) = (z, 0)
  push_mono : ∀ z, StrictMono (fun t => (push (z, t)).2)
  box_sub₁ : closedBall z₀ radius ×ˢ Icc (-radius) radius ⊆ D₁.ambient
  box_sub₂ : closedBall z₀ radius ×ˢ Icc (-radius) radius ⊆ D₂.ambient
  left : ShiftedCapChart D₁ Γ height push z₀ radius
  right : ShiftedCapChart D₂ Δ height push z₀ radius

theorem exists_pairedCaps (D₁ : ProductBoundaryChart n M) (D₂ : ProductBoundaryChart n N)
    {Γ : Set M} {Δ : Set N} {z₀ : Zt n}
    (h₁ : (z₀, 0) ∈ D₁.ambient) (h₂ : (z₀, 0) ∈ D₂.ambient)
    (hΓ : ∀ x ∈ D₁.coord.source, (D₁.coord x).2 = 0 → x ∈ Γ)
    (hΔ : ∀ x ∈ D₂.coord.source, (D₂.coord x).2 = 0 → x ∈ Δ) :
    Nonempty (PairedCaps D₁ D₂ Γ Δ z₀) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp (D₁.open_ambient.inter D₂.open_ambient)
    (z₀, 0) ⟨h₁, h₂⟩
  let r := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hbox : closedBall z₀ r ×ˢ Icc (-r) r ⊆ D₁.ambient ∩ D₂.ambient := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    apply hρU
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact (max_le (Metric.mem_closedBall.mp hz) (abs_le.mpr ht)).trans_lt (half_lt_self hρ)
  obtain ⟨b, e, hb, hbnd, hbpos, he, hei, heId, hGraph, heH, heI, hT, hB, hM⟩ :=
    exists_small_vertical_cap_with_graph z₀ hr hr
  have hbox₁ := hbox.trans inter_subset_left
  have hbox₂ := hbox.trans inter_subset_right
  obtain ⟨c₁, hE₁, hcl₁, hΓ₁, hmem₁, hcoord₁, hRange₁⟩ :=
    exists_cap_of_vertical_with_coordinates D₁ z₀ hr hbox₁ (fun x hx h₀ _ => hΓ x hx h₀)
      b e hb hbnd hbpos he hei heId hGraph heH heI
  obtain ⟨c₂, hE₂, hcl₂, hΔ₂, hmem₂, hcoord₂, hRange₂⟩ :=
    exists_cap_of_vertical_with_coordinates D₂ z₀ hr hbox₂ (fun x hx h₀ _ => hΔ x hx h₀)
      b e hb hbnd hbpos he hei heId hGraph heH heI
  exact ⟨⟨r, hr, b, e, hb, hbnd, hbpos, he, hei, heId, hGraph, hT, hB, hM, hbox₁, hbox₂,
    ⟨c₁, hE₁, hcl₁, hΓ₁, hmem₁, hcoord₁, hRange₁⟩,
    ⟨c₂, hE₂, hcl₂, hΔ₂, hmem₂, hcoord₂, hRange₂⟩⟩⟩

end LocalCalderon.Global.N2
