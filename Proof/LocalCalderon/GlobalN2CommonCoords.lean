module

public import Proof.LocalCalderon.GlobalN2PairedCharts
import Mathlib

/-! # N2: the common patch and the cap identification -/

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
local notation "H" => Set.prod (univ : Set (Zt n)) (Ici (0 : ℝ))

/-- A common neighborhood of a measured boundary point, in a preferred chart on the first
manifold and the corresponding collar chart on the second manifold. -/
structure CommonProductCharts (Γ : Set M) (Δ : Set N) (p : M) (Θ : M → N) (O : Set M) where
  D₁ : ProductBoundaryChart n M
  D₂ : ProductBoundaryChart n N
  center_source : p ∈ D₁.coord.source
  source_sub : D₁.coord.source ⊆ O
  source_image : D₂.coord.source = Θ '' D₁.coord.source
  ambient_eq : D₁.ambient = D₂.ambient
  native_source : D₁.coord.source ⊆ (extChartAt J p).source
  native_coords : (D₁.coord : M → Zt n × ℝ) = (productChartAt p).coord
  native_inverse : (D₁.coord.symm : Zt n × ℝ → M) = (productChartAt p).coord.symm
  inverse_eq : (D₂.coord.symm : Zt n × ℝ → N) = Θ ∘ D₁.coord.symm
  footprint₁ : ∀ x ∈ D₁.coord.source, (D₁.coord x).2 = 0 → x ∈ Γ
  footprint₂ : ∀ y ∈ D₂.coord.source, (D₂.coord y).2 = 0 → y ∈ Δ

/-- Shrink a preferred chart so that the collar identification is available throughout and both
boundary footprints lie within the observed patches. -/
theorem exists_common_product_charts {Γ : Set M} {Δ : Set N} {ι Θ : M → N}
    (hΓ : Patch n Γ) (hι : PatchMap n Γ Δ ι)
    {p : M} (hp : p ∈ Γ) {O : Set M} (hO : IsOpen O) (hΓO : Γ ⊆ O)
    (hΘ : ContMDiffOn J J ∞ Θ O) (hΘi : InjOn Θ O) (hImage : IsOpen (Θ '' O))
    {Ψ : N → M} (hΨ : ContMDiffOn J J ∞ Ψ (Θ '' O)) (hLeft : LeftInvOn Ψ Θ O)
    (hΘΓ : EqOn Θ ι Γ) : Nonempty (CommonProductCharts (n := n) Γ Δ p Θ O) := by
  let D := productChartAt (n := n) p
  have hpD : p ∈ D.coord.source := by
    change p ∈ ((extChartAt J p).trans (splitL n).toEquiv.toPartialEquiv).source
    rw [PartialEquiv.trans_source]
    exact ⟨mem_extChartAt_source p, mem_univ _⟩
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.mp hΓ.2.2
  have hpV : p ∈ V := by
    change (⟨p, hΓ.2.1 hp⟩ : (J).boundary M) ∈ Subtype.val ⁻¹' V
    rw [hV]
    exact hp
  let a := D.coord p
  have ha := D.coord.map_source hpD
  have haO : a ∈ D.ambient := (D.target_eq ▸ ha : a ∈ D.ambient ∩ H).1
  have hU := D.smooth_inverse.continuousOn a ha
  have hpa : D.coord.symm a ∈ O ∩ V := by
    change D.coord.symm (D.coord p) ∈ O ∩ V
    rw [D.coord.left_inv hpD]
    exact ⟨hΓO hp, hpV⟩
  have hna : O ∩ V ∈ 𝓝 (D.coord.symm a) := (hO.inter hVo).mem_nhds hpa
  obtain ⟨U, hUo, hUa⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hU.preimage_mem_nhdsWithin hna)
  obtain ⟨W, hWU, hWo, haW⟩ := _root_.mem_nhds_iff.mp hUo
  let W₀ := W ∩ D.ambient
  have hW₀o := hWo.inter D.open_ambient
  let D₁ := restrictAmbient D hW₀o inter_subset_right
  have hp₁ : p ∈ D₁.coord.source := ⟨hpD, haW, haO⟩
  have hInvV (x : M) (hx : x ∈ D₁.coord.source) : x ∈ O ∩ V := by
    change x ∈ D.coord.source ∩ D.coord ⁻¹' W₀ at hx
    have hh := hUa ⟨hWU hx.2.1, D.coord.map_source hx.1⟩
    change D.coord.symm (D.coord x) ∈ O ∩ V at hh
    rwa [D.coord.left_inv hx.1] at hh
  have h₁O : D₁.coord.source ⊆ O := fun x hx => (hInvV x hx).1
  let D₂ := pairedChart D₁ hO h₁O hΘ hΘi hImage hΨ hLeft
  have hF₁ (x : M) (hx : x ∈ D₁.coord.source) (h₀ : (D₁.coord x).2 = 0) : x ∈ Γ := by
    have hb : x ∈ (J).boundary M := ((J).isBoundaryPoint_iff_not_isInteriorPoint x).2
      (fun hi => ((D₁.interior_iff x hx).mp hi).ne' h₀)
    have hh : (⟨x, hb⟩ : (J).boundary M) ∈ Subtype.val ⁻¹' V := (hInvV x hx).2
    rwa [hV] at hh
  have h_native : D₁.coord.source ⊆ (extChartAt J p).source := by
    intro x hx
    have hh : x ∈ ((extChartAt J p).trans (splitL n).toEquiv.toPartialEquiv).source := hx.1
    rw [PartialEquiv.trans_source] at hh
    exact hh.1
  refine ⟨⟨D₁, D₂, hp₁, h₁O, rfl, rfl, h_native, rfl, rfl, rfl, hF₁, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ hy
  change (D₁.coord (Ψ (Θ x))).2 = 0 at hy
  rw [hLeft (h₁O hx)] at hy
  rw [hΘΓ (hF₁ x hx hy)]
  exact hι.1.mapsTo (hF₁ x hx hy)

theorem CommonProductCharts.target_eq {Γ : Set M} {Δ : Set N} {p : M} {Θ : M → N} {O : Set M}
    (D : CommonProductCharts (n := n) Γ Δ p Θ O) : D.D₁.coord.target = D.D₂.coord.target := by
  rw [D.D₁.target_eq, D.D₂.target_eq, D.ambient_eq]

theorem CommonProductCharts.coord_eq {Γ : Set M} {Δ : Set N} {p : M} {Θ : M → N} {O : Set M}
    (D : CommonProductCharts (n := n) Γ Δ p Θ O) {x : M} (hx : x ∈ D.D₁.coord.source) :
    D.D₂.coord (Θ x) = D.D₁.coord x := by
  have hf : D.D₂.coord.symm (D.D₁.coord x) = Θ x := by
    rw [D.inverse_eq, Function.comp_apply, D.D₁.coord.left_inv hx]
  rw [← hf, D.D₂.coord.right_inv (D.target_eq ▸ D.D₁.coord.map_source hx)]

/-- The common product charts can be restricted to any smaller signed neighborhood
containing the base point. -/
def CommonProductCharts.restrict {Γ : Set M} {Δ : Set N} {p : M} {Θ : M → N} {O : Set M}
    (D : CommonProductCharts (n := n) Γ Δ p Θ O) {W : Set (Zt n × ℝ)}
    (hW : IsOpen W) (hW₁ : W ⊆ D.D₁.ambient) (hp : D.D₁.coord p ∈ W) :
    CommonProductCharts (n := n) Γ Δ p Θ O where
  D₁ := restrictAmbient D.D₁ hW hW₁
  D₂ := restrictAmbient D.D₂ hW (D.ambient_eq ▸ hW₁)
  center_source := ⟨D.center_source, hp⟩
  source_sub := fun _ hx => D.source_sub hx.1
  source_image := by
    change D.D₂.coord.source ∩ D.D₂.coord ⁻¹' W = Θ '' (D.D₁.coord.source ∩ D.D₁.coord ⁻¹' W)
    ext y
    constructor
    · rintro ⟨hy, hw⟩
      rw [D.source_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      change D.D₂.coord (Θ x) ∈ W at hw
      rwa [D.coord_eq hx] at hw
    · rintro ⟨x, ⟨hx, hw⟩, rfl⟩
      refine ⟨D.source_image.symm ▸ (show Θ x ∈ Θ '' D.D₁.coord.source from ⟨x, hx, rfl⟩), ?_⟩
      change D.D₂.coord (Θ x) ∈ W
      rwa [D.coord_eq hx]
  ambient_eq := rfl
  native_source := fun _ hx => D.native_source hx.1
  native_coords := D.native_coords
  native_inverse := D.native_inverse
  inverse_eq := D.inverse_eq
  footprint₁ := fun _ hx => D.footprint₁ _ hx.1
  footprint₂ := fun _ hx => D.footprint₂ _ hx.1

end LocalCalderon.Global.N2
