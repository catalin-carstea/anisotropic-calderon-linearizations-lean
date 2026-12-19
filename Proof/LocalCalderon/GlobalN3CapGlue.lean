module

public import Proof.LocalCalderon.GlobalDefs
import Mathlib
import Proof.LocalCalderon.GlobalT13ExhaustiveCap
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

public section

noncomputable section
namespace LocalCalderon.Global.N3
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N]

local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

omit [T2Space M] in
/-- An identification defined on a neighborhood of the closed cap also identifies
the cap closures. -/
theorem image_closure_cap {E : Set M} {Ω : Set M} {θ : M → N}
    (hΩ : IsOpen Ω) (hE : closure E ⊆ Ω) (hθ : ContinuousOn θ Ω) :
    θ '' closure E = closure (θ '' E) := by
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_image (hθ.continuousAt (hΩ.mem_nhds (hE hx))) hx
  · have hclosed : IsClosed (θ '' closure E) :=
      (isClosed_closure.isCompact.image_of_continuousOn (hθ.mono hE)).isClosed
    exact closure_minimal (image_mono subset_closure) hclosed

omit [T2Space M] [CompactSpace M] in
/-- Smooth data on a neighborhood of a compact set admit a globally smooth extension
that equals the given data throughout a smaller neighborhood. -/
theorem smooth_extension_near_compact {K Ω : Set N} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {u : N → ℂ} (hu : ContMDiffOn J Cc ∞ u Ω) :
    ∃ w : N → ℂ, ContMDiff J Cc ∞ w ∧ w =ᶠ[𝓝ˢ K] u ∧ tsupport w ⊆ Ω ∧ ∀ x, u x = 0 → w x = 0 := by
  obtain ⟨χ, hχ, hχK, _, hχΩ, _⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset J hΩ hKΩ
  let w : N → ℂ := fun x => (χ x : ℂ) * u x
  refine ⟨w, ?_, ?_, ?_, fun x hx => by simp [w, hx]⟩
  · intro x
    by_cases hx : x ∈ Ω
    · have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ => z.1 * z.2) := contDiff_mul
      have hχc : ContMDiff J Cc ∞ (fun y => (χ y : ℂ)) :=
        Complex.ofRealCLM.contDiff.contMDiff.comp hχ
      exact hm.comp_contMDiffAt (hχc.contMDiffAt.prodMk_space
        ((hu x hx).contMDiffAt (hΩ.mem_nhds hx)))
    · have hn : x ∉ tsupport χ := fun h => hx (hχΩ h)
      apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      change (χ y : ℂ) * u y = 0
      simp [hy]
  · filter_upwards [hχK] with x hx
    change (χ x : ℂ) * u x = u x
    simp [hx]
  · refine (closure_mono (show Function.support w ⊆ Function.support χ from ?_)).trans hχΩ
    intro x hx
    show χ x ≠ 0
    intro hχ₀
    exact hx (by simp [w, hχ₀])

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N] in
@[expose] def nbhdDiffeomorph {θ : M → N} {ψ : N → M} {Ω : Set M}
    (hΩ : IsOpen Ω) (hθ : ContMDiffOn J J ∞ θ Ω)
    (hΩ' : IsOpen (θ '' Ω)) (hψ : ContMDiffOn J J ∞ ψ (θ '' Ω))
    (hinv : LeftInvOn ψ θ Ω) : PartialDiffeomorph J J M N ∞ where
  toFun := θ
  invFun := ψ
  source := Ω
  target := θ '' Ω
  map_source' := fun _ hx => mem_image_of_mem _ hx
  map_target' := by rintro _ ⟨x, hx, rfl⟩; simpa [hinv hx] using hx
  left_inv' := hinv
  right_inv' := by rintro _ ⟨x, hx, rfl⟩; rw [hinv hx]
  open_source := hΩ
  open_target := hΩ'
  contMDiffOn_toFun := hθ
  contMDiffOn_invFun := hψ

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N]
  [T2Space M] [CompactSpace M] [T2Space N] in
theorem localDiffeomorphAt_of_nbhd {θ : M → N} {ψ : N → M} {Ω : Set M}
    (hΩ : IsOpen Ω) (hθ : ContMDiffOn J J ∞ θ Ω)
    (hΩ' : IsOpen (θ '' Ω)) (hψ : ContMDiffOn J J ∞ ψ (θ '' Ω))
    (hinv : LeftInvOn ψ θ Ω) {x : M} (hx : x ∈ Ω) :
    IsLocalDiffeomorphAt J J ∞ θ x :=
  PartialDiffeomorph.isLocalDiffeomorphAt J J ∞ (nbhdDiffeomorph hΩ hθ hΩ' hψ hinv) hx

omit [T2Space M] [CompactSpace M] [T2Space N] in
/-- Apply a partial diffeomorphism to an interior coordinate patch within its source. -/
@[expose] def transportPatch (e : PartialDiffeomorph J J M N ∞) (c : CoordPatch n M)
    (hc : c.φ '' c.U ⊆ e.source) : CoordPatch n N where
  U := c.U
  zero_mem := c.zero_mem
  φ := e ∘ c.φ
  ψ := c.ψ ∘ e.invFun
  smooth := e.contMDiffOn_toFun.comp c.smooth (fun _ hx => hc (mem_image_of_mem _ hx))
  inv_smooth := by
    rw [image_comp]
    refine c.inv_smooth.comp (e.contMDiffOn_invFun.mono (image_mono hc |>.trans ?_)) ?_
    · exact e.mapsTo.image_subset
    · rintro _ ⟨x, hx, rfl⟩
      change e.invFun (e.toFun x) ∈ c.φ '' c.U
      have he : e.invFun (e.toFun x) = x := e.left_inv (hc hx)
      rwa [he]
  left_inv := fun x hx => by
    change c.ψ (e.invFun (e.toFun (c.φ x))) = x
    have he : e.invFun (e.toFun (c.φ x)) = c.φ x := e.left_inv (hc (mem_image_of_mem _ hx))
    rw [he, c.left_inv x hx]
  isOpen_image := by
    rw [image_comp]
    exact e.toOpenPartialHomeomorph.isOpen_image_of_subset_source c.isOpen_image hc
  image_interior := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((PartialDiffeomorph.isLocalDiffeomorphAt J J ∞ e
      (hc (mem_image_of_mem _ hx))).isInteriorPoint_iff (by simp)).1
      (c.image_interior (mem_image_of_mem _ hx))

omit [T2Space M] [CompactSpace M] [T2Space N] in
theorem interior_iff_of_nbhd {θ : M → N} {ψ : N → M} {Ω : Set M}
    (hΩ : IsOpen Ω) (hθ : ContMDiffOn J J ∞ θ Ω)
    (hΩ' : IsOpen (θ '' Ω)) (hψ : ContMDiffOn J J ∞ ψ (θ '' Ω))
    (hinv : LeftInvOn ψ θ Ω) {x : M} (hx : x ∈ Ω) :
    x ∈ (J).interior M ↔ θ x ∈ (J).interior N :=
  (localDiffeomorphAt_of_nbhd hΩ hθ hΩ' hψ hinv hx).isInteriorPoint_iff (by simp)

variable [CompactSpace N] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M]
  [MeasurableSpace N] [BorelSpace N] [ConnectedSpace N]

omit [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
/-- On the interior of the enlarged manifold the image of the old boundary consists
exactly of its attached seam. -/
theorem Cap_interior_boundary_image {Γ : Set M} (c : Cap n Γ) :
    c.emb '' (J).boundary M ∩ (J).interior M = c.emb '' c.Γstar := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hiy⟩
    by_cases h : y ∈ c.Γstar
    · exact ⟨y, h, rfl⟩
    · exact False.elim (disjoint_left.mp (J).disjoint_interior_boundary
        (c.fixed y hy h ▸ hiy) hy)
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, c.patch_Γstar.2.1 hy, rfl⟩, (c.seam (mem_image_of_mem _ hy)).1⟩

omit [T2Space M] [CompactSpace N] [BorelSpace M] [ConnectedSpace M] [BorelSpace N] [ConnectedSpace N] in
/-- The cap identification maps the entire exterior, including any points omitted
by the chosen open cap whose closure is used in the embedding condition. -/
theorem image_fullExterior
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') :
    S.θ '' ((J).interior M \ range S.c₁.emb) = (J).interior N \ range S.c₂.emb := by
  obtain ⟨Ω, hΩ, hE, hθ, hθi, hΩ', hψ, hInv, hOld, hCap⟩ := S.θ_nbhd
  have hcl := image_closure_cap hΩ hE hθ.continuousOn
  rw [hCap] at hcl
  have hinter {x : M} (hx : x ∈ Ω) := interior_iff_of_nbhd hΩ hθ hΩ' hψ hInv hx
  apply subset_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hxC := Cap.exterior_subset_closure S.c₁ hx
    have hyI := (hinter (hE hxC)).mp hx.1
    refine ⟨hyI, ?_⟩
    rintro ⟨y, hy⟩
    have hyC : S.θ x ∈ closure S.c₂.E := hcl ▸ mem_image_of_mem _ hxC
    have hyB : y ∈ (J).boundary N := by
      by_contra hyB
      have hyI' : y ∈ (J).interior N := by
        rw [← ModelWithCorners.compl_boundary]
        exact hyB
      have hm : S.θ x ∈ S.c₂.emb '' (J).interior N := ⟨y, hyI', hy⟩
      rw [S.c₂.range_interior] at hm
      exact hm.2 hyC
    have hs : S.θ x ∈ S.c₂.emb '' S.c₂.Γstar := by
      rw [← Cap_interior_boundary_image]
      exact ⟨⟨y, hyB, hy⟩, hyI⟩
    obtain ⟨y', hy', he'⟩ := hs
    rw [S.seam.1] at hy'
    obtain ⟨z, hz, rfl⟩ := hy'
    have hzC := (S.c₁.seam (mem_image_of_mem _ hz)).2.1
    have he := hθi (hE hzC) (hE hxC) ((S.seam.2 z hz).trans he')
    exact hx.2 ⟨z, he⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ : y ∈ S.θ '' closure S.c₁.E :=
      hcl.symm ▸ Cap.exterior_subset_closure S.c₂ hy
    refine ⟨x, ⟨(hinter (hE hx)).mpr hy.1, ?_⟩, rfl⟩
    exact fun hxR => hy.2 (hOld ⟨x, ⟨hE hx, hxR⟩, rfl⟩)

omit [BorelSpace M] [ConnectedSpace M] [BorelSpace N] [ConnectedSpace N] in
/-- With the cutoff equal to one around the cap closure, a transported Dirichlet
test still vanishes on the original exterior boundary. -/
theorem exists_transferred_dirichlet_tests
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {U : M → ℂ} {V : N → ℂ}
    (hU : ContMDiff J Cc ∞ U) (hU0 : EqOn U 0 ((J).boundary M))
    (hV : ContMDiff J Cc ∞ V) (hV0 : EqOn V 0 ((J).boundary N)) :
    ∃ (a : M → ℂ) (b : N → ℂ), ContMDiff J Cc ∞ a ∧ ContMDiff J Cc ∞ b ∧
      EqOn a 0 ((J).boundary M) ∧ EqOn b 0 ((J).boundary N) ∧
      a =ᶠ[𝓝ˢ (closure S.c₁.E)] V ∘ S.θ ∧ b =ᶠ[𝓝ˢ (closure S.c₂.E)] U ∘ S.θinv := by
  obtain ⟨Ω, hΩ, hE, hθ, _, hΩ', hψ, hInv, _, hCap⟩ := S.θ_nbhd
  have hcl := image_closure_cap hΩ hE hθ.continuousOn
  rw [hCap] at hcl
  have hE' : closure S.c₂.E ⊆ S.θ '' Ω := hcl ▸ image_mono hE
  obtain ⟨a, ha, hac, has, ha0⟩ := smooth_extension_near_compact
    (isClosed_closure (s := S.c₁.E)).isCompact hΩ hE (hV.comp_contMDiffOn hθ)
  obtain ⟨b, hb, hbc, hbs, hb0⟩ := smooth_extension_near_compact
    (isClosed_closure (s := S.c₂.E)).isCompact hΩ' hE' (hU.comp_contMDiffOn hψ)
  refine ⟨a, b, ha, hb, ?_, ?_, hac, hbc⟩
  · intro x hx
    by_cases hxΩ : x ∈ Ω
    · have hθx : S.θ x ∈ (J).boundary N :=
        (localDiffeomorphAt_of_nbhd hΩ hθ hΩ' hψ hInv hxΩ).isBoundaryPoint_iff (by simp) |>.mp hx
      have : V (S.θ x) = 0 := hV0 hθx
      exact ha0 x this
    · exact image_eq_zero_of_notMem_tsupport (fun h => hxΩ (has h))
  · intro y hy
    by_cases hyΩ : y ∈ S.θ '' Ω
    · obtain ⟨x, hx, rfl⟩ := hyΩ
      have hxB : x ∈ (J).boundary M :=
        (localDiffeomorphAt_of_nbhd hΩ hθ hΩ' hψ hInv hx).isBoundaryPoint_iff (by simp) |>.mpr hy
      have : U (S.θinv (S.θ x)) = 0 := by rw [hInv hx]; exact hU0 hxB
      exact hb0 (S.θ x) this
    · exact image_eq_zero_of_notMem_tsupport (fun h => hyΩ (hbs h))

end LocalCalderon.Global.N3
