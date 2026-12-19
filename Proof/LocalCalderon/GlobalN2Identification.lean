module

public import Proof.LocalCalderon.GlobalN2CommonCoords
import Mathlib

/-! # N2: smooth identification of the pushed cap and its seam -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N2

open Set Cap
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M N : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, Zt n × ℝ)

variable {Γ : Set M} {Δ : Set N} {p : M} {Θ : M → N} {O : Set M}
variable (D : CommonProductCharts (n := n) Γ Δ p Θ O)

def capMap : M → N := D.D₂.coord.symm ∘ D.D₁.coord

def capMapInv : N → M := D.D₁.coord.symm ∘ D.D₂.coord

theorem capMap_eq {x : M} (hx : x ∈ D.D₁.coord.source) : capMap D x = Θ x := by
  rw [capMap, D.inverse_eq, Function.comp_apply, Function.comp_apply, D.D₁.coord.left_inv hx]

theorem capMap_mem {x : M} (hx : x ∈ D.D₁.coord.source) :
    capMap D x ∈ D.D₂.coord.source :=
  D.D₂.coord.map_target (D.target_eq ▸ D.D₁.coord.map_source hx)

theorem capMapInv_mem {y : N} (hy : y ∈ D.D₂.coord.source) :
    capMapInv D y ∈ D.D₁.coord.source :=
  D.D₁.coord.map_target (D.target_eq.symm ▸ D.D₂.coord.map_source hy)

theorem capMap_coords {x : M} (hx : x ∈ D.D₁.coord.source) :
    D.D₂.coord (capMap D x) = D.D₁.coord x :=
  D.D₂.coord.right_inv (D.target_eq ▸ D.D₁.coord.map_source hx)

theorem capMapInv_coords {y : N} (hy : y ∈ D.D₂.coord.source) :
    D.D₁.coord (capMapInv D y) = D.D₂.coord y :=
  D.D₁.coord.right_inv (D.target_eq.symm ▸ D.D₂.coord.map_source hy)

theorem capMap_left : LeftInvOn (capMapInv D) (capMap D) D.D₁.coord.source := by
  intro x hx
  change D.D₁.coord.symm (D.D₂.coord (capMap D x)) = x
  rw [capMap_coords D hx, D.D₁.coord.left_inv hx]

theorem capMap_right : LeftInvOn (capMap D) (capMapInv D) D.D₂.coord.source := by
  intro y hy
  change D.D₂.coord.symm (D.D₁.coord (capMapInv D y)) = y
  rw [capMapInv_coords D hy, D.D₂.coord.left_inv hy]

theorem capMap_image : capMap D '' D.D₁.coord.source = D.D₂.coord.source := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact capMap_mem D hx
  · exact fun hy => ⟨capMapInv D y, capMapInv_mem D hy, capMap_right D hy⟩

theorem capMap_smooth : ContMDiffOn J J ∞ (capMap D) D.D₁.coord.source :=
  D.D₂.smooth_inverse.comp D.D₁.smooth fun _ hx => D.target_eq ▸ D.D₁.coord.map_source hx

theorem capMapInv_smooth : ContMDiffOn J J ∞ (capMapInv D) D.D₂.coord.source :=
  D.D₁.smooth_inverse.comp D.D₂.smooth fun _ hy => D.target_eq.symm ▸ D.D₂.coord.map_source hy

variable {z₀ : Zt n} (P : PairedCaps D.D₁ D.D₂ Γ Δ z₀)

theorem capMap_range (x : M) (hx : x ∈ D.D₁.coord.source) :
    x ∈ range P.left.cap.emb ↔ capMap D x ∈ range P.right.cap.emb := by
  rw [P.left.range_iff x hx, P.right.range_iff _ (capMap_mem D hx), capMap_coords D hx]

theorem pushedCap_target (A : ProductBoundaryChart n M) {b : Zt n → ℝ} {a : Zt n}
    {r : ℝ} (hb : ∀ z, 0 ≤ b z ∧ b z < r) (hball : {z | 0 < b z} = Metric.ball a r)
    (hbox : Metric.closedBall a r ×ˢ Icc (-r) r ⊆ A.ambient) :
    pushedCap b ⊆ A.coord.target := by
  intro z hz
  have hz' : 0 < z.2 ∧ z.2 < b z.1 := hz
  have hzB : z.1 ∈ Metric.ball a r := hball ▸ (hz'.1.trans hz'.2)
  have hr : 0 < r := hz'.1.trans (hz'.2.trans (hb z.1).2)
  rw [A.target_eq]
  exact ⟨hbox ⟨Metric.ball_subset_closedBall hzB,
    (neg_nonpos.mpr hr.le).trans hz'.1.le, (hz'.2.trans (hb z.1).2).le⟩, mem_univ _, hz'.1.le⟩

theorem capMap_cap : capMap D '' P.left.cap.E = P.right.cap.E := by
  have hP₁ := pushedCap_target D.D₁ P.height_bound P.height_support P.box_sub₁
  rw [P.left.cap_eq, P.right.cap_eq, image_image]
  apply image_congr
  intro y hy
  change D.D₂.coord.symm (D.D₁.coord (D.D₁.coord.symm y)) = D.D₂.coord.symm y
  rw [D.D₁.coord.right_inv (hP₁ hy)]

private theorem seam_target (A : ProductBoundaryChart n M) {a : Zt n} {r : ℝ} (hr : 0 < r)
    (hbox : Metric.closedBall a r ×ˢ Icc (-r) r ⊆ A.ambient) :
    Metric.ball a r ×ˢ ({0} : Set ℝ) ⊆ A.coord.target := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have ht₀ : t = 0 := ht
  subst t
  rw [A.target_eq]
  exact ⟨hbox ⟨Metric.ball_subset_closedBall hz, neg_nonpos.mpr hr.le, hr.le⟩, mem_univ _, le_rfl⟩

theorem capMap_patch {ι : M → N} (hΘΓ : EqOn Θ ι Γ) :
    P.right.cap.Γstar = ι '' P.left.cap.Γstar ∧
      ∀ x ∈ P.left.cap.Γstar, capMap D (P.left.cap.emb x) = P.right.cap.emb (ι x) := by
  have hP₁ := seam_target D.D₁ P.radius_pos P.box_sub₁
  have hP₂ := seam_target D.D₂ P.radius_pos P.box_sub₂
  have hp (x : M) (hx : x ∈ P.left.cap.Γstar) : x ∈ D.D₁.coord.source := by
    rw [P.left.patch_eq] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact D.D₁.coord.map_target (hP₁ hz)
  have hm (x : M) (hx : x ∈ P.left.cap.Γstar) : capMap D x = ι x :=
    (capMap_eq D (hp x hx)).trans (hΘΓ ((P.left.cap.Γstar_sub.trans P.left.cap.Γ₀_sub) hx))
  refine ⟨?_, ?_⟩
  · rw [← image_congr hm, P.left.patch_eq, P.right.patch_eq, image_image]
    symm
    apply image_congr
    intro y hy
    change D.D₂.coord.symm (D.D₁.coord (D.D₁.coord.symm y)) = D.D₂.coord.symm y
    rw [D.D₁.coord.right_inv (hP₁ hy)]
  · intro x hx
    have hx₁ := hp x hx
    have hx₂ : ι x ∈ D.D₂.coord.source := hm x hx ▸ capMap_mem D hx₁
    have hx₁' := (P.left.emb_mem x).2 hx₁
    have hx₂' := (P.right.emb_mem (ι x)).2 hx₂
    apply D.D₂.coord.injOn (capMap_mem D hx₁') hx₂'
    rw [capMap_coords D hx₁', P.left.emb_coord x hx₁, P.right.emb_coord (ι x) hx₂,
      ← hm x hx, capMap_coords D hx₁]

end LocalCalderon.Global.N2
