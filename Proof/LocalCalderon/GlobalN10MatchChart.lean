module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalN10LocalGauge
import Proof.LocalCalderon.GlobalN4Density
import Proof.LocalCalderon.GlobalPatchMetric
import TauCeti.Geometry.Manifold.Boundary.Invariance
import Mathlib

/-! # N10: use the extended match in the two coordinate patches -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory Matrix LocalCalderon.Thm21
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

def imagePatch (Φ : M ≃ₘ⟮J, J⟯ N) (d : CoordPatch n M) : CoordPatch n N where
  U := d.U
  zero_mem := d.zero_mem
  φ := Φ ∘ d.φ
  ψ := d.ψ ∘ Φ.symm
  smooth := Φ.contMDiff.comp_contMDiffOn d.smooth
  inv_smooth := by
    refine d.inv_smooth.comp Φ.symm.contMDiff.contMDiffOn ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (Φ.symm_apply_apply _).symm⟩
  left_inv := fun x hx => by
    change d.ψ (Φ.symm (Φ (d.φ x))) = x
    rw [Φ.symm_apply_apply, d.left_inv x hx]
  isOpen_image := by
    rw [image_comp]
    exact Φ.toHomeomorph.isOpenMap _ d.isOpen_image
  image_interior := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Φ.toHomeomorph.isInteriorPoint_iff J (d.φ x)).2
      (d.image_interior (mem_image_of_mem _ hx))

omit [IsManifold (𝓡∂ n) ∞ M] in
theorem read_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : CoordPatch n M) {u : M → F} (hu : ContMDiff J 𝓘(ℝ, F) ∞ u) :
    ContDiffOn ℝ ∞ (u ∘ d.φ) d.U :=
  contMDiffOn_iff_contDiffOn.1 (hu.comp_contMDiffOn d.smooth)

theorem density_of_eqOn_interior
    {g₁ : Metric n M} {g₂ : Metric n N} {A₁ : Form n M} {A₂ : Form n N}
    {q₁ : M → ℂ} {q₂ : N → ℂ} {Φ : M → N} {a b : M → ℂ}
    (h : DensityGaugeOn g₁ A₁ q₁ g₂ A₂ q₂ ((J).interior M) Φ a b)
    {Φ' : M → N} {a' b' : M → ℂ}
    (hΦ : EqOn Φ' Φ ((J).interior M)) (ha : EqOn a' a ((J).interior M))
    (hb : EqOn b' b ((J).interior M)) :
    DensityGaugeOn g₁ A₁ q₁ g₂ A₂ q₂ ((J).interior M) Φ' a' b' := by
  intro d hd u hu y hy
  have hΦev : Φ' ∘ d.φ =ᶠ[𝓝 y] Φ ∘ d.φ := by
    filter_upwards [d.U.isOpen.mem_nhds hy] with z hz
    exact hΦ (hd (mem_image_of_mem _ hz))
  have haev : (fun z => a' (d.φ z) * u z) =ᶠ[𝓝 y] (fun z => a (d.φ z) * u z) := by
    filter_upwards [d.U.isOpen.mem_nhds hy] with z hz
    rw [ha (hd (mem_image_of_mem _ hz))]
  rw [n4_magOp_app_congr (n4_pullMetric_congr hΦev g₂) (n4_pullForm_congr hΦev A₂)
    (hΦev.fun_comp q₂) EventuallyEq.rfl, hb (hd (mem_image_of_mem _ hy))]
  unfold patchOp
  rw [n4_magOp_app_congr EventuallyEq.rfl EventuallyEq.rfl EventuallyEq.rfl haev]
  exact h d hd u hu y hy

theorem chart_gauge (hn : 3 ≤ n) (d : CoordPatch n M)
    {g₁ : Metric n M} {g₂ : Metric n N} {A₁ : Form n M} {A₂ : Form n N}
    (hA₁ : SmoothForm A₁) (hA₂ : SmoothForm A₂)
    {q₁ : M → ℂ} {q₂ : N → ℂ} (Φ : M ≃ₘ⟮J, J⟯ N) {a b κ : M → ℂ} {c : M → ℝ}
    (ha : ContMDiff J Cc ∞ a) (hb : ContMDiff J Cc ∞ b)
    (hc : ContMDiff J Rr ∞ c) (hκ : ContMDiff J Cc ∞ κ)
    (hpos : ∀ x, 0 < c x ∧ κ x ≠ 0)
    (hf : ∀ x, a x = (c x : ℂ) * κ x ∧ b x = (c x : ℂ) / κ x)
    (h : DensityGaugeOn g₁ A₁ q₁ g₂ A₂ q₂ ((J).interior M) Φ a b) :
    ∀ y ∈ d.U,
      pullMetric g₂ (Φ ∘ d.φ) y =
        (c (d.φ y) ^ (4 / ((n : ℝ) - 2))) • pullMetric g₁ d.φ y ∧
      (∀ i, pullForm A₂ (Φ ∘ d.φ) y i = pullForm A₁ d.φ y i -
        Complex.I * (κ (d.φ y))⁻¹ * d1 (κ ∘ d.φ) i y) ∧
      (Jg (pullMetric g₂ (Φ ∘ d.φ)) y : ℂ) * q₂ (Φ (d.φ y)) =
        (c (d.φ y) : ℂ) *
          (-covDiv 0 (covFlux (pullMetric g₁ d.φ) 0 (fun z => (c (d.φ z) : ℂ))) y +
            (Jg (pullMetric g₁ d.φ) y : ℂ) * q₁ (d.φ y) * (c (d.φ y) : ℂ)) := by
  let d₂ := imagePatch Φ d
  exact matched_local_gauge hn d.U.isOpen (⟨GP.pullMetric_contDiffOn g₁ d, fun _ hy => GP.pullMetric_posDef g₁ d hy⟩)
    (⟨GP.pullMetric_contDiffOn g₂ d₂, fun _ hy => GP.pullMetric_posDef g₂ d₂ hy⟩) (GP.pullForm_contDiffOn d hA₁)
    (GP.pullForm_contDiffOn d₂ hA₂) (read_smooth d ha) (read_smooth d hb)
    (read_smooth d hc) (read_smooth d hκ) (fun y _ => (hpos (d.φ y)).1)
    (fun y _ => (hpos (d.φ y)).2) (fun y _ => hf (d.φ y)) (h d d.image_interior)

end LocalCalderon.Global.N10
