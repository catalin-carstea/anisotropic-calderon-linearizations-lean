module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalCapVertical
public import Proof.LocalCalderon.GlobalCapChart
public import Proof.LocalCalderon.GlobalCapShift
import Mathlib

/-! # C1: existence of the cap (cited, OAI Prop. 2.2)

Adapted from the construction of calderon-theorem-1-1 `CapShift`/`exists_capShift` (earlier
project): a vertical push supported in a small cylinder of a product boundary chart. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.Cap
open Set Filter _root_.Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

theorem nonempty_cap {Γ : Set M} (hΓ : Patch n Γ) : Nonempty (Cap n Γ) := by
  obtain ⟨⟨p, hp⟩, hΓb, hΓo⟩ := hΓ
  let D := productChartAt (n := n) (M := M) p
  have hps : p ∈ D.coord.source := by
    change p ∈ ((extChartAt J p).trans (splitL n).toEquiv.toPartialEquiv).source
    rw [PartialEquiv.trans_source]
    exact ⟨mem_extChartAt_source p, mem_univ _⟩
  have hbd : ∀ x : M, x ∈ (J).boundary M ↔ x ∉ (J).interior M :=
    fun x => (J).isBoundaryPoint_iff_not_isInteriorPoint x
  have hHeight : ∀ x ∈ D.coord.source, 0 ≤ (D.coord x).2 := by
    intro x hx
    have := D.coord.map_source hx
    rw [D.target_eq] at this
    exact this.2.2
  have hq0 : (D.coord p).2 = 0 := by
    have h1 : ¬ 0 < (D.coord p).2 := fun h =>
      (hbd p).mp (hΓb hp) ((D.interior_iff p hps).mpr h)
    exact le_antisymm (not_lt.mp h1) (hHeight p hps)
  set q₀ := D.coord p with hq₀
  obtain ⟨V, hV, hVΓ⟩ := isOpen_induced_iff.mp hΓo
  have hpV : p ∈ V := by
    have : (⟨p, hΓb hp⟩ : (J).boundary M) ∈ (Subtype.val ⁻¹' V : Set ((J).boundary M)) := by
      rw [hVΓ]; exact hp
    exact this
  have hcont : ContinuousWithinAt D.coord.symm D.coord.target q₀ :=
    D.smooth_inverse.continuousOn q₀ (D.coord.map_source hps)
  have hsymm : D.coord.symm q₀ = p := D.coord.left_inv hps
  have hVn : V ∈ 𝓝 (D.coord.symm q₀) := hV.mem_nhds (hsymm ▸ hpV)
  obtain ⟨ρ₁, hρ₁, hρ₁V⟩ := Metric.mem_nhdsWithin_iff.mp (hcont.preimage_mem_nhdsWithin hVn)
  obtain ⟨ρ₂, hρ₂, hρ₂A⟩ := Metric.isOpen_iff.mp D.open_ambient q₀ (by
    have := D.coord.map_source hps
    rw [D.target_eq] at this
    exact this.1)
  set ρ := min ρ₁ ρ₂ with hρ
  have hρpos : 0 < ρ := lt_min hρ₁ hρ₂
  have hball : ∀ q : Zt n × ℝ, dist q q₀ < ρ → q ∈ D.ambient ∧
      (q ∈ D.coord.target → D.coord.symm q ∈ V) := by
    intro q hq
    exact ⟨hρ₂A (lt_of_lt_of_le hq (min_le_right _ _)),
      fun hqT => hρ₁V ⟨lt_of_lt_of_le hq (min_le_left _ _), hqT⟩⟩
  set a := ρ / 2 with ha
  have hapos : 0 < a := by positivity
  have hdist : ∀ z : Zt n, ∀ t : ℝ, dist z q₀.1 ≤ a → |t - q₀.2| ≤ a → dist (z, t) q₀ < ρ := by
    intro z t hz ht
    rw [Prod.dist_eq]
    refine lt_of_le_of_lt (max_le hz (by simpa [Real.dist_eq] using ht)) (by rw [ha]; linarith)
  have hFit : closedBall q₀.1 a ×ˢ Icc (-a) a ⊆ D.ambient := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    refine (hball (z, t) (hdist z t (mem_closedBall.mp hz) ?_)).1
    rw [hq0]; simpa [abs_le] using ht
  have hΓ : ∀ x ∈ D.coord.source, (D.coord x).2 = 0 → (D.coord x).1 ∈ closedBall q₀.1 a → x ∈ Γ := by
    intro x hx h0 hz
    have hcx : D.coord x = ((D.coord x).1, 0) := Prod.ext rfl h0
    have hxT := D.coord.map_source hx
    have hd := hdist (D.coord x).1 0 (mem_closedBall.mp hz) (by rw [hq0]; simp; positivity)
    have hxV : x ∈ V := by
      have := (hball _ hd).2 (by rw [← hcx]; exact hxT)
      rwa [← hcx, D.coord.left_inv hx] at this
    have hxb : x ∈ (J).boundary M := by
      rw [hbd]; intro hi
      have := (D.interior_iff x hx).mp hi
      rw [h0] at this; exact lt_irrefl _ this
    have : (⟨x, hxb⟩ : (J).boundary M) ∈ (Subtype.val ⁻¹' V : Set ((J).boundary M)) := hxV
    rw [hVΓ] at this
    exact this
  obtain ⟨b, e, hb, hbnd, hbpos, he, hei, heId, hGraph, heH, heI, -⟩ :=
    exists_small_vertical_cap_with_graph (q₀.1) hapos hapos
  obtain ⟨c, -⟩ := exists_cap_of_vertical D q₀.1 hapos hFit hΓ b e hb hbnd hbpos he hei heId hGraph heH heI
  exact ⟨c⟩

end LocalCalderon.Global.Cap

namespace LocalCalderon.Global
open scoped ContDiff Manifold

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- C1 (cited: OAI Prop. 2.2). -/
theorem exists_cap : exists_capStmt n M := by
  intro _ _ _ _ _ _ Γ hΓ
  exact Cap.nonempty_cap hΓ

end LocalCalderon.Global
