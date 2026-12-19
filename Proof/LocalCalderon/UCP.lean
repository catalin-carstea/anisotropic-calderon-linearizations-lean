module

public import Proof.LocalCalderon.Sobolev
public import Proof.LocalCalderon.UCPLocal
import Mathlib

/-! Weak unique continuation for `H²_loc` solutions of nondivergence equations with smooth
leading part, via a Carleman estimate and a connectedness argument.

-- Adapted from Proof/CalderonN/Continuation.lean (calderon-theorem-1-1): `mem_of_mem_closure`,
-- `uniqueContinuation_aux`. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology Set TopologicalSpace
open scoped ContDiff ENNReal

namespace LocalCalderon

variable {d : ℕ}

/-- Points near which `u` vanishes almost everywhere. -/
def ZeroLoc (u : E d → ℂ) : Set (E d) :=
  {x | ∃ ε > 0, u =ᵐ[volume.restrict (ball x ε)] 0}

theorem isOpen_zeroLoc (u : E d → ℂ) : IsOpen (ZeroLoc u) := by
  refine isOpen_iff_forall_mem_open.2 fun x ⟨ε, hε, h⟩ => ⟨ball x ε, fun y hy => ?_, isOpen_ball,
    mem_ball_self hε⟩
  have hy' : 0 < ε - dist y x := by rw [mem_ball] at hy; linarith
  refine ⟨ε - dist y x, hy', ae_restrict_of_ae_restrict_of_subset (fun w hw => ?_) h⟩
  rw [mem_ball] at hw ⊢
  have := dist_triangle w y x
  linarith

theorem ae_zero_of_zeroLoc {u : E d → ℂ} {U : Set (E d)} (h : U ⊆ ZeroLoc u) :
    u =ᵐ[volume.restrict U] 0 := by
  have hf : ∀ x ∈ U, ∃ ε > 0, u =ᵐ[volume.restrict (ball x ε)] 0 := fun x hx => h hx
  choose! ε hε hu using hf
  obtain ⟨t, htU, htc, hcov⟩ := countable_cover_nhdsWithin (s := U) (f := fun x => ball x (ε x))
    (fun x hx => mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hε x hx)))
  have : ∀ᵐ x ∂volume.restrict (⋃ y ∈ t, ball y (ε y)), u x = 0 :=
    (ae_restrict_biUnion_iff (fun y => ball y (ε y)) htc (fun x : E d => u x = 0)).2 fun y hy => hu y (htU hy)
  exact ae_restrict_of_ae_restrict_of_subset hcov this

theorem weakUCP (d : ℕ) : WeakUCP d := by
  intro Ω hconn a b c hA hb hc u Du D2u hu heq V hV hVne hVΩ hV0
  have hZo := isOpen_zeroLoc u
  obtain ⟨v, hv⟩ := hVne
  have hVZ : (V : Set (E d)) ⊆ ZeroLoc u := fun x hx => by
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x hx
    exact ⟨ε, hε, ae_restrict_of_ae_restrict_of_subset hεV hV0⟩
  have hsub : (Ω : Set (E d)) ⊆ ZeroLoc u := by
    refine hconn.isPreconnected.subset_of_closure_inter_subset hZo ⟨v, hVΩ hv, hVZ hv⟩ ?_
    rintro y ⟨hy, hyΩ⟩
    by_contra hyZ
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen y hyΩ
    set ρ := ε / 8 with hρdef
    have hρ : 0 < ρ := by positivity
    obtain ⟨z, hzZ, hzy'⟩ := Metric.mem_closure_iff.1 hy ρ hρ
    have hzy : dist z y < ρ := by rw [dist_comm]; exact hzy'
    have hZc : IsClosed (ZeroLoc u)ᶜ := hZo.isClosed_compl
    obtain ⟨x₁, hx₁, hdist⟩ := hZc.exists_infDist_eq_dist ⟨y, hyZ⟩ z
    set s := infDist z (ZeroLoc u)ᶜ with hsdef
    have hs : 0 < s := (hZc.notMem_iff_infDist_pos ⟨y, hyZ⟩).1 (fun h => h hzZ)
    have hsρ : s < ρ := (infDist_le_dist_of_mem hyZ).trans_lt hzy
    have hballZ : ball z s ⊆ ZeroLoc u := by
      intro x hx
      by_contra hxZ
      have := infDist_le_dist_of_mem (x := z) (show x ∈ (ZeroLoc u)ᶜ from hxZ)
      rw [mem_ball, dist_comm] at hx
      linarith
    have hx₁y : dist x₁ y < 2 * ρ := by
      have := dist_triangle x₁ z y
      rw [dist_comm x₁ z, ← hdist] at this
      linarith
    have hzΩ : ball z s ⊆ (Ω : Set (E d)) := fun x hx => hεΩ (by
      rw [mem_ball] at hx ⊢
      have := dist_triangle x z y
      linarith)
    have hballΩ : ball x₁ ρ ⊆ (Ω : Set (E d)) := fun x hx => hεΩ (by
      rw [mem_ball] at hx ⊢
      have := dist_triangle x x₁ y
      linarith)
    obtain ⟨δ, hδ, hδu⟩ := Carleman.ucp_local_step hA hb hc hu heq hs hρ
      (by rw [dist_comm]; exact hdist.symm) hballΩ hzΩ (ae_zero_of_zeroLoc hballZ)
    exact hx₁ ⟨δ, hδ, hδu⟩
  exact ae_zero_of_zeroLoc hsub

end LocalCalderon
