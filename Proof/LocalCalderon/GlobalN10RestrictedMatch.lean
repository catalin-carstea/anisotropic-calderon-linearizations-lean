module

public import Proof.LocalCalderon.GlobalN10CapGauge
import Proof.LocalCalderon.GlobalN10Factors
import Mathlib

/-! # N10: the original differential gauge and its normalization on the seam -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory Cap
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n] {M N : Type*}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N] [MeasurableSpace N] [BorelSpace N]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem mfderiv_zero_on_closure {c : M → ℝ} (hc : ContMDiff J Rr ∞ c)
    {U : Set M} (hU : IsOpen U) {a : ℝ} (h : EqOn c (fun _ => a) U) {x : M}
    (hx : x ∈ closure U) : mfderiv J Rr c x = 0 := by
  let e := extChartAt J x
  have heq (p : M) (hp : p ∈ U) : mfderiv J Rr c p = 0 := by
    have he : c =ᶠ[𝓝 p] (fun _ => a) := mem_of_superset (hU.mem_nhds hp) h
    rw [he.mfderiv_eq (I := J) (I' := Rr), mfderiv_const, ContinuousLinearMap.comp_zero]
  have hd := (contDiffOn_read_mfderiv x hc).continuousOn
  have hz : e x ∈ e.target := mem_extChartAt_target x
  have hL := chart_eq_of_closure x hx hd continuousOn_const
    (g := fun _ => (0 : E n →L[ℝ] ℝ)) (fun y _ hy => by
      rw [heq _ hy]
      rfl)
  have hs : Function.Surjective (frameL x (e x)) :=
    (isInvertible_mfderivWithin_extChartAt_symm (I := J) hz).surjective
  have hleft : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  ext w
  obtain ⟨v, hv⟩ := hs (show E n from w)
  have hzero := DFunLike.congr_fun hL v
  change (mfderiv J Rr c (e.symm (e x)) (frameL x (e x) v) : ℝ) = 0 at hzero
  rw [show (frameL x (e x) v : E n) = w from hv, hleft] at hzero
  exact hzero

theorem restricted_match_gauge
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (hn : 3 ≤ n) (S : PreEnlarged n g g' Γ Δ ι A A' q q')
    {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S ((J).interior M) Φ a b)
    (Φ' : M ≃ₘ⟮J, J⟯ N) {a' b' : M → ℂ}
    (hΦ' : EqOn Φ' Φ ((J).interior M)) (ha' : EqOn a' a ((J).interior M))
    (hb' : EqOn b' b ((J).interior M))
    (ha : ContMDiff J Cc ∞ a') (hb : ContMDiff J Cc ∞ b')
    (h0 : ∀ x, a' x ≠ 0 ∧ b' x ≠ 0) :
    ∃ (F : M ≃ₘ⟮J, J⟯ N) (c : M → ℝ) (κ : M → ℂ),
      ContMDiff J Rr ∞ c ∧ ContMDiff J Cc ∞ κ ∧ (∀ x, 0 < c x ∧ κ x ≠ 0) ∧
      EqOn F ι S.c₁.Γstar ∧ EqOn c 1 S.c₁.Γstar ∧ EqOn κ 1 S.c₁.Γstar ∧
      (∀ x ∈ S.c₁.Γstar, mfderiv J Rr c x = 0) ∧
      ∀ x, GaugeAt S.g₀ S.g₀' S.A₀ S.A₀' S.q₀ S.q₀' F c κ x := by
  have haCap : EqOn a' 1 S.c₁.E := fun x hx =>
    (ha' (S.c₁.E_interior hx)).trans (hm.on_cap x hx).2.1
  have hbCap : EqOn b' 1 S.c₁.E := fun x hx =>
    (hb' (S.c₁.E_interior hx)).trans (hm.on_cap x hx).2.2
  have hp (x : M) (hx : x ∈ (J).interior M) :
      0 < (a' x * b' x).re ∧ (a' x * b' x).im = 0 := by
    rw [ha' hx, hb' hx]
    exact (hm.pos x hx).2.2
  obtain ⟨c, κ, hc, hκ, hpos, hcCap, hκCap, hfac⟩ :=
    exists_gauge_factors ha hb h0 hp haCap hbCap
  have hD := density_of_eqOn_interior hm.density hΦ' ha' hb'
  have hInt (x : M) (hx : x ∈ (J).interior M) := gaugeAt_interior hn
    S.smooth.1 S.smooth.2.1 Φ' ha hb hc hκ hpos (fun x => (hfac x).2) hD hx
  have hG := gaugeAt_of_interior S.smooth.1 S.smooth.2.1 S.smooth.2.2.1.continuous
    S.smooth.2.2.2.continuous Φ'.contMDiff hc hκ (fun x => (hpos x).1)
    (fun x => (hpos x).2) hInt
  have hΘ : EqOn Φ' S.θ S.c₁.E := fun x hx =>
    (hΦ' (S.c₁.E_interior hx)).trans (hm.on_cap x hx).1
  obtain ⟨F, hF, hFstar⟩ := remove_cap_identifies_seam S Φ' hΘ
  have hE (x : M) (hx : x ∈ S.c₁.Γstar) : S.c₁.emb x ∈ closure S.c₁.E :=
    frontier_subset_closure (S.c₁.seam (mem_image_of_mem _ hx)).2
  refine ⟨F, c ∘ S.c₁.emb, κ ∘ S.c₁.emb, hc.comp S.c₁.smooth, hκ.comp S.c₁.smooth,
    fun x => hpos (S.c₁.emb x), hFstar, fun x hx => hcCap (hE x hx),
    fun x hx => hκCap (hE x hx), ?_, gaugeAt_remove_cap S Φ' F hF hc hκ hG⟩
  intro x hx
  rw [mfderiv_comp x (hc.mdifferentiableAt (by simp))
    (S.c₁.smooth.mdifferentiableAt (by simp)),
    mfderiv_zero_on_closure hc (S.c₁.isOpen_E) (hcCap.mono subset_closure) (hE x hx)]
  exact ContinuousLinearMap.zero_comp _

end LocalCalderon.Global.N10
