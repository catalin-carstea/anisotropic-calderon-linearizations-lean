module

public import Proof.LocalCalderon.CollarD5LocalProp
public import Proof.LocalCalderon.ENodeC8SrcBand
public import Proof.LocalCalderon.ENodeDefs
import Mathlib

/-! Moving-sphere gluing once the radial chart and its prescribed region are instantiated. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter TopologicalSpace MeasureTheory
open LocalCalderon.Thm21 C8 C8.Src
open scoped Topology
variable {n : ℕ}

/-- The geometric chart and seed required to run the inhomogeneous sweep. At each
unprescribed front the last coordinate must describe the positive distance germ. -/
structure SphereBand (S : Setting n) (m : ℕ) (s : ℝ) (Z : Type) [TopologicalSpace Z] where
  e : OpenPartialHomeomorph (P n) (Z × ℝ)
  src_sub : e.source ⊆ UU S.C.Ω
  K : Set Z
  compact : IsCompact K
  target : K ×ˢ Icc s 1 ⊆ e.target
  N₀ : Set (P n)
  isOpen_seed : IsOpen N₀
  seed_sub : N₀ ⊆ UU S.C.Ω
  F : P n → ℂ
  solves : WeakSrc S.L₁ S.L₂ S.src N₀ F
  cross_sub : cross S.C.Ω S.C.W ⊆ N₀
  agrees : F =ᵐ[volume.restrict (cross S.C.Ω S.C.W)] S.H
  top : ∀ z ∈ K, e.symm (z, 1) ∈ N₀
  lateral : ∀ z ∈ frontier K, ∀ t ∈ Icc s 1, e.symm (z, t) ∈ N₀
  mono : ∀ z ∈ K, ∀ t ≤ 1, (z, t) ∈ e.target → e.symm (z, t) ∈ N₀ →
    ∀ t' ∈ Icc t 1, (z, t') ∈ e.target ∧ e.symm (z, t') ∈ N₀
  covers : S.spheres m s ⊆ N₀ ∪ e.symm '' (K ×ˢ Icc s 1)
  front : ∀ z ∈ K, ∀ t ∈ Icc s 1, e.symm (z, t) ∉ N₀ →
    let p := e.symm (z, t)
    p ∈ S.C.Near m t ∧ S.C.ell m t p = 1 / 2 ∧
      ∀ᶠ q in 𝓝 p, (1 / 2 < S.C.ell m t q) ↔ (q ∈ e.source ∧ t < (e q).2)

theorem spheres_of_band (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.C.Bounded K →
      S.C.MetricBound C₀ m s → ∀ (Z : Type) [TopologicalSpace Z],
        SphereBand S m s Z → S.ExtendsTo (S.spheres m s) := by
  obtain ⟨m₀, hP⟩ := front_srcProp (n := n) K C₀
  refine ⟨m₀, fun m hm s hs S hC hM Z _ D => ?_⟩
  have hM' (t : ℝ) (ht : t ∈ Icc s 1) : S.C.MetricBound C₀ m t := by
    intro y hy i l
    have hy1 := hM y hy i l
    have hc0 : 0 ≤ C₀ := by
      have hr := D1.cc_r_pos S.C m hs.1 y
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hy1.1) (pow_pos hr 2)
    have hrt := D1.cc_r_mono S.C m hs.1 ht.1 y
    have hC₀ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (D1.cc_r_pos S.C m hs.1 y).le hrt 2) hc0
    exact ⟨hy1.1.trans hC₀, hy1.2.trans hC₀⟩
  have hloc (z : Z) (hz : z ∈ D.K) (t : ℝ) (ht : t ∈ Icc s 1)
      (hp : D.e.symm (z, t) ∉ D.N₀) :
      SrcProp S.L₁ S.L₂ S.src (D.e.symm (z, t)) {q | q ∈ D.e.source ∧ t < (D.e q).2} := by
    obtain ⟨hN, hL, he⟩ := D.front z hz t ht hp
    have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨hs.1.trans_le ht.1, ht.2⟩
    exact srcProp_eventuallyEq he (hP m hm t ht' S hC (hM' t ht) _ hN hL)
  obtain ⟨N, hN, hcov, G, hG, hGF⟩ := src_band_gluing S.adm₁ S.adm₂ D.e D.src_sub
    D.K D.compact s 1 hs.2 D.target S.src_l2 D.N₀ D.isOpen_seed D.seed_sub D.F D.solves
    D.top D.lateral D.mono hloc
  let N' := D.N₀ ∪ (N ∩ UU S.C.Ω)
  have hsub : N' ⊆ UU S.C.Ω := union_subset D.seed_sub inter_subset_right
  have hcross : cross S.C.Ω S.C.W ⊆ N' := D.cross_sub.trans subset_union_left
  have hUnion : cross S.C.Ω S.C.W ∪ N' = N' := union_eq_right.mpr hcross
  have hc : D.e.symm '' (D.K ×ˢ Icc s 1) ⊆ UU S.C.Ω := by
    rintro _ ⟨q, hq, rfl⟩
    exact D.src_sub (D.e.map_target (D.target hq))
  refine ⟨N', D.isOpen_seed.union (hN.inter (UU_open S.C.Ω)), ?_,
    hsub.trans inter_subset_right, hsub.trans (UU_sub _), G, ?_, ?_⟩
  · intro p hp
    rcases D.covers hp with hp₀ | hp₁
    · exact Or.inl hp₀
    · exact Or.inr ⟨hcov hp₁, hc hp₁⟩
  · rw [hUnion]
    apply (weakMixed_iff_src S.src_eq hsub).2
    exact weakSrc_mono hG (union_subset_union_right _ inter_subset_left)
  · have hag : G =ᵐ[volume.restrict (cross S.C.Ω S.C.W)] D.F :=
      ae_restrict_of_ae_restrict_of_subset D.cross_sub hGF
    exact Filter.EventuallyEq.trans hag D.agrees

end LocalCalderon.Thm21.Geom
