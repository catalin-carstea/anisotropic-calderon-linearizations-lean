module

public import Proof.LocalCalderon.ENodeC8Src
public import Proof.LocalCalderon.ENodeC6Band
import Mathlib

-- Adapted from Proof/LocalCalderon/ENodeC6Band.lean (Leanflow anisotropic-calderon-linearizations)

/-! # C8, inhomogeneity: `band_gluing` for solutions with a source

`src_band_gluing` is C6 `band_gluing` with `WeakJoint` replaced by `WeakSrc` (a source `src`
in the second equation), on one domain `U`.  The prescribed region must lie in the separated part
`UU U`.  The proof is the C6 proof; uniqueness uses `weakSrc_sub` and `productUCP`, gluing uses
`weakSrc_glue2` and `exists_weakSrc_glue_directed`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.SB
open Set MeasureTheory Filter Topology TopologicalSpace _root_.Metric
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.C8.Src

variable {n : ℕ}

/-- The data of `band_gluing`, bundled. -/
structure SBand (L₁ L₂ : Op n) (U : Opens (E n)) (src : P n → ℂ) (Z : Type) [TopologicalSpace Z] where
  h₁ : L₁.Admissible U
  h₂ : L₂.Admissible U
  hs : L2LocOn (UU U) src
  e : OpenPartialHomeomorph (P n) (Z × ℝ)
  hsrc : e.source ⊆ ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag
  Kz : Set Z
  hKz : IsCompact Kz
  a : ℝ
  b : ℝ
  hab : a ≤ b
  hband : Kz ×ˢ Icc a b ⊆ e.target
  N₀ : Set (P n)
  hN₀ : IsOpen N₀
  hN₀U : N₀ ⊆ UU U
  F : P n → ℂ
  hF : WeakSrc L₁ L₂ src N₀ F
  htop : ∀ z ∈ Kz, e.symm (z, b) ∈ N₀
  hlat : ∀ z ∈ frontier Kz, ∀ c ∈ Icc a b, e.symm (z, c) ∈ N₀
  hmono : ∀ z ∈ Kz, ∀ c ≤ b, (z, c) ∈ e.target → e.symm (z, c) ∈ N₀ →
    ∀ c' ∈ Icc c b, (z, c') ∈ e.target ∧ e.symm (z, c') ∈ N₀
  hloc : ∀ z ∈ Kz, ∀ c ∈ Icc a b, e.symm (z, c) ∉ N₀ →
    ∀ N₁ ∈ 𝓝 (e.symm (z, c)), ∃ N ∈ 𝓝 (e.symm (z, c)), N ⊆ N₁ ∧
      ∀ F₁ : P n → ℂ,
        WeakSrc L₁ L₂ src (interior N₁ ∩ {p | p ∈ e.source ∧ c < (e p).2}) F₁ →
        ∃ F₂ : P n → ℂ, WeakSrc L₁ L₂ src (interior N) F₂ ∧
          F₂ =ᵐ[volume.restrict (interior N ∩ {p | p ∈ e.source ∧ c < (e p).2})] F₁

namespace SBand
variable {L₁ L₂ : Op n} {U : Opens (E n)} {src : P n → ℂ} {Z : Type} [TopologicalSpace Z]
  (D : SBand L₁ L₂ U src Z)

theorem source_sub : D.e.source ⊆ (U : Set (E n)) ×ˢ (U : Set (E n)) :=
  fun _ hp => (D.hsrc hp).1

/-- Uniqueness of continuation along a vertical segment: agreement near the top of a segment of
a fibre contained in `S` propagates to its bottom. -/
theorem vert {S : Set (P n)} (hS : IsOpen S) (hSs : S ⊆ D.e.source) {F₁ F₂ : P n → ℂ}
    (h1 : WeakSrc L₁ L₂ src S F₁) (h2 : WeakSrc L₁ L₂ src S F₂) (z : Z)
    {s₀ s₁ : ℝ} (hs : s₀ ≤ s₁)
    (hseg : ∀ s ∈ Icc s₀ s₁, (z, s) ∈ D.e.target ∧ D.e.symm (z, s) ∈ S)
    (htop : ∃ O : Set (P n), IsOpen O ∧ D.e.symm (z, s₁) ∈ O ∧ O ⊆ S ∧
      F₁ =ᵐ[volume.restrict O] F₂) :
    ∃ O : Set (P n), IsOpen O ∧ D.e.symm (z, s₀) ∈ O ∧ O ⊆ S ∧
      F₁ =ᵐ[volume.restrict O] F₂ := by
  classical
  let u : Set ℝ := {s | (z, s) ∈ D.e.target ∧ ∃ O : Set (P n), IsOpen O ∧
    D.e.symm (z, s) ∈ O ∧ O ⊆ S ∧ F₁ =ᵐ[volume.restrict O] F₂}
  have hcz : Continuous fun t : ℝ => (z, t) := continuous_const.prodMk continuous_id
  have hcont : ∀ s, (z, s) ∈ D.e.target → ContinuousAt (fun t : ℝ => D.e.symm (z, t)) s :=
    fun s hs => ContinuousAt.comp (g := D.e.symm) (f := fun t : ℝ => (z, t))
      (D.e.continuousAt_symm hs) hcz.continuousAt
  have hne : ∀ s, (z, s) ∈ D.e.target → ∀ᶠ t in 𝓝 s, (z, t) ∈ D.e.target :=
    fun s hs => hcz.continuousAt.eventually (D.e.open_target.mem_nhds hs)
  have huopen : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨hst, O, hO, hsO, hOS, hag⟩
    have h2 : ∀ᶠ t in 𝓝 s, D.e.symm (z, t) ∈ O := (hcont s hst).eventually (hO.mem_nhds hsO)
    filter_upwards [hne s hst, h2] with t ht1 ht2 using ⟨ht1, O, hO, ht2, hOS, hag⟩
  have hclosure : closure u ∩ Icc s₀ s₁ ⊆ u := by
    rintro s ⟨hscl, hsI⟩
    obtain ⟨hst, hsS⟩ := hseg s hsI
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS _ hsS
    have hBS : ball (D.e.symm (z, s)) r ⊆ S := hball
    have hnh : ∀ᶠ t in 𝓝 s, (z, t) ∈ D.e.target ∧ D.e.symm (z, t) ∈ ball (D.e.symm (z, s)) r :=
      (hne s hst).and
        ((hcont s hst).eventually (isOpen_ball.mem_nhds (mem_ball_self hr)))
    obtain ⟨t, ⟨htt, htB⟩, -, O', hO', hmem, hO'S, hag'⟩ := mem_closure_iff_nhds.1 hscl _ hnh
    have hVo : IsOpen (ball (D.e.symm (z, s)) r ∩ O') := isOpen_ball.inter hO'
    have hVne : (ball (D.e.symm (z, s)) r ∩ O').Nonempty := ⟨_, htB, hmem⟩
    have hBsub : ball (D.e.symm (z, s)) r ⊆ (U : Set (E n)) ×ˢ (U : Set (E n)) :=
      hBS.trans (hSs.trans D.source_sub)
    have hW : WeakJoint L₁.appT L₂.app (ball (D.e.symm (z, s)) r) (F₁ - F₂) :=
      weakSrc_sub D.h₁ D.h₂ (hBS.trans (hSs.trans D.hsrc))
        (weakSrc_mono h1 hBS) (weakSrc_mono h2 hBS)
    have hconn : IsConnected (ball (D.e.symm (z, s)) r) :=
      (convex_ball _ _).isConnected ⟨_, mem_ball_self hr⟩
    have h0 : F₁ - F₂ =ᵐ[volume.restrict (ball (D.e.symm (z, s)) r ∩ O')] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hag'] with p hp
      simp [hp]
    have := productUCP D.h₁ D.h₂ isOpen_ball hconn hBsub hW hVo hVne inter_subset_left h0
    refine ⟨hst, _, isOpen_ball, mem_ball_self hr, hBS, ?_⟩
    filter_upwards [this] with p hp
    exact sub_eq_zero.1 hp
  obtain ⟨O, hO, hmem, hOS, hag⟩ := htop
  have hmain := isPreconnected_Icc.subset_of_closure_inter_subset (s := Icc s₀ s₁) huopen
    ⟨s₁, right_mem_Icc.2 hs, (hseg s₁ (right_mem_Icc.2 hs)).1, O, hO, hmem, hOS, hag⟩ hclosure
  obtain ⟨-, O, hO, hmem, hOS, hag⟩ := hmain (left_mem_Icc.2 hs)
  exact ⟨O, hO, hmem, hOS, hag⟩


/-- The part of the prescribed region lying in the chart. -/
def N0s : Set (P n) := D.N₀ ∩ D.e.source

theorem N0s_open : IsOpen D.N0s := D.hN₀.inter D.e.open_source

/-- The chart points over `int Kz` with level strictly between `c` and `b`. -/
def up (c : ℝ) : Set (P n) := D.e.source ∩ D.e ⁻¹' (interior D.Kz ×ˢ Ioo c D.b)

theorem up_open (c : ℝ) : IsOpen (D.up c) :=
  D.e.continuousOn.isOpen_inter_preimage D.e.open_source (isOpen_interior.prod isOpen_Ioo)

theorem mem_up_iff {c : ℝ} {p : P n} :
    p ∈ D.up c ↔ p ∈ D.e.source ∧ (D.e p).1 ∈ interior D.Kz ∧ c < (D.e p).2 ∧ (D.e p).2 < D.b := by
  simp only [up, mem_inter_iff, mem_preimage, mem_prod, mem_Ioo]

theorem mem_up {c s : ℝ} {z : Z} (hz : z ∈ interior D.Kz) (hcs : c < s) (hsb : s < D.b)
    (ht : (z, s) ∈ D.e.target) : D.e.symm (z, s) ∈ D.up c := by
  rw [mem_up_iff]
  refine ⟨D.e.map_target ht, ?_⟩
  rw [D.e.right_inv ht]
  exact ⟨hz, hcs, hsb⟩

/-- The region on which the solution is sought at stage `c`. -/
def dom (c : ℝ) : Set (P n) := D.N0s ∪ D.up c

theorem dom_open (c : ℝ) : IsOpen (D.dom c) := D.N0s_open.union (D.up_open c)

theorem dom_sub_source (c : ℝ) : D.dom c ⊆ D.e.source :=
  union_subset inter_subset_right inter_subset_left

theorem dom_anti {c c' : ℝ} (h : c ≤ c') : D.dom c' ⊆ D.dom c := by
  refine union_subset_union subset_rfl ?_
  intro p hp
  obtain ⟨h1, h2, h3, h4⟩ := (D.mem_up_iff).1 hp
  exact (D.mem_up_iff).2 ⟨h1, h2, h.trans_lt h3, h4⟩

/-- A solution on `dom c` agreeing with `F` on the prescribed region. -/
def Cl (c : ℝ) : Prop :=
  ∃ G : P n → ℂ, WeakSrc L₁ L₂ src (D.dom c) G ∧ G =ᵐ[volume.restrict D.N0s] D.F

theorem Cl_top : D.Cl D.b := by
  refine ⟨D.F, ?_, Filter.EventuallyEq.rfl⟩
  refine weakSrc_mono D.hF ?_
  rintro p (hp | hp)
  · exact hp.1
  · obtain ⟨-, -, h3, h4⟩ := (D.mem_up_iff).1 hp
    exact absurd (h3.trans h4) (lt_irrefl _)

theorem Cl_mono {c c' : ℝ} (h : D.Cl c) (hcc : c ≤ c') : D.Cl c' := by
  obtain ⟨G, hG, he⟩ := h
  exact ⟨G, weakSrc_mono hG (D.dom_anti hcc), he⟩

theorem top_mem_N0s {z : Z} (hz : z ∈ D.Kz) : D.e.symm (z, D.b) ∈ D.N0s :=
  ⟨D.htop z hz, D.e.map_target (D.hband ⟨hz, ⟨D.hab, le_rfl⟩⟩)⟩

/-- Uniqueness of extensions to `dom c`. -/
theorem unique {c : ℝ} (hc : c ∈ Icc D.a D.b) {G G' : P n → ℂ}
    (hG : WeakSrc L₁ L₂ src (D.dom c) G) (hG' : WeakSrc L₁ L₂ src (D.dom c) G')
    (e1 : G =ᵐ[volume.restrict D.N0s] D.F) (e2 : G' =ᵐ[volume.restrict D.N0s] D.F) :
    G =ᵐ[volume.restrict (D.dom c)] G' := by
  have hloc : ∀ q ∈ D.dom c, ∃ V : Set (P n), IsOpen V ∧ q ∈ V ∧ V ⊆ D.dom c ∧
      (G - G') =ᵐ[volume.restrict V] 0 := by
    intro q hq
    rcases hq with hq | hq
    · refine ⟨D.N0s, D.N0s_open, hq, subset_union_left, ?_⟩
      filter_upwards [e1, e2] with p h1 h2
      simp [h1, h2]
    · obtain ⟨hqs, hz, hcs, hsb⟩ := (D.mem_up_iff).1 hq
      set z := (D.e q).1 with hzdef
      set s := (D.e q).2 with hsdef
      have hqe : D.e q = (z, s) := rfl
      have hqq : D.e.symm (z, s) = q := by rw [← hqe]; exact D.e.left_inv hqs
      have hzK := interior_subset hz
      have hbt : (z, D.b) ∈ D.e.target := D.hband ⟨hzK, ⟨D.hab, le_rfl⟩⟩
      have hcz : Continuous fun t : ℝ => (z, t) := continuous_const.prodMk continuous_id
      have hcb : ContinuousAt (fun t : ℝ => D.e.symm (z, t)) D.b :=
        ContinuousAt.comp (g := D.e.symm) (f := fun t : ℝ => (z, t))
          (D.e.continuousAt_symm hbt) hcz.continuousAt
      have hev : ∀ᶠ t in 𝓝 D.b, D.e.symm (z, t) ∈ D.N0s :=
        hcb.eventually (D.N0s_open.mem_nhds (D.top_mem_N0s hzK))
      have hIoo : ∀ᶠ t in 𝓝[<] D.b, t ∈ Ioo s D.b := Ioo_mem_nhdsLT hsb
      obtain ⟨s₁, ⟨hs1, hs1b⟩, hs1N⟩ := (hIoo.and
        (hev.filter_mono nhdsWithin_le_nhds)).exists
      have hseg : ∀ t ∈ Icc s s₁, (z, t) ∈ D.e.target ∧ D.e.symm (z, t) ∈ D.dom c := by
        intro t ht
        have ht1 : (z, t) ∈ D.e.target := D.hband ⟨hzK, ⟨hc.1.trans (hcs.le.trans ht.1),
          (ht.2.trans hs1b.le).trans le_rfl⟩⟩
        exact ⟨ht1, Or.inr (D.mem_up hz (hcs.trans_le ht.1) (ht.2.trans_lt hs1b) ht1)⟩
      obtain ⟨O, hO, hmem, hOS, hag⟩ := D.vert (D.dom_open c) (D.dom_sub_source c) hG hG' z
        hs1.le hseg ⟨D.N0s, D.N0s_open, hs1N, subset_union_left, e1.trans e2.symm⟩
      rw [hqq] at hmem
      refine ⟨O, hO, hmem, hOS, ?_⟩
      filter_upwards [hag] with p hp
      simp [hp]
  have := PG.ae_zero_of_local hloc
  filter_upwards [this] with p hp
  exact sub_eq_zero.1 hp


/-- Increasing union: solutions strictly above every level `c' > c` give one strictly above `c`. -/
theorem limit_step {c : ℝ} (hc : c ∈ Icc D.a D.b) (hcb : c < D.b)
    (h : ∀ c' ∈ Ioc c D.b, D.Cl c') : D.Cl c := by
  classical
  let ck : ℕ → ℝ := fun k => c + (D.b - c) / (k + 1)
  have hbc : 0 < D.b - c := sub_pos.2 hcb
  have hck : ∀ k, ck k ∈ Ioc c D.b := fun k => by
    have hk : (1 : ℝ) ≤ k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨?_, ?_⟩
    · have : 0 < (D.b - c) / (k + 1) := by positivity
      simp only [ck]; linarith
    · have : (D.b - c) / (k + 1) ≤ D.b - c := div_le_self hbc.le hk
      simp only [ck]; linarith
  have hck_anti : Antitone ck := by
    intro j k hjk
    have : (D.b - c) / (k + 1) ≤ (D.b - c) / (j + 1) := by
      apply div_le_div_of_nonneg_left hbc.le (by positivity)
      have : (j : ℝ) ≤ k := by exact_mod_cast hjk
      linarith
    simp only [ck]; linarith
  have hckI : ∀ k, ck k ∈ Icc D.a D.b := fun k =>
    ⟨hc.1.trans (hck k).1.le, (hck k).2⟩
  choose G hG hGe using fun k => h (ck k) (hck k)
  have hmono : Monotone fun k => D.dom (ck k) := fun j k hjk => D.dom_anti (hck_anti hjk)
  obtain ⟨H, hH, hHe⟩ := exists_weakSrc_glue_directed (fun k => D.dom_open (ck k)) hmono hG
    (fun j k hjk => D.unique (hckI j) (hG j) (weakSrc_mono (hG k) (hmono hjk)) (hGe j)
      (hGe k))
  have hUnion : (⋃ k, D.dom (ck k)) = D.dom c := by
    apply Subset.antisymm
    · exact iUnion_subset fun k => D.dom_anti (hck k).1.le
    · rintro p (hp | hp)
      · exact mem_iUnion.2 ⟨0, Or.inl hp⟩
      · obtain ⟨h1, h2, h3, h4⟩ := (D.mem_up_iff).1 hp
        obtain ⟨k, hk⟩ := exists_nat_gt ((D.b - c) / ((D.e p).2 - c))
        refine mem_iUnion.2 ⟨k, Or.inr ((D.mem_up_iff).2 ⟨h1, h2, ?_, h4⟩)⟩
        have hpos : 0 < (D.e p).2 - c := sub_pos.2 h3
        have : (D.b - c) / (k + 1) < (D.e p).2 - c := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hk
          nlinarith
        simp only [ck]; linarith
  refine ⟨H, hUnion ▸ hH, ?_⟩
  have h0 : H =ᵐ[volume.restrict D.N0s] G 0 :=
    ae_restrict_of_ae_restrict_of_subset (subset_union_left : D.N0s ⊆ D.dom (ck 0)) (hHe 0)
  exact h0.trans (hGe 0)


/-- A box about the level `c`: the chart points over `W` with level within `ε` of `c`. -/
def box (W : Set Z) (c ε : ℝ) : Set (P n) := D.e.symm '' (W ×ˢ Ioo (c - ε) (c + ε))

theorem box_open {W : Set Z} {c ε : ℝ} (hW : IsOpen W)
    (hsub : W ×ˢ Ioo (c - ε) (c + ε) ⊆ D.e.target) : IsOpen (D.box W c ε) :=
  D.e.symm.isOpen_image_of_subset_source (hW.prod isOpen_Ioo) hsub

theorem box_sub_source {W : Set Z} {c ε : ℝ} (hsub : W ×ˢ Ioo (c - ε) (c + ε) ⊆ D.e.target) :
    D.box W c ε ⊆ D.e.source := by
  rintro _ ⟨x, hx, rfl⟩
  exact D.e.map_target (hsub hx)

theorem mem_box {W : Set Z} {c ε : ℝ} {x : Z × ℝ} (hx : x ∈ W ×ˢ Ioo (c - ε) (c + ε)) :
    D.e.symm x ∈ D.box W c ε := ⟨x, hx, rfl⟩

theorem box_e {W : Set Z} {c ε : ℝ} (hsub : W ×ˢ Ioo (c - ε) (c + ε) ⊆ D.e.target) {p : P n}
    (hp : p ∈ D.box W c ε) : D.e p ∈ W ×ˢ Ioo (c - ε) (c + ε) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rwa [D.e.right_inv (hsub hx)]

/-- A small box about `(z, c)` whose chart image lies in a given open set `T ⊆ e.source`. -/
theorem exists_box {T : Set (P n)} (hT : IsOpen T) (hTs : T ⊆ D.e.source) {z : Z} {c : ℝ}
    (h : D.e.symm (z, c) ∈ T) (ht : (z, c) ∈ D.e.target) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (u : Set Z) (ε : ℝ), IsOpen u ∧ z ∈ u ∧ 0 < ε ∧ ε ≤ ε₀ ∧
      u ×ˢ Ioo (c - ε) (c + ε) ⊆ D.e.target ∧ D.box u c ε ⊆ T := by
  have hopen : IsOpen (D.e '' T) := D.e.isOpen_image_of_subset_source hT hTs
  have hmem : (z, c) ∈ D.e '' T := ⟨_, h, D.e.right_inv ht⟩
  obtain ⟨u, v, hu, hv, hzu, hcv, huv⟩ := isOpen_prod_iff.1 hopen z c hmem
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hv c hcv
  have hε : 0 < min ε₁ ε₀ := lt_min hε₁ hε₀
  have hIoo : Ioo (c - min ε₁ ε₀) (c + min ε₁ ε₀) ⊆ v := by
    intro t ht
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [min_le_left ε₁ ε₀, ht.1], by linarith [min_le_left ε₁ ε₀, ht.2]⟩
  have hsub : u ×ˢ Ioo (c - min ε₁ ε₀) (c + min ε₁ ε₀) ⊆ D.e '' T :=
    fun x hx => huv ⟨hx.1, hIoo hx.2⟩
  refine ⟨u, min ε₁ ε₀, hu, hzu, hε, min_le_right _ _, ?_, ?_⟩
  · rintro x hx
    obtain ⟨p, hp, rfl⟩ := hsub hx
    exact D.e.map_source (hTs hp)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hsub hx
    rwa [D.e.left_inv (hTs hp)]

/-- The local data at `z ∈ Kz` for crossing the level `c`. -/
def HasDatum (c : ℝ) (G : P n → ℂ) (z : Z) : Prop :=
  ∃ (W : Set Z) (ε : ℝ) (F' : P n → ℂ), IsOpen W ∧ z ∈ W ∧ 0 < ε ∧
    W ×ˢ Ioo (c - ε) (c + ε) ⊆ D.e.target ∧
    WeakSrc L₁ L₂ src (D.box W c ε) F' ∧
    F' =ᵐ[volume.restrict (D.box W c ε ∩ D.dom c)] G ∧
    ((W ⊆ interior D.Kz ∧ c + ε ≤ D.b) ∨ D.box W c ε ⊆ D.dom c)


theorem above_open (c : ℝ) : IsOpen {p : P n | p ∈ D.e.source ∧ c < (D.e p).2} := by
  have : {p : P n | p ∈ D.e.source ∧ c < (D.e p).2} = D.e.source ∩ D.e ⁻¹' (univ ×ˢ Ioi c) := by
    ext p; simp [mem_prod]
  rw [this]
  exact D.e.continuousOn.isOpen_inter_preimage D.e.open_source (isOpen_univ.prod isOpen_Ioi)

theorem datum_exists {c : ℝ} (hc : c ∈ Icc D.a D.b) {G : P n → ℂ}
    (hG : WeakSrc L₁ L₂ src (D.dom c) G) {z : Z} (hz : z ∈ D.Kz) :
    D.HasDatum c G z := by
  have ht : (z, c) ∈ D.e.target := D.hband ⟨hz, hc⟩
  by_cases hq : D.e.symm (z, c) ∈ D.N₀
  · have hqN : D.e.symm (z, c) ∈ D.N0s := ⟨hq, D.e.map_target ht⟩
    obtain ⟨u, ε, hu, hzu, hε, -, hsub, hbox⟩ :=
      D.exists_box D.N0s_open inter_subset_right hqN ht one_pos
    refine ⟨u, ε, G, hu, hzu, hε, hsub, ?_, Filter.EventuallyEq.rfl,
      Or.inr (hbox.trans subset_union_left)⟩
    exact weakSrc_mono hG (hbox.trans subset_union_left)
  · have hzint : z ∈ interior D.Kz := by
      by_contra hni
      exact hq (D.hlat z ⟨subset_closure hz, hni⟩ c hc)
    have hcb : c < D.b := lt_of_le_of_ne hc.2 (fun h => hq (by rw [h]; exact D.htop z hz))
    set N₁ : Set (P n) := D.e.source ∩ D.e ⁻¹' (interior D.Kz ×ˢ Iio D.b) with hN₁
    have hN₁o : IsOpen N₁ :=
      D.e.continuousOn.isOpen_inter_preimage D.e.open_source (isOpen_interior.prod isOpen_Iio)
    have hqN₁ : D.e.symm (z, c) ∈ N₁ :=
      ⟨D.e.map_target ht, by rw [mem_preimage, D.e.right_inv ht]; exact ⟨hzint, hcb⟩⟩
    obtain ⟨N, hN, hNN₁, hloc'⟩ := D.hloc z hz c hc hq N₁ (hN₁o.mem_nhds hqN₁)
    have hWJ1 : WeakSrc L₁ L₂ src
        (interior N₁ ∩ {p | p ∈ D.e.source ∧ c < (D.e p).2}) G := by
      refine weakSrc_mono hG ?_
      rintro p ⟨hp1, hp2, hp3⟩
      rw [hN₁o.interior_eq] at hp1
      exact Or.inr ((D.mem_up_iff).2 ⟨hp2, hp1.2.1, hp3, hp1.2.2⟩)
    obtain ⟨F₂, hF₂, hF₂e⟩ := hloc' G hWJ1
    have hD'o : IsOpen (interior N) := isOpen_interior
    have hD's : interior N ⊆ D.e.source := fun p hp => (hNN₁ (interior_subset hp)).1
    have hqD' : D.e.symm (z, c) ∈ interior N := mem_interior_iff_mem_nhds.2 hN
    obtain ⟨u, ε, hu, hzu, hε, hεb, hsub, hbox⟩ :=
      D.exists_box hD'o hD's hqD' ht (sub_pos.2 hcb)
    have hcmem : ∀ z' ∈ u, (z', c) ∈ u ×ˢ Ioo (c - ε) (c + ε) := fun z' hz' =>
      ⟨hz', ⟨by linarith, by linarith⟩⟩
    have huK : u ⊆ interior D.Kz := by
      intro z' hz'
      have h1 := (hNN₁ (interior_subset (hbox (D.mem_box (hcmem z' hz'))))).2
      rw [mem_preimage, D.e.right_inv (hsub (hcmem z' hz'))] at h1
      exact h1.1
    have hS : IsOpen (D.box u c ε ∩ D.N0s) := (D.box_open hu hsub).inter D.N0s_open
    have hwjB : WeakSrc L₁ L₂ src (D.box u c ε) F₂ := weakSrc_mono hF₂ hbox
    have h1 : F₂ =ᵐ[volume.restrict (D.box u c ε ∩ {p | p ∈ D.e.source ∧ c < (D.e p).2})] G :=
      ae_restrict_of_ae_restrict_of_subset (inter_subset_inter hbox subset_rfl) hF₂e
    have h2 : F₂ =ᵐ[volume.restrict (D.box u c ε ∩ D.N0s)] G := by
      have hloc2 : ∀ q ∈ D.box u c ε ∩ D.N0s, ∃ V : Set (P n), IsOpen V ∧ q ∈ V ∧
          V ⊆ D.box u c ε ∩ D.N0s ∧ (F₂ - G) =ᵐ[volume.restrict V] 0 := by
        rintro q ⟨hqB, hqN⟩
        obtain ⟨hqx1, hqx2⟩ := D.box_e hsub hqB
        set z' := (D.e q).1 with hz'def
        set s := (D.e q).2 with hsdef
        have hqe : D.e.symm (z', s) = q := D.e.left_inv hqN.2
        have hz'K : z' ∈ D.Kz := interior_subset (huK hqx1)
        have hts : (z', s) ∈ D.e.target := hsub ⟨hqx1, hqx2⟩
        have hsb : s ≤ D.b := by linarith [hqx2.2]
        have hmono := D.hmono z' hz'K s hsb hts (by rw [hqe]; exact hqN.1)
        set s₁ := max s (c + ε / 2) with hs₁
        have hs₁c : s₁ < c + ε := max_lt hqx2.2 (by linarith)
        have hs₁b : s₁ ≤ D.b := by linarith
        have hseg : ∀ t ∈ Icc s s₁, (z', t) ∈ D.e.target ∧
            D.e.symm (z', t) ∈ D.box u c ε ∩ D.N0s := by
          intro t ht
          obtain ⟨ht1, ht2⟩ := hmono t ⟨ht.1, ht.2.trans hs₁b⟩
          exact ⟨ht1, D.mem_box ⟨hqx1, ⟨by linarith [hqx2.1, ht.1], by linarith [ht.2]⟩⟩, ht2,
            D.e.map_target ht1⟩
        have hs₁s : s ≤ s₁ := le_max_left _ _
        have hs₁mem := hseg s₁ ⟨hs₁s, le_rfl⟩
        have hOo : IsOpen ((D.box u c ε ∩ D.N0s) ∩ {p | p ∈ D.e.source ∧ c < (D.e p).2}) :=
          hS.inter (D.above_open c)
        have hOmem : D.e.symm (z', s₁) ∈
            (D.box u c ε ∩ D.N0s) ∩ {p | p ∈ D.e.source ∧ c < (D.e p).2} := by
          refine ⟨hs₁mem.2, D.e.map_target hs₁mem.1, ?_⟩
          rw [D.e.right_inv hs₁mem.1]
          exact lt_of_lt_of_le (by linarith) (le_max_right s (c + ε / 2))
        have hSs : D.box u c ε ∩ D.N0s ⊆ D.e.source := inter_subset_right.trans inter_subset_right
        have hsubO : (D.box u c ε ∩ D.N0s) ∩ {p | p ∈ D.e.source ∧ c < (D.e p).2} ⊆
            interior N ∩ {p | p ∈ D.e.source ∧ c < (D.e p).2} :=
          fun p hp => ⟨hbox hp.1.1, hp.2⟩
        have hOag : F₂ =ᵐ[volume.restrict ((D.box u c ε ∩ D.N0s) ∩
            {p | p ∈ D.e.source ∧ c < (D.e p).2})] G :=
          ae_restrict_of_ae_restrict_of_subset hsubO hF₂e
        obtain ⟨O', hO', hmem, hO'S, hag⟩ := D.vert hS hSs
          (weakSrc_mono hwjB inter_subset_left)
          (weakSrc_mono hG (inter_subset_right.trans subset_union_left)) z' hs₁s hseg
          ⟨_, hOo, hOmem, inter_subset_left, hOag⟩
        rw [hqe] at hmem
        refine ⟨O', hO', hmem, hO'S, ?_⟩
        filter_upwards [hag] with p hp
        simp [hp]
      have := PG.ae_zero_of_local hloc2
      filter_upwards [this] with p hp
      exact sub_eq_zero.1 hp
    have hcov : D.box u c ε ∩ D.dom c ⊆
        (D.box u c ε ∩ {p | p ∈ D.e.source ∧ c < (D.e p).2}) ∪ (D.box u c ε ∩ D.N0s) := by
      rintro p ⟨hpB, hp | hp⟩
      · exact Or.inr ⟨hpB, hp⟩
      · obtain ⟨h1, -, h3, -⟩ := (D.mem_up_iff).1 hp
        exact Or.inl ⟨hpB, h1, h3⟩
    refine ⟨u, ε, F₂, hu, hzu, hε, hsub, hwjB, ?_, Or.inl ⟨huK, by linarith⟩⟩
    exact ae_restrict_of_ae_restrict_of_subset hcov ((ae_restrict_union_iff _ _ (fun x => F₂ x = G x)).2 ⟨h1, h2⟩)


/-- Crossing the level `c`: a solution on `dom c` extends over a collar `[c - δ, c]` of the band. -/
theorem cross_step {c : ℝ} (hc : c ∈ Icc D.a D.b) (hCl : D.Cl c) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R : Set (P n), IsOpen R ∧ R ⊆ D.e.source ∧ D.N0s ⊆ R ∧
      ∃ H : P n → ℂ, WeakSrc L₁ L₂ src R H ∧ H =ᵐ[volume.restrict D.N0s] D.F ∧
        ∀ z ∈ D.Kz, ∀ s ∈ Icc (max (c - δ) D.a) D.b, D.e.symm (z, s) ∈ R := by
  classical
  obtain ⟨G, hG, he⟩ := hCl
  have hd := fun z (hz : z ∈ D.Kz) => D.datum_exists hc hG hz
  choose! W ε Fz hWo hzW hε hsub hwj hag hcase using hd
  obtain ⟨t, htK, hcov⟩ := D.hKz.elim_nhds_subcover W
    (fun z hz => (hWo z hz).mem_nhds (hzW z hz))
  have hBo : ∀ i ∈ t, IsOpen (D.box (W i) c (ε i)) := fun i hi =>
    D.box_open (hWo i (htK i hi)) (hsub i (htK i hi))
  have hBs : ∀ i ∈ t, D.box (W i) c (ε i) ⊆ D.e.source := fun i hi =>
    D.box_sub_source (hsub i (htK i hi))
  have hpair : ∀ i ∈ t, ∀ j ∈ t,
      Fz i =ᵐ[volume.restrict (D.box (W i) c (ε i) ∩ D.box (W j) c (ε j))] Fz j := by
    intro i hi j hj
    have hiK := htK i hi
    have hjK := htK j hj
    have hloc : ∀ q ∈ D.box (W i) c (ε i) ∩ D.box (W j) c (ε j), ∃ V : Set (P n), IsOpen V ∧
        q ∈ V ∧ V ⊆ D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∧
        (Fz i - Fz j) =ᵐ[volume.restrict V] 0 := by
      rintro q ⟨hqi, hqj⟩
      by_cases hqd : q ∈ D.dom c
      · refine ⟨D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩ D.dom c,
          ((hBo i hi).inter (hBo j hj)).inter (D.dom_open c), ⟨⟨hqi, hqj⟩, hqd⟩,
          inter_subset_left, ?_⟩
        have e1 : Fz i =ᵐ[volume.restrict (D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩
            D.dom c)] G :=
          ae_restrict_of_ae_restrict_of_subset (show D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩ D.dom c ⊆ D.box (W i) c (ε i) ∩ D.dom c from fun p hp => ⟨hp.1.1, hp.2⟩) (hag i hiK)
        have e2 : Fz j =ᵐ[volume.restrict (D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩
            D.dom c)] G :=
          ae_restrict_of_ae_restrict_of_subset (show D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩ D.dom c ⊆ D.box (W j) c (ε j) ∩ D.dom c from fun p hp => ⟨hp.1.2, hp.2⟩) (hag j hjK)
        filter_upwards [e1, e2] with p h1 h2
        simp [h1, h2]
      · have hAi : W i ⊆ interior D.Kz ∧ c + ε i ≤ D.b :=
          (hcase i hiK).resolve_right (fun h => hqd (h hqi))
        have hAj : W j ⊆ interior D.Kz ∧ c + ε j ≤ D.b :=
          (hcase j hjK).resolve_right (fun h => hqd (h hqj))
        obtain ⟨hqx1, hqx2⟩ := D.box_e (hsub i hiK) hqi
        obtain ⟨hqy1, hqy2⟩ := D.box_e (hsub j hjK) hqj
        set z' := (D.e q).1 with hz'def
        set s := (D.e q).2 with hsdef
        have hqe : D.e.symm (z', s) = q := D.e.left_inv (hBs i hi hqi)
        have hε' : 0 < min (ε i) (ε j) := lt_min (hε i hiK) (hε j hjK)
        have hsε : s - c < min (ε i) (ε j) :=
          lt_min (by linarith [hqx2.2]) (by linarith [hqy2.2])
        set s₁ := max s (c + min (ε i) (ε j) / 2) with hs₁
        have hs₁lt : s₁ < c + min (ε i) (ε j) := max_lt (by linarith) (by linarith)
        have hmi := min_le_left (ε i) (ε j)
        have hmj := min_le_right (ε i) (ε j)
        have hs₁s : s ≤ s₁ := le_max_left _ _
        have hs₁c : c + min (ε i) (ε j) / 2 ≤ s₁ := le_max_right _ _
        have hseg : ∀ t' ∈ Icc s s₁, (z', t') ∈ D.e.target ∧
            D.e.symm (z', t') ∈ D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) := by
          intro t' ht'
          have h1 : (z', t') ∈ W i ×ˢ Ioo (c - ε i) (c + ε i) :=
            ⟨hqx1, ⟨by linarith [hqx2.1, ht'.1], by linarith [ht'.2]⟩⟩
          have h2 : (z', t') ∈ W j ×ˢ Ioo (c - ε j) (c + ε j) :=
            ⟨hqy1, ⟨by linarith [hqy2.1, ht'.1], by linarith [ht'.2]⟩⟩
          exact ⟨hsub i hiK h1, D.mem_box h1, D.mem_box h2⟩
        have hs₁mem := hseg s₁ ⟨hs₁s, le_rfl⟩
        have hdom : D.e.symm (z', s₁) ∈ D.dom c :=
          Or.inr (D.mem_up (hAi.1 hqx1) (by linarith) (by linarith) hs₁mem.1)
        have hSo : IsOpen (D.box (W i) c (ε i) ∩ D.box (W j) c (ε j)) :=
          (hBo i hi).inter (hBo j hj)
        have hOo : IsOpen (D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩ D.dom c) :=
          hSo.inter (D.dom_open c)
        have e1 : Fz i =ᵐ[volume.restrict (D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩
            D.dom c)] G :=
          ae_restrict_of_ae_restrict_of_subset (show D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩ D.dom c ⊆ D.box (W i) c (ε i) ∩ D.dom c from fun p hp => ⟨hp.1.1, hp.2⟩) (hag i hiK)
        have e2 : Fz j =ᵐ[volume.restrict (D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩
            D.dom c)] G :=
          ae_restrict_of_ae_restrict_of_subset (show D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ∩ D.dom c ⊆ D.box (W j) c (ε j) ∩ D.dom c from fun p hp => ⟨hp.1.2, hp.2⟩) (hag j hjK)
        obtain ⟨O', hO', hmem, hO'S, hag'⟩ := D.vert hSo
          (inter_subset_left.trans (hBs i hi))
          (weakSrc_mono (hwj i hiK) inter_subset_left)
          (weakSrc_mono (hwj j hjK) inter_subset_right) z' hs₁s hseg
          ⟨_, hOo, ⟨hs₁mem.2, hdom⟩, inter_subset_left, e1.trans e2.symm⟩
        rw [hqe] at hmem
        refine ⟨O', hO', hmem, hO'S, ?_⟩
        filter_upwards [hag'] with p hp
        simp [hp]
    have := PG.ae_zero_of_local hloc
    filter_upwards [this] with p hp
    exact sub_eq_zero.1 hp
  have hfold : ∀ s : Finset Z, s ⊆ t → ∃ H : P n → ℂ,
      WeakSrc L₁ L₂ src (D.dom c ∪ ⋃ i ∈ s, D.box (W i) c (ε i)) H ∧
      H =ᵐ[volume.restrict (D.dom c)] G ∧
      ∀ i ∈ s, H =ᵐ[volume.restrict (D.box (W i) c (ε i))] Fz i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨G, by simpa using hG, Filter.EventuallyEq.rfl, by simp⟩
    | insert j s hjs ih =>
      intro hst
      obtain ⟨H, hH, hHG, hHF⟩ := ih ((Finset.subset_insert j s).trans hst)
      have hjt : j ∈ t := hst (Finset.mem_insert_self j s)
      have hjK := htK j hjt
      have hst' : ∀ i ∈ s, i ∈ t := fun i hi => hst (Finset.mem_insert_of_mem hi)
      have hD₁ : IsOpen (D.dom c ∪ ⋃ i ∈ s, D.box (W i) c (ε i)) :=
        (D.dom_open c).union (isOpen_biUnion fun i hi => hBo i (hst' i hi))
      have hag' : H =ᵐ[volume.restrict ((D.dom c ∪ ⋃ i ∈ s, D.box (W i) c (ε i)) ∩
          D.box (W j) c (ε j))] Fz j := by
        have hset : (D.dom c ∪ ⋃ i ∈ s, D.box (W i) c (ε i)) ∩ D.box (W j) c (ε j) =
            (D.dom c ∩ D.box (W j) c (ε j)) ∪
              ⋃ i ∈ s, (D.box (W i) c (ε i) ∩ D.box (W j) c (ε j)) := by
          ext p
          simp only [mem_inter_iff, mem_union, mem_iUnion]
          constructor
          · rintro ⟨h | ⟨i, hi, h⟩, hj⟩
            · exact Or.inl ⟨h, hj⟩
            · exact Or.inr ⟨i, hi, h, hj⟩
          · rintro (⟨h, hj⟩ | ⟨i, hi, h, hj⟩)
            · exact ⟨Or.inl h, hj⟩
            · exact ⟨Or.inr ⟨i, hi, h⟩, hj⟩
        rw [hset]
        refine (ae_restrict_union_iff _ _ (fun x => H x = Fz j x)).2 ⟨?_, ?_⟩
        · have a1 := ae_restrict_of_ae_restrict_of_subset
            (inter_subset_left : D.dom c ∩ D.box (W j) c (ε j) ⊆ D.dom c) hHG
          have a2 := ae_restrict_of_ae_restrict_of_subset
            (inter_comm (D.dom c) (D.box (W j) c (ε j)) ▸ subset_rfl :
              D.dom c ∩ D.box (W j) c (ε j) ⊆ D.box (W j) c (ε j) ∩ D.dom c) (hag j hjK)
          filter_upwards [a1, a2] with p h1 h2
          rw [h1, h2]
        · refine (ae_restrict_biUnion_finset_iff (fun i => D.box (W i) c (ε i) ∩
            D.box (W j) c (ε j)) s (fun x => H x = Fz j x)).2 fun i hi => ?_
          have b1 := ae_restrict_of_ae_restrict_of_subset
            (inter_subset_left : D.box (W i) c (ε i) ∩ D.box (W j) c (ε j) ⊆
              D.box (W i) c (ε i)) (hHF i hi)
          filter_upwards [b1, hpair i (hst' i hi) j hjt] with p h1 h2
          rw [h1, h2]
      have hD₁U : D.dom c ∪ ⋃ i ∈ s, D.box (W i) c (ε i) ⊆ UU U :=
        union_subset ((D.dom_sub_source c).trans D.hsrc)
          (iUnion₂_subset fun i hi => (hBs i (hst' i hi)).trans D.hsrc)
      obtain ⟨H', hH', e1, e2⟩ := weakSrc_glue2 D.h₁ D.h₂ D.hs hD₁ (hBo j hjt) hD₁U
        ((hBs j hjt).trans D.hsrc) hH (hwj j hjK) hag'
      have hU : D.dom c ∪ ⋃ i ∈ insert j s, D.box (W i) c (ε i) =
          (D.dom c ∪ ⋃ i ∈ s, D.box (W i) c (ε i)) ∪ D.box (W j) c (ε j) := by
        ext p
        simp only [mem_union, mem_iUnion, Finset.mem_insert]
        constructor
        · rintro (h | ⟨i, (rfl | hi), h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨i, hi, h⟩)
        · rintro ((h | ⟨i, hi, h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨i, Or.inr hi, h⟩
          · exact Or.inr ⟨j, Or.inl rfl, h⟩
      refine ⟨H', hU ▸ hH', ?_, ?_⟩
      · exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
          (subset_union_left : D.dom c ⊆ D.dom c ∪ ⋃ i ∈ s, D.box (W i) c (ε i)) e1) hHG
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi'
        · exact e2
        · refine Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset ?_ e1) (hHF i hi')
          exact (subset_biUnion_of_mem (u := fun i => D.box (W i) c (ε i)) hi').trans
            (subset_union_right : (⋃ i ∈ s, D.box (W i) c (ε i)) ⊆ D.dom c ∪ ⋃ i ∈ s, D.box (W i) c (ε i))
  obtain ⟨H, hH, hHG, hHF⟩ := hfold t subset_rfl
  have hδ0' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ ∀ i ∈ t, δ < ε i :=
    hδ0'.and ((Finset.eventually_all t).2 fun i hi =>
      nhdsWithin_le_nhds (Iio_mem_nhds (hε i (htK i hi))))
  obtain ⟨δ, hδ0, hδε⟩ := hδ.exists
  refine ⟨δ, hδ0, D.dom c ∪ ⋃ i ∈ t, D.box (W i) c (ε i),
    (D.dom_open c).union (isOpen_biUnion hBo),
    union_subset (D.dom_sub_source c) (iUnion₂_subset hBs),
    (subset_union_left : D.N0s ⊆ D.dom c).trans subset_union_left, H, hH, ?_, ?_⟩
  · exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
      (subset_union_left : D.N0s ⊆ D.dom c) hHG) he
  · intro z hz s hs
    have hbt : (z, s) ∈ D.e.target := D.hband ⟨hz, ⟨le_trans (le_max_right _ _) hs.1, hs.2⟩⟩
    by_cases hsc : s ≤ c
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcov hz)
      refine Or.inr (mem_biUnion hi (D.mem_box ⟨hzi, ⟨?_, ?_⟩⟩))
      · have := hδε i hi
        have := le_trans (le_max_left _ _) hs.1
        linarith
      · linarith [hε i (htK i hi)]
    · push Not at hsc
      by_cases hz' : z ∈ interior D.Kz ∧ s < D.b
      · exact Or.inl (Or.inr (D.mem_up hz'.1 hsc hz'.2 hbt))
      · refine Or.inl (Or.inl ⟨?_, D.e.map_target hbt⟩)
        by_cases hsb : s = D.b
        · rw [hsb]; exact D.htop z hz
        · have hzf : z ∈ frontier D.Kz := by
            refine ⟨subset_closure hz, fun hzi => hz' ⟨hzi, lt_of_le_of_ne hs.2 hsb⟩⟩
          exact D.hlat z hzf s ⟨le_trans (le_max_right _ _) hs.1, hs.2⟩


/-- The descent over the levels. -/
theorem main : ∃ R : Set (P n), IsOpen R ∧ R ⊆ D.e.source ∧ ∃ H : P n → ℂ,
    WeakSrc L₁ L₂ src R H ∧ H =ᵐ[volume.restrict D.N0s] D.F ∧
      ∀ z ∈ D.Kz, ∀ s ∈ Icc D.a D.b, D.e.symm (z, s) ∈ R := by
  classical
  let S : Set ℝ := {c | c ∈ Icc D.a D.b ∧ D.Cl c}
  have hbS : D.b ∈ S := ⟨⟨D.hab, le_rfl⟩, D.Cl_top⟩
  have hne : S.Nonempty := ⟨_, hbS⟩
  have hbdd : BddBelow S := ⟨D.a, fun c hc => hc.1.1⟩
  have hstar : sInf S ∈ Icc D.a D.b :=
    ⟨le_csInf hne fun c hc => hc.1.1, csInf_le hbdd hbS⟩
  have hall : ∀ c' ∈ Ioc (sInf S) D.b, D.Cl c' := by
    intro c' hc'
    obtain ⟨c, hcS, hcc⟩ := exists_lt_of_csInf_lt hne hc'.1
    exact D.Cl_mono hcS.2 hcc.le
  have hCl : D.Cl (sInf S) := by
    rcases lt_or_eq_of_le hstar.2 with h | h
    · exact D.limit_step hstar h hall
    · rw [h]; exact D.Cl_top
  obtain ⟨δ, hδ, R, hRo, hRs, hNR, H, hH, hHe, hcov⟩ := D.cross_step hstar hCl
  have hstar_a : sInf S = D.a := by
    by_contra hne'
    have hlt : D.a < sInf S := lt_of_le_of_ne hstar.1 (Ne.symm hne')
    set c'' := max (sInf S - δ) D.a with hc''
    have hc''I : c'' ∈ Icc D.a D.b :=
      ⟨le_max_right _ _, max_le (by linarith [hstar.2]) D.hab⟩
    have hdom : D.dom c'' ⊆ R := by
      rintro p (hp | hp)
      · exact hNR hp
      · obtain ⟨h1, h2, h3, h4⟩ := (D.mem_up_iff).1 hp
        have := hcov (D.e p).1 (interior_subset h2) (D.e p).2 ⟨h3.le, h4.le⟩
        have hpp : D.e.symm (D.e p) = p := D.e.left_inv h1
        simpa [hpp] using this
    have hClc : D.Cl c'' := ⟨H, weakSrc_mono hH hdom, hHe⟩
    have := csInf_le hbdd (show c'' ∈ S from ⟨hc''I, hClc⟩)
    have h3 : c'' < sInf S := max_lt (by linarith) hlt
    linarith
  refine ⟨R, hRo, hRs, H, hH, hHe, ?_⟩
  intro z hz s hs
  apply hcov z hz s
  rw [hstar_a, max_eq_right (by linarith : D.a - δ ≤ D.a)]
  exact hs

end SBand
end LocalCalderon.Thm21.Geom.C8.SB

namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.C8.Src
set_option linter.unusedVariables false
variable {n : ℕ}

/-- **C6** (first paragraph of Remark A.3).  Continuous product coordinates
`e : P n ⇀ Z × ℝ` (`(z, s)`), a compact band `Kz × [a, b]`, a joint solution `F` on the open
prescribed region `N₀`, which contains the top level and the lateral boundary and is preserved by
increasing `s` at fixed `z` (also just below the band).  If every point of a level outside `N₀`
admits local extension across that level (the output form of C5 `prop_germ` with
`ρ = s - c`), the solution extends to a neighbourhood of the band.  The uniform-width addendum
(second paragraph) is folded into C8 (DESIGN.md).  The proof uses A2 `productUCP` twice
(overlapping extensions agree; uniqueness above a level). -/
theorem src_band_gluing {L₁ L₂ : Op n} {U : Opens (E n)} {src : P n → ℂ} (h₁ : L₁.Admissible U)
    (h₂ : L₂.Admissible U) {Z : Type} [TopologicalSpace Z]
    (e : OpenPartialHomeomorph (P n) (Z × ℝ))
    (hsrc : e.source ⊆ ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag)
    (Kz : Set Z) (hKz : IsCompact Kz) (a b : ℝ) (hab : a ≤ b)
    (hband : Kz ×ˢ Icc a b ⊆ e.target)
    (hs : L2LocOn (UU U) src)
    (N₀ : Set (P n)) (hN₀ : IsOpen N₀) (hN₀U : N₀ ⊆ UU U) (F : P n → ℂ)
    (hF : WeakSrc L₁ L₂ src N₀ F)
    (htop : ∀ z ∈ Kz, e.symm (z, b) ∈ N₀)
    (hlat : ∀ z ∈ frontier Kz, ∀ c ∈ Icc a b, e.symm (z, c) ∈ N₀)
    (hmono : ∀ z ∈ Kz, ∀ c ≤ b, (z, c) ∈ e.target → e.symm (z, c) ∈ N₀ →
      ∀ c' ∈ Icc c b, (z, c') ∈ e.target ∧ e.symm (z, c') ∈ N₀)
    (hloc : ∀ z ∈ Kz, ∀ c ∈ Icc a b, e.symm (z, c) ∉ N₀ →
      ∀ N₁ ∈ 𝓝 (e.symm (z, c)), ∃ N ∈ 𝓝 (e.symm (z, c)), N ⊆ N₁ ∧
        ∀ F₁ : P n → ℂ,
          WeakSrc L₁ L₂ src (interior N₁ ∩ {p | p ∈ e.source ∧ c < (e p).2}) F₁ →
          ∃ F₂ : P n → ℂ, WeakSrc L₁ L₂ src (interior N) F₂ ∧
            F₂ =ᵐ[volume.restrict (interior N ∩ {p | p ∈ e.source ∧ c < (e p).2})] F₁) :
    ∃ N : Set (P n), IsOpen N ∧ e.symm '' (Kz ×ˢ Icc a b) ⊆ N ∧
      ∃ F' : P n → ℂ, WeakSrc L₁ L₂ src (N₀ ∪ N) F' ∧ F' =ᵐ[volume.restrict N₀] F := by
  let D : C8.SB.SBand L₁ L₂ U src Z :=
    ⟨h₁, h₂, hs, e, hsrc, Kz, hKz, a, b, hab, hband, N₀, hN₀, hN₀U, F, hF, htop, hlat, hmono,
      hloc⟩
  obtain ⟨R, hRo, hRs, H, hH, hHe, hcov⟩ := D.main
  have hag : F =ᵐ[volume.restrict (N₀ ∩ R)] H := by
    have hsub : N₀ ∩ R ⊆ D.N0s := fun p hp => ⟨hp.1, hRs hp.2⟩
    exact Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub hHe)
  obtain ⟨H', hH', e1, e2⟩ := weakSrc_glue2 h₁ h₂ hs hN₀ hRo hN₀U
    (hRs.trans hsrc) hF hH hag
  refine ⟨R, hRo, ?_, H', hH', e1⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hcov x.1 (mem_prod.1 hx).1 x.2 (mem_prod.1 hx).2

end LocalCalderon.Thm21.Geom
