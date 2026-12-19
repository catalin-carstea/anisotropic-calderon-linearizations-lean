module

public import Proof.LocalCalderon.ENodeE7Lim
public import Proof.LocalCalderon.ENodeE7Seq
import Mathlib

/-! # E7: the fields at the contact points

`|j³X| + |j³Y'| = O(d)` by inversion, and `|j²X| = o(d)` by the descent along the normal
(TeX 1359–1376). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric
open scoped ContDiff

variable {n : ℕ}

theorem jnU_le_Jr (F : CaseI n) (z : E n) (l : Fin n) :
    jn 3 (fun z => F.U 1 l z - F.U 0 l z) z ≤ F.Jr z := by
  rw [Jr_eq]
  have h1 : 0 ≤ ∑ i, ∑ k, jn 1 (fun z => F.D 1 z i k - F.D 0 z i k) z :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => jn_nonneg _ _ _
  have h2 : jn 3 (fun z => F.U 1 l z - F.U 0 l z) z ≤
      ∑ l, (jn 3 (fun z => F.U 1 l z - F.U 0 l z) z + jn 3 (fun z => F.V 1 l z - F.V 0 l z) z) :=
    (le_add_of_nonneg_right (jn_nonneg _ _ _)).trans (Finset.single_le_sum
      (f := fun l => jn 3 (fun z => F.U 1 l z - F.U 0 l z) z + jn 3 (fun z => F.V 1 l z - F.V 0 l z) z)
      (fun _ _ => add_nonneg (jn_nonneg _ _ _) (jn_nonneg _ _ _)) (Finset.mem_univ l))
  linarith

theorem jnV_le_Jr (F : CaseI n) (z : E n) (l : Fin n) :
    jn 3 (fun z => F.V 1 l z - F.V 0 l z) z ≤ F.Jr z := by
  rw [Jr_eq]
  have h1 : 0 ≤ ∑ i, ∑ k, jn 1 (fun z => F.D 1 z i k - F.D 0 z i k) z :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => jn_nonneg _ _ _
  have h2 : jn 3 (fun z => F.V 1 l z - F.V 0 l z) z ≤
      ∑ l, (jn 3 (fun z => F.U 1 l z - F.U 0 l z) z + jn 3 (fun z => F.V 1 l z - F.V 0 l z) z) :=
    (le_add_of_nonneg_left (jn_nonneg _ _ _)).trans (Finset.single_le_sum
      (f := fun l => jn 3 (fun z => F.U 1 l z - F.U 0 l z) z + jn 3 (fun z => F.V 1 l z - F.V 0 l z) z)
      (fun _ _ => add_nonneg (jn_nonneg _ _ _) (jn_nonneg _ _ _)) (Finset.mem_univ l))
  linarith

namespace CSeq

variable {Fs : ℕ → CaseI n} {K : ℕ → ℝ} {Kc : ℝ} {m : ℕ} {sq : ℕ → ℝ} {y : ℕ → E n}
  (H : CSeq Fs K Kc m sq y)
include H

theorem ev_small (k : ℕ) (a : Fin 2) (W : Fin 2 → ℕ → Fin n → E n → ℂ)
    (hW : ∀ l, SS Fs (fun j z => W a j l z - coordC l z)) :
    ∀ᶠ j in atTop, cst k * ∑ l, ∑ _i : Fin n,
      jn (k + 1) (fun z => W a j l z - coordC l z) (y j) ≤ 1 / 2 := by
  have h := ((S1.sum Finset.univ fun l _ => S1.sum (Finset.univ : Finset (Fin n)) fun _ _ =>
    (hW l).at H.yΩ (k + 1)).const_mul (cst_pos k).le) (1 / 2) (by norm_num)
  exact h

theorem ev_invX (k : ℕ) : ∀ᶠ j in atTop,
    ∑ l, jn k ((Fs j).X l) (y j) ≤ 2 * ∑ l, jn k (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (y j) := by
  filter_upwards [H.ev_small k 1 (fun a j => (Fs j).U a) (SS_Um H.conv 1)] with j hj
  exact jn_inv_diff (Fs j).S.C.Ω.isOpen (fun i => (Fs j).smooth.2.2.2.2.1 i)
    (fun i => (Fs j).smooth.2.2.1 0 i) (fun i => (Fs j).smooth.2.2.1 1 i)
    (fun l x hx => (Fs j).Xdef l x hx) (H.yΩ j) hj

theorem ev_invY (k : ℕ) : ∀ᶠ j in atTop,
    ∑ l, jn k ((Fs j).Yv l) (y j) ≤ 2 * ∑ l, jn k (fun z => (Fs j).V 1 l z - (Fs j).V 0 l z) (y j) := by
  filter_upwards [H.ev_small k 0 (fun a j => (Fs j).V a) (SS_Vm H.conv 0)] with j hj
  have h := jn_inv_diff (Fs j).S.C.Ω.isOpen (X := fun i z => -(Fs j).Yv i z)
    (fun i => ((Fs j).smooth.2.2.2.2.2 i).neg)
    (fun i => (Fs j).smooth.2.2.2.1 1 i) (fun i => (Fs j).smooth.2.2.2.1 0 i)
    (W₁ := fun l => (Fs j).V 0 l) (W₀ := fun l => (Fs j).V 1 l) (fun l x hx => by
      have := (Fs j).Ydef l x hx
      simp only [neg_mul, Finset.sum_neg_distrib, this]
      ring) (H.yΩ j) hj
  have e1 : ∀ l, jn k (fun z => -(Fs j).Yv l z) (y j) = jn k ((Fs j).Yv l) (y j) := fun l =>
    jn_neg _ _
  have e2 : ∀ l, jn k (fun z => (Fs j).V 0 l z - (Fs j).V 1 l z) (y j) =
      jn k (fun z => (Fs j).V 1 l z - (Fs j).V 0 l z) (y j) := fun l => by
    rw [← jn_neg (fun z => (Fs j).V 1 l z - (Fs j).V 0 l z)]
    congr 1; funext z; ring
  simp only [e1, e2] at h
  exact h

theorem ob_X3 (l : Fin n) : Ob Fs y H.dd 3 (fun j => (Fs j).X l) := by
  refine ⟨fun j => (Fs j).smooth.2.2.2.2.1 l, 2 * n, ?_⟩
  filter_upwards [H.ev_invX 3] with j hj
  have h1 : jn 3 ((Fs j).X l) (y j) ≤ ∑ l, jn 3 ((Fs j).X l) (y j) :=
    Finset.single_le_sum (f := fun l => jn 3 ((Fs j).X l) (y j)) (fun _ _ => jn_nonneg _ _ _)
      (Finset.mem_univ l)
  have h2 : ∑ l, jn 3 (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (y j) ≤ n * H.dd j := by
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => jn 3 (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (y j)) (H.dd j)
      fun l _ => jnU_le_Jr _ _ l
    simpa using this
  nlinarith

theorem ob_Y3 (l : Fin n) : Ob Fs y H.dd 3 (fun j => (Fs j).Yv l) := by
  refine ⟨fun j => (Fs j).smooth.2.2.2.2.2 l, 2 * n, ?_⟩
  filter_upwards [H.ev_invY 3] with j hj
  have h1 : jn 3 ((Fs j).Yv l) (y j) ≤ ∑ l, jn 3 ((Fs j).Yv l) (y j) :=
    Finset.single_le_sum (f := fun l => jn 3 ((Fs j).Yv l) (y j)) (fun _ _ => jn_nonneg _ _ _)
      (Finset.mem_univ l)
  have h2 : ∑ l, jn 3 (fun z => (Fs j).V 1 l z - (Fs j).V 0 l z) (y j) ≤ n * H.dd j := by
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => jn 3 (fun z => (Fs j).V 1 l z - (Fs j).V 0 l z) (y j)) (H.dd j)
      fun l _ => jnV_le_Jr _ _ l
    simpa using this
  nlinarith

/-- The descent bound for the jets of `U₂ - U₁` of order at most two. -/
theorem seg_U {j : ℕ} (hyh : y j ∈ (Fs j).S.C.Yh) (l : Fin n) {a : ℕ} (ha : a ≤ 2) :
    ‖iteratedFDeriv ℝ a (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (y j)‖ ≤
      Cseg K m (pe n) * (sq j + H.eps j) * H.dd j := by
  have hs : ContDiffOn ℝ ∞ (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (Fs j).S.C.Ω :=
    ((Fs j).smooth.2.2.1 1 l).sub ((Fs j).smooth.2.2.1 0 l)
  have hYΩ : ∀ z ∈ (Fs j).S.C.Y, z ∈ (Fs j).S.C.Ω := fun z hz =>
    (Fs j).S.C.Ωc_sub (Y_sub_Ωc _ hz)
  have h := seg_bound (Fs j).S.C (H.std j).bounded (H.std j).marg H.hm (H.s0 j) pe_pos (H.adm j)
    hyh (f := iteratedFDeriv ℝ a (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z))
    (fun z hz => ((cda (Fs j).S.C.Ω.isOpen hs (hYΩ z hz) (k := 1 + a)).iteratedFDeriv_right
      (m := 1) (i := a) (by push_cast; rfl)).differentiableAt (by simp))
    (fun z hz => (norm_le_jn (by omega) _ _).trans (jnU_le_Jr _ z l))
    (fun z hz => by
      rw [norm_fderiv_iteratedFDeriv]
      exact (norm_le_jn (by omega) _ _).trans (jnU_le_Jr _ z l))
  rw [← H.eq j] at h
  exact h

theorem lo_X2 (l : Fin n) : Lo Fs y H.dd 2 (fun j => (Fs j).X l) := by
  refine ⟨fun j => (Fs j).smooth.2.2.2.2.1 l, ?_⟩
  have he : S1 atTop (fun j => sq j + H.eps j) := H.S1_sq.add H.S1_eps
  refine LO.of_le_mul H.dd_nonneg he (fun j => add_nonneg (H.s0 j).le (H.eps_pos j).le)
    (C := 2 * (n * (3 * Cseg K m (pe n)))) ?_
  filter_upwards [H.ev_invX 2, H.ev_Yh] with j hj hyh
  have h1 : jn 2 ((Fs j).X l) (y j) ≤ ∑ l, jn 2 ((Fs j).X l) (y j) :=
    Finset.single_le_sum (f := fun l => jn 2 ((Fs j).X l) (y j)) (fun _ _ => jn_nonneg _ _ _)
      (Finset.mem_univ l)
  set B := Cseg K m (pe n) * (sq j + H.eps j) * H.dd j with hB
  have h2 : ∀ l, jn 2 (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (y j) ≤ 3 * B := by
    intro l
    unfold jn
    have := Finset.sum_le_card_nsmul (Finset.range 3)
      (fun a => ‖iteratedFDeriv ℝ a (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (y j)‖) B
      fun a ha => H.seg_U hyh l (by simp at ha; omega)
    simpa using this
  have h3 : ∑ l, jn 2 (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (y j) ≤ n * (3 * B) := by
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun l => jn 2 (fun z => (Fs j).U 1 l z - (Fs j).U 0 l z) (y j)) (3 * B) fun l _ => h2 l
    simpa using this
  calc jn 2 ((Fs j).X l) (y j) ≤ 2 * (n * (3 * B)) := by linarith
    _ = _ := by rw [hB]; ring

end CSeq

end LocalCalderon.Thm21.Geom.E7
