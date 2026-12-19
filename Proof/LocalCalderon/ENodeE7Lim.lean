module

public import Proof.LocalCalderon.ENodeE7Tests
import Proof.LocalCalderon.Thm21LeavesRadius
import Mathlib

/-! # E7: the contact sequence and its scalar limits

Along the sequence, `s_j → 0`, `d_j = J(y_j) → 0`, `ε_j = w_{s_j}(t(y_j)) → 0` and eventually
`y_j ∈ ½Y` (TeX 1334–1342). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric
open scoped ContDiff

variable {n : ℕ}

/-- The data at the points of contact. -/
structure CSeq (Fs : ℕ → CaseI n) (K : ℕ → ℝ) (Kc : ℝ) (m : ℕ) (sq : ℕ → ℝ) (y : ℕ → E n) :
    Prop where
  std : ∀ j, (Fs j).S.Std K Kc
  conv : CaseI.Conv Fs
  hm : 1 ≤ m
  s0 : ∀ j, 0 < sq j
  s1 : ∀ j, sq j ≤ 1
  adm : ∀ j, ∀ z ∈ (Fs j).S.C.Y, (Fs j).Jr z ≤ (Fs j).S.C.r m (sq j) z ^ pe n
  minimal : ∀ j, ∀ s' ∈ Icc (0 : ℝ) 1,
    (∀ z ∈ (Fs j).S.C.Y, (Fs j).Jr z ≤ (Fs j).S.C.r m s' z ^ pe n) → sq j ≤ s'
  yY : ∀ j, y j ∈ (Fs j).S.C.Y
  eq : ∀ j, (Fs j).Jr (y j) = (Fs j).S.C.r m (sq j) (y j) ^ pe n

namespace CSeq

variable {Fs : ℕ → CaseI n} {K : ℕ → ℝ} {Kc : ℝ} {m : ℕ} {sq : ℕ → ℝ} {y : ℕ → E n}
  (H : CSeq Fs K Kc m sq y)
include H

/-- `ε_j = w_{s_j}(t(y_j))`. -/
def eps (_H : CSeq Fs K Kc m sq y) (j : ℕ) : ℝ :=
  wS (sq j) ((Fs j).S.C.ψ (y j) - (Fs j).S.C.t₀)

/-- `d_j = J(y_j)`. -/
def dd (_H : CSeq Fs K Kc m sq y) (j : ℕ) : ℝ := (Fs j).Jr (y j)

theorem yΩ (j : ℕ) : y j ∈ (Fs j).S.C.Ω :=
  (Fs j).S.C.Ωc_sub (Y_sub_Ωc _ (H.yY j))

theorem eps_pos (j : ℕ) : 0 < H.eps j := RadiusAux.wS_pos _ _ (H.s0 j)

theorem dd_eq (j : ℕ) : H.dd j = (H.eps j ^ m) ^ pe n := by
  rw [dd, H.eq j, r_eq_wS _ m (H.s0 j).ne']; rfl

theorem dd_pos (j : ℕ) : 0 < H.dd j := by
  rw [H.dd_eq]; exact Real.rpow_pos_of_pos (pow_pos (H.eps_pos j) m) _

theorem dd_nonneg (j : ℕ) : 0 ≤ H.dd j := (H.dd_pos j).le

theorem hR (j : ℕ) : ∀ x ∈ (Fs j).S.C.Ω, ‖x‖ ≤ K 0 := fun x hx => by
  have := (H.std j).bounded.2.2.2.2.2.1 hx
  rw [mem_ball, dist_zero_right] at this; exact this.le

theorem K0_pos : 0 < K 0 := lt_of_le_of_lt (norm_nonneg _) (by
  have := (H.std 0).bounded.2.2.2.2.2.1 (H.yΩ 0)
  rwa [mem_ball, dist_zero_right] at this)

theorem S1_sq : S1 atTop sq := by
  intro c hc
  set c' := min c 1 with hc'
  have hc'p : 0 < c' := lt_min hc one_pos
  set ρ := (wS c' (-1 / 64) ^ m) ^ pe n with hρ
  have hρp : 0 < ρ := Real.rpow_pos_of_pos (pow_pos (RadiusAux.wS_pos _ _ hc'p) m) _
  have hJ := UF.to_unif Fs (P := fun p => (Fs p.1).Jr p.2 ≤ ρ) (S1_Jr H.conv ρ hρp)
  filter_upwards [hJ] with j hj
  refine (H.minimal j c' ⟨hc'p.le, min_le_right _ _⟩ fun z hz => ?_).trans (min_le_left _ _)
  by_cases hψ : (Fs j).S.C.ψ z < 0
  · rw [Jr_W _ ((H.std j).cstd.negW z hz hψ)]
    exact Real.rpow_nonneg (by
      rw [r_eq_wS _ m hc'p.ne']; exact pow_nonneg (RadiusAux.wS_pos _ _ hc'p).le _) _
  · push Not at hψ
    refine (hj z ((Fs j).S.C.Ωc_sub (Y_sub_Ωc _ hz))).trans ?_
    rw [r_eq_wS _ m hc'p.ne']
    have ht : (-1 / 64 : ℝ) ≤ (Fs j).S.C.ψ z - (Fs j).S.C.t₀ := by
      linarith [(Fs j).S.C.t₀_small]
    exact Real.rpow_le_rpow (pow_nonneg (RadiusAux.wS_pos _ _ hc'p).le _)
      (pow_le_pow_left₀ (RadiusAux.wS_pos _ _ hc'p).le
        ((RadiusAux.strictMono_wS c' hc'p).monotone ht) _) (pe_pos (n := n)).le

theorem S1_dd : S1 atTop H.dd :=
  (S1_Jr H.conv).comp (f := fun j => (j, y j)) (UF.tendsto Fs H.yΩ)

theorem S1_eps : S1 atTop H.eps := by
  intro c hc
  have hcp : 0 < (c ^ m) ^ pe n := Real.rpow_pos_of_pos (pow_pos hc m) _
  filter_upwards [H.S1_dd _ (half_pos hcp)] with j hj
  by_contra hlt
  push Not at hlt
  have : (c ^ m) ^ pe n ≤ H.dd j := by
    rw [H.dd_eq]
    exact Real.rpow_le_rpow (pow_nonneg hc.le _) (pow_le_pow_left₀ hc.le hlt.le _) (pe_pos (n := n)).le
  linarith

theorem ev_eps_lt {c : ℝ} (hc : 0 < c) : ∀ᶠ j in atTop, H.eps j < c := by
  filter_upwards [H.S1_eps _ (half_pos hc)] with j hj
  linarith

theorem ev_Yh : ∀ᶠ j in atTop, y j ∈ (Fs j).S.C.Yh := by
  have hK := H.K0_pos
  filter_upwards [H.ev_eps_lt (half_pos (inv_pos.2 hK))] with j hj
  by_contra hn
  rcases (Fs j).S.C.outer ⟨H.yY j, hn⟩ with hW | ht
  · have := H.dd_pos j
    rw [dd, Jr_W _ hW] at this
    exact lt_irrefl _ this
  · have h1 : (K 0)⁻¹ ≤ (Fs j).S.C.t₀ := (H.std j).bounded.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := RadiusAux.le_wS (sq j) ((Fs j).S.C.ψ (y j) - (Fs j).S.C.t₀) (H.s0 j)
    simp only [mem_ofPred_eq] at ht
    have : (K 0)⁻¹ / 2 < H.eps j := by
      unfold eps; linarith
    linarith

end CSeq

end LocalCalderon.Thm21.Geom.E7
