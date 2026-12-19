module

public import Proof.LocalCalderon.ENodeE7TestsAt
public import Proof.LocalCalderon.ENodeE7Alg2
import Mathlib

/-! # E7: the point of contact (TeX 1327–1420)

`contact_sym` proves `ContactStmt` with the additional hypothesis that the matrices `D_j` are
symmetric on the charts (as `Dbal ω g = ω √det g g⁻¹` is).  Without it the antisymmetric part of
`C = D₂ - D₁` is invisible to `ℰ` but counted in `J`, see the report. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

variable {n : ℕ}

theorem p1_mono (c : Fin n) : p1 c = mono (Pi.single c 1) := by
  funext x
  simp [p1, mono, coordC_apply, Pi.single_apply, pow_ite, Finset.prod_ite_eq']

theorem p3_mono (c : Fin n) : p3 c = mono (Pi.single c 3) := by
  funext x
  simp [p3, mono, coordC_apply, Pi.single_apply, pow_ite, Finset.prod_ite_eq']
  ring

theorem p2_mono (a b : Fin n) : p2 a b = mono (Pi.single a 1 + Pi.single b 1) := by
  funext x
  simp only [p2, mono, coordC_apply, Pi.add_apply, Pi.single_apply, pow_add, Finset.prod_mul_distrib,
    pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', Finset.mem_univ, if_true]

theorem sum_single (c : Fin n) (k : ℕ) : ∑ i, (Pi.single c k : Fin n → ℕ) i = k := by
  simp [Pi.single_apply]

namespace CSeq

variable {Fs : ℕ → CaseI n} {K : ℕ → ℝ} {Kc : ℝ} {m : ℕ} {sq : ℕ → ℝ} {y : ℕ → E n}
  (H : CSeq Fs K Kc m sq y)
include H

theorem lo_T (hn : 1 ≤ n) (hm0 : 2 * n + 12 ≤ m) {Cm' : ℝ}
    (hTB : ∀ j, (Fs j).S.TestBound (Fs j).T (Fs j).Sop m (sq j) 1 0 (Fs j).S.C.Y (Fs j).Jc 0 Cm')
    {u : E n → ℂ} (hu : ContDiff ℝ ∞ u) (hBB : BB Fs (fun _ => u)) (ν : Fin n → ℕ)
    (hν : ∑ i, ν i ≤ 3) (hun : u = mono ν) : Lo Fs y H.dd 3 (fun j => gE (Fs j) u) := by
  have hG := BB_gE H.conv hBB
  obtain ⟨η, hη⟩ := exists_goodBump (n := n) (m * (n + 1))
  choose Cb hCb using fun a => exists_bound_iteratedFDeriv hη.smooth hη.hasCompactSupport a
  set Cη := ∑ a ∈ Finset.range 6, |Cb a| with hCη
  have hCη' : ∀ a ≤ 5, ∀ w, ‖iteratedFDeriv ℝ a η w‖ ≤ Cη := fun a ha w =>
    ((hCb a w).trans (le_abs_self _)).trans (Finset.single_le_sum
      (f := fun a => |Cb a|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  obtain ⟨M, hM⟩ := hG.2 (m * (n + 1) + 4)
  have hMu := UF.to_unif Fs (P := fun p => jn (m * (n + 1) + 4) (gE (Fs p.1) u) p.2 ≤ M) hM
  refine ⟨hG.1, LO.of_le_mul H.dd_nonneg H.S1_eps (fun j => (H.eps_pos j).le)
    (C := Ctest n K m Cm' Cη M (∫ w, |η w|)) ?_⟩
  have hK := H.K0_pos
  filter_upwards [H.ev_Yh, H.ev_eps_lt one_pos, H.ev_eps_lt (half_pos (inv_pos.2 hK)), hMu]
    with j hyh he1 heρ hMj
  rw [H.dd_eq j]
  exact test_at hn (Fs j) (H.std j) hm0 (H.s0 j) (H.s1 j) (H.adm j) (hTB j) hyh rfl
    (H.eps_pos j) he1.le heρ hη hCη' hu ν hν hun hMj

end CSeq

/-- `ContactStmt` with symmetric `D_j` on the charts. -/
def ContactSymStmt (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (K : ℕ → ℝ) (Kc : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ Cm' : ℝ,
    ∀ (Fs : ℕ → CaseI n) (sq : ℕ → ℝ), (∀ j, (Fs j).S.Std K Kc) → CaseI.Conv Fs →
    (∀ j a, ∀ x ∈ (Fs j).S.C.Ω, ∀ i k, (Fs j).D a x i k = (Fs j).D a x k i) →
    (∀ j, 0 < sq j ∧ sq j ≤ 1 ∧
      (∀ y ∈ (Fs j).S.C.Y, (Fs j).Jr y ≤ (Fs j).S.C.r m (sq j) y ^ (((n : ℝ) + 1) / 2)) ∧
      ∀ s' ∈ Icc (0 : ℝ) 1,
        (∀ y ∈ (Fs j).S.C.Y, (Fs j).Jr y ≤ (Fs j).S.C.r m s' y ^ (((n : ℝ) + 1) / 2)) →
          sq j ≤ s') →
    (∀ j, (Fs j).S.TestBound (Fs j).T (Fs j).Sop m (sq j) 1 0 (Fs j).S.C.Y (Fs j).Jc 0 Cm') →
    False

/-- **E7** for symmetric coefficient matrices. -/
theorem contact_sym : ContactSymStmt n := by
  intro hn K Kc
  refine ⟨2 * n + 12, fun m hm _ Cm' Fs sq hStd hC hsym hsq hTB => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hex : ∀ j, ∃ y ∈ (Fs j).S.C.Y, (Fs j).Jr y = (Fs j).S.C.r m (sq j) y ^ pe n := fun j =>
    contact_exists (Fs j) m (hsq j).1 (hsq j).2.1 (hsq j).2.2.2 (hsq j).2.2.1
  choose y hyY hyeq using hex
  have H : CSeq Fs K Kc m sq y :=
    { std := hStd, conv := hC, hm := by omega, s0 := fun j => (hsq j).1,
      s1 := fun j => (hsq j).2.1, adm := fun j => (hsq j).2.2.1,
      minimal := fun j => (hsq j).2.2.2, yY := hyY, eq := hyeq }
  have hR : ∀ j, ∀ x ∈ (Fs j).S.C.Ω, ‖x‖ ≤ K 0 := H.hR
  have hT1 : ∀ c, Lo Fs y H.dd 3 (fun j => gE (Fs j) (p1 c)) := fun c =>
    H.lo_T hn1 hm hTB (contDiff_p1 c) (BB_p1 hR c) _ (by rw [sum_single]; norm_num) (p1_mono c)
  have hT3 : ∀ c, Lo Fs y H.dd 3 (fun j => gE (Fs j) (p3 c)) := fun c =>
    H.lo_T hn1 hm hTB (contDiff_p3 c) (BB_p3 hR c) _ (by rw [sum_single]) (p3_mono c)
  have hT2 : ∀ a b, Lo Fs y H.dd 3 (fun j => gE (Fs j) (p2 a b)) := fun a b =>
    H.lo_T hn1 hm hTB (contDiff_p2 a b) (BB_p2 hR a b) _
      (by simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]; norm_num) (p2_mono a b)
  have hJ := lo_Jr hn hC hR H.yΩ H.dd_nonneg hsym H.ob_X3 H.ob_Y3 H.lo_X2 hT1 hT2 hT3
  obtain ⟨j, hj⟩ := (hJ (1 / 2) (by norm_num)).exists
  have hpos := H.dd_pos j
  change H.dd j ≤ 1 / 2 * H.dd j at hj
  linarith

end LocalCalderon.Thm21.Geom.E7
