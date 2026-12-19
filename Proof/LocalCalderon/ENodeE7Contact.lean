module

public import Proof.LocalCalderon.ENodeE7Unif
import Proof.LocalCalderon.Thm21LeavesRadius
import Mathlib

/-! # E7: the size `J`, the point of contact and the scalar limits -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- The exponent `p = (n+1)/2`. -/
def pe (n : ℕ) : ℝ := ((n : ℝ) + 1) / 2

theorem pe_pos : 0 < pe n := by unfold pe; positivity

theorem Jr_eq (F : CaseI n) (y : E n) :
    F.Jr y = (∑ i, ∑ k, jn 1 (fun z => F.D 1 z i k - F.D 0 z i k) y) +
      ∑ l, (jn 3 (fun z => F.U 1 l z - F.U 0 l z) y + jn 3 (fun z => F.V 1 l z - F.V 0 l z) y) := by
  unfold CaseI.Jr jn
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_range_succ, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_add_distrib]

theorem Jr_nonneg (F : CaseI n) (y : E n) : 0 ≤ F.Jr y := by
  rw [Jr_eq]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => jn_nonneg _ _ _)
    (Finset.sum_nonneg fun _ _ => add_nonneg (jn_nonneg _ _ _) (jn_nonneg _ _ _))

theorem Jr_W (F : CaseI n) {y : E n} (hy : y ∈ F.S.C.W) : F.Jr y = 0 := by
  have hW : F.S.C.W ∈ 𝓝 y := F.S.C.W_open.mem_nhds hy
  rw [Jr_eq]
  have h1 : ∀ i k, jn 1 (fun z => F.D 1 z i k - F.D 0 z i k) y = 0 := fun i k =>
    jn_eq_zero_of_eventually (Filter.mem_of_superset hW fun z hz => by
      simp [(F.agreeW z hz).1])
  have h2 : ∀ l, jn 3 (fun z => F.U 1 l z - F.U 0 l z) y = 0 := fun l =>
    jn_eq_zero_of_eventually (Filter.mem_of_superset hW fun z hz => by simp [F.UW l z hz])
  have h3 : ∀ l, jn 3 (fun z => F.V 1 l z - F.V 0 l z) y = 0 := fun l =>
    jn_eq_zero_of_eventually (Filter.mem_of_superset hW fun z hz => by simp [F.VW l z hz])
  simp [h1, h2, h3]

theorem cAt_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι) {f : ι → α → ℝ} {x : α}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finsetSum s h

theorem continuousAt_jn {O : Set (E n)} (hO : IsOpen O) {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f O) {y : E n} (hy : y ∈ O) (k : ℕ) : ContinuousAt (jn k f) y := by
  unfold jn
  refine cAt_sum _ fun a _ => ?_
  have h := (hf.contDiffAt (hO.mem_nhds hy)).iteratedFDeriv_right (m := 0) (i := a)
    (by simp)
  exact h.continuousAt.norm

theorem continuousAt_Jr (F : CaseI n) {y : E n} (hy : y ∈ F.S.C.Ω) : ContinuousAt F.Jr y := by
  have hO := F.S.C.Ω.isOpen
  have e : F.Jr = fun y => (∑ i, ∑ k, jn 1 (fun z => F.D 1 z i k - F.D 0 z i k) y) +
      ∑ l, (jn 3 (fun z => F.U 1 l z - F.U 0 l z) y + jn 3 (fun z => F.V 1 l z - F.V 0 l z) y) :=
    funext (Jr_eq F)
  rw [e]
  refine ContinuousAt.add (cAt_sum _ fun i _ => cAt_sum _ fun k _ =>
    continuousAt_jn hO ((F.smooth.1 1 i k).sub (F.smooth.1 0 i k)) hy 1)
    (cAt_sum _ fun l _ => ContinuousAt.add
      (continuousAt_jn hO ((F.smooth.2.2.1 1 l).sub (F.smooth.2.2.1 0 l)) hy 3)
      (continuousAt_jn hO ((F.smooth.2.2.2.1 1 l).sub (F.smooth.2.2.2.1 0 l)) hy 3))

/-! ## The point of contact -/

theorem r_eq_wS (C : Collar n) (m : ℕ) {s : ℝ} (hs : s ≠ 0) (y : E n) :
    C.r m s y = wS s (C.ψ y - C.t₀) ^ m := by
  simp [Collar.r, rS, hs, Collar.t]

theorem continuousAt_r_rpow (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) {y : E n}
    (hy : y ∈ C.Ωc) {p : ℝ} (hp : 0 ≤ p) :
    ContinuousAt (fun q : ℝ × E n => C.r m q.1 q.2 ^ p) (s, y) := by
  have hψ : ContinuousAt C.ψ y := C.ψ_smooth.continuousOn.continuousAt (C.Ωc.isOpen.mem_nhds hy)
  have hw : ContinuousAt (fun q : ℝ × E n => (wS q.1 (C.ψ q.2 - C.t₀) ^ m) ^ p) (s, y) := by
    unfold wS
    refine ContinuousAt.rpow_const (ContinuousAt.pow (continuousAt_fst.mul
      (ContinuousAt.log (continuousAt_const.add (ContinuousAt.rexp
        (((hψ.comp continuousAt_snd).sub continuousAt_const).div continuousAt_fst hs.ne')))
        (ne_of_gt (add_pos one_pos (Real.exp_pos _))))) m) (Or.inr hp)
  refine hw.congr ?_
  filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hs)] with q hq
  simp only [r_eq_wS C m hq.ne']

/-- **Contact point**: a minimal `s > 0` is attained somewhere on `Y`. -/
theorem contact_exists (F : CaseI n) (m : ℕ) {sq : ℝ} (h0 : 0 < sq) (h1 : sq ≤ 1)
    (hmin : ∀ s' ∈ Icc (0 : ℝ) 1,
      (∀ y ∈ F.S.C.Y, F.Jr y ≤ F.S.C.r m s' y ^ pe n) → sq ≤ s')
    (hadm : ∀ y ∈ F.S.C.Y, F.Jr y ≤ F.S.C.r m sq y ^ pe n) :
    ∃ y ∈ F.S.C.Y, F.Jr y = F.S.C.r m sq y ^ pe n := by
  by_contra hne
  push Not at hne
  have hlt : ∀ y ∈ F.S.C.Y, F.Jr y < F.S.C.r m sq y ^ pe n := fun y hy =>
    lt_of_le_of_ne (hadm y hy) (hne y hy)
  have hYc : ∀ y ∈ F.S.C.Y, y ∈ F.S.C.Ωc := fun y hy => by
    have := F.S.C.Y_def ▸ hy; exact this.1
  have key : ∀ y ∈ F.S.C.Y, ∀ᶠ q : ℝ × E n in 𝓝 (sq, y),
      F.Jr q.2 < F.S.C.r m q.1 q.2 ^ pe n := fun y hy => by
    have hJ : ContinuousAt (F.Jr ∘ Prod.snd) (sq, y) :=
      ContinuousAt.comp (x := (sq, y)) (continuousAt_Jr F (F.S.C.Ωc_sub (hYc y hy)))
        continuousAt_snd
    exact hJ.eventually_lt (continuousAt_r_rpow F.S.C m h0 (hYc y hy) pe_pos.le) (hlt y hy)
  have hev := F.S.C.Y_compact.eventually_forall_of_forall_eventually
    (P := fun s y => F.Jr y < F.S.C.r m s y ^ pe n) key
  obtain ⟨s, hs, hsI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (half_lt_self h0))).exists
  have := hmin s ⟨by linarith [hsI.1], by linarith [hsI.2]⟩ fun y hy => (hs y hy).le
  linarith [hsI.2]

/-! ## Uniform smallness of `J` -/

theorem S1_Jr {Fs : ℕ → CaseI n} (hC : CaseI.Conv Fs) :
    S1 (UF Fs) (fun p => (Fs p.1).Jr p.2) := by
  have hD : ∀ i k, SS Fs (fun j z => (Fs j).D 1 z i k - (Fs j).D 0 z i k) := fun i k =>
    ((SS_Dm hC 1 i k).sub (SS_Dm hC 0 i k)).congr fun _ _ _ => by ring
  have hU : ∀ l, SS Fs (fun j z => (Fs j).U 1 l z - (Fs j).U 0 l z) := fun l =>
    ((SS_Um hC 1 l).sub (SS_Um hC 0 l)).congr fun _ _ _ => by ring
  have hV : ∀ l, SS Fs (fun j z => (Fs j).V 1 l z - (Fs j).V 0 l z) := fun l =>
    ((SS_Vm hC 1 l).sub (SS_Vm hC 0 l)).congr fun _ _ _ => by ring
  refine ((S1.sum _ fun i _ => S1.sum _ fun k _ => (hD i k).2 1).add
    (S1.sum _ fun l _ => ((hU l).2 3).add ((hV l).2 3))).of_le fun p => le_of_eq (Jr_eq _ _)

end LocalCalderon.Thm21.Geom.E7
