module

public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.CutRegGeom
public import Proof.LocalCalderon.CutRegRadius
public import Proof.LocalCalderon.CutRegFdb
import Proof.LocalCalderon.CollarD4Affine
import Mathlib

/-! # Cut regularity (`cutReg`)

`θ = θ₀(d(x,y)/r(y))` is `C^∞` for `y ∈ Y°` with `|∂^k θ| ≤ C_k r(y)^{-k}`, uniformly.
Cases: `x = y` or far (cutoff locally constant), the BG regime (smooth distance, Faà di Bruno).
-/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
open LocalCalderon.Thm21.Geom.CutReg
variable {n : ℕ}

namespace CutReg

theorem zpow_anti' {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {e : ℤ} (he : e ≤ 0) : b ^ e ≤ a ^ e := by
  obtain ⟨N, hN⟩ := Int.exists_eq_neg_ofNat he
  rw [hN, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  exact inv_anti₀ (pow_pos ha N) (pow_le_pow_left₀ ha.le hab N)

theorem norm_iteratedFDeriv_snd_le {f : E n → ℝ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x y : E n} (hy : y ∈ Ω) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun q : P n => f q.2) (x, y)‖ ≤ ‖iteratedFDeriv ℝ i f y‖ := by
  let g : P n →L[ℝ] E n := ContinuousLinearMap.snd ℝ (E n) (E n)
  have hS : IsOpen (g ⁻¹' Ω) := hΩ.preimage g.continuous
  have hmain := ContinuousLinearMap.iteratedFDerivWithin_comp_right (n := (i : ℕ∞ω)) g
    (hf.of_le (by exact_mod_cast le_top)) hΩ.uniqueDiffOn hS.uniqueDiffOn
    (x := (x, y)) (show g (x, y) ∈ Ω from hy) (i := i) le_rfl
  have e1 : iteratedFDeriv ℝ i (fun q : P n => f q.2) (x, y) =
      iteratedFDerivWithin ℝ i (f ∘ g) (g ⁻¹' Ω) (x, y) := by
    rw [iteratedFDerivWithin_of_isOpen i hS (show (x, y) ∈ g ⁻¹' Ω from hy)]
    rfl
  have e2 : iteratedFDerivWithin ℝ i f Ω (g (x, y)) = iteratedFDeriv ℝ i f y :=
    iteratedFDerivWithin_of_isOpen i hΩ hy
  rw [e1, hmain, e2]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hg : ‖g‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ (E n) (E n)
  have hprod : ∏ _i : Fin i, ‖g‖ ≤ 1 := by
    simpa using pow_le_one₀ (norm_nonneg g) hg (n := i)
  calc ‖iteratedFDeriv ℝ i f (g (x, y))‖ * ∏ _i : Fin i, ‖g‖ ≤ ‖iteratedFDeriv ℝ i f y‖ * 1 := by
        gcongr
        exact le_of_eq rfl
    _ = _ := mul_one _

theorem theta_bound {θ : ℝ → ℝ} (hθ : IsStep θ) :
    ∃ Θ : ℕ → ℝ, ∀ i u, ‖iteratedFDeriv ℝ i θ u‖ ≤ Θ i := by
  have h : ∀ i : ℕ, ∃ M : ℝ, ∀ u, ‖iteratedFDeriv ℝ i θ u‖ ≤ M := by
    intro i
    have hc : Continuous (iteratedFDeriv ℝ i θ) := hθ.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (2 : ℝ)) (b := 3)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M 1, fun u => ?_⟩
    by_cases hu : u ∈ Icc (2 : ℝ) 3
    · exact (hM u hu).trans (le_max_left _ _)
    · rw [mem_Icc, not_and_or] at hu
      rcases hu with hu | hu
      · have hu' : u < 2 := not_le.mp hu
        have heq : θ =ᶠ[nhds u] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds hu'] with v hv using hθ.2.1 v (le_of_lt hv)
        rw [D4Local.iteratedFDeriv_congr_nhds heq]
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; simp
        · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
      · have hu' : 3 < u := not_le.mp hu
        have heq : θ =ᶠ[nhds u] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hu'] with v hv using hθ.2.2 v (le_of_lt hv)
        rw [D4Local.iteratedFDeriv_congr_nhds heq]
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; simp
        · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  choose M hM using h
  exact ⟨M, hM⟩

theorem const_case {f : P n → ℝ} {p : P n} {c : ℝ} (h : f =ᶠ[𝓝 p] fun _ => c) {B : ℕ → ℝ}
    (hB0 : |c| ≤ B 0) (hB : ∀ k, 0 ≤ B k) {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ∞ f p ∧ ∀ k : ℕ, ‖iteratedFDeriv ℝ k f p‖ ≤ B k * r ^ (-(k : ℤ)) := by
  refine ⟨contDiffAt_const.congr_of_eventuallyEq h, fun k => ?_⟩
  rw [D4Local.iteratedFDeriv_congr_nhds h]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
    exact hB0
  · rw [iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (hB k) (zpow_pos hr _).le

theorem r_pos' (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) (y : E n) : 0 < C.r m s y := by
  rw [BG.Collar_r_eq C hs]; exact pow_pos (RadiusAux.wS_pos s _ hs) m

theorem cut_eq {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ} {x y : E n}
    (hne : C.ed x y ≠ ⊤) (hr : 0 < C.r m s y) :
    C.cut θ₀ m s (x, y) = θ₀ (C.d x y / C.r m s y) := by
  unfold Collar.cut
  dsimp only
  split_ifs with h
  · rfl
  · rw [not_lt] at h
    have h3 : 3 * C.r m s y ≤ C.d x y := (ENNReal.ofReal_le_iff_le_toReal hne).1 h
    rw [hθ.2.2 _ ((le_div_iff₀ hr).2 (by linarith))]

theorem d_le_of_ed_le (C : Collar n) {x y : E n} {a : ℝ} (ha : 0 ≤ a)
    (h : C.ed x y ≤ ENNReal.ofReal a) : C.d x y ≤ a := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal ha] at this

theorem cut_regular_at (K : ℕ → ℝ) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) :
    ∃ (ρ₁ : ℝ) (Cj : ℕ → ℝ), 0 < ρ₁ ∧ (∀ k, 1 ≤ Cj k) ∧
      ∀ C : Collar n, C.Bounded K → ∀ m : ℕ, 1 ≤ m → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ p : P n,
        p.2 ∈ interior C.Y → C.r m s p.2 ≤ ρ₁ →
        ContDiffAt ℝ ∞ (C.cut θ₀ m s) p ∧
        ∀ k : ℕ, ‖iteratedFDeriv ℝ k (C.cut θ₀ m s) p‖ ≤ Cj k * C.r m s p.2 ^ (-(k : ℤ)) := by
  obtain ⟨ρ₁, Cd, hρ₁, hreg⟩ := dist_regime (n := n) K
  obtain ⟨Θ, hΘ⟩ := theta_bound hθ
  choose C₁ hC₁pos hC₁ using fun k : ℕ => radius_jets (n := n) K k
  let Θ' : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), |Θ i|
  let Cd' : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), |Cd j|
  let Cj : ℕ → ℝ := fun k => max (fdbConst k (Θ' k) (Cd' k) (C₁ k)) 1
  refine ⟨ρ₁, Cj, hρ₁, fun k => le_max_right _ _, ?_⟩
  intro C hC m hm s hs p hp hrle
  obtain ⟨x₀, y₀⟩ := p
  dsimp only at hp hrle
  have hsp : 0 < s := hs.1
  have hRpos : ∀ y, 0 < C.r m s y := r_pos' C hsp
  have hopen : IsOpen {q : P n | q.2 ∈ interior C.Y} := isOpen_interior.preimage continuous_snd
  have hRsm : ContDiffOn ℝ ∞ (fun q : P n => C.r m s q.2) {q : P n | q.2 ∈ interior C.Y} :=
    (r_contDiffOn C hsp).comp contDiff_snd.contDiffOn
      (fun q hq => Y_sub_Ωc C (interior_subset hq))
  have hnp : {q : P n | q.2 ∈ interior C.Y} ∈ 𝓝 (x₀, y₀) := hopen.mem_nhds hp
  have hRcont : ContinuousAt (fun q : P n => C.r m s q.2) (x₀, y₀) :=
    hRsm.continuousOn.continuousAt hnp
  have e1 : ∀ᶠ q in 𝓝 ((x₀, y₀) : P n), q.2 ∈ interior C.Y := hnp
  have hnorm : ContinuousAt (fun q : P n => ‖q.1 - q.2‖) (x₀, y₀) :=
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousAt
  have hCj1 : ∀ k, 1 ≤ Cj k := fun k => le_max_right _ _
  have hconst : ∀ {f : P n → ℝ} {c : ℝ}, f =ᶠ[𝓝 ((x₀, y₀) : P n)] (fun _ => c) → |c| ≤ 1 →
      ContDiffAt ℝ ∞ f (x₀, y₀) ∧
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k f (x₀, y₀)‖ ≤ Cj k * C.r m s y₀ ^ (-(k : ℤ)) := by
    intro f c h hc
    exact const_case h (B := Cj) (hc.trans (hCj1 0)) (fun k => zero_le_one.trans (hCj1 k)) (hRpos y₀)
  have hρ0 : (0 : ℝ) < C.r m s y₀ := hRpos y₀
  by_cases hA : x₀ = y₀
  · -- the cutoff vanishes near the diagonal
    subst hA
    have hL := LamC_pos (n := n) K
    have hsq : 0 < Real.sqrt (LamC n K) := Real.sqrt_pos.mpr hL
    have e2 : ∀ᶠ q in 𝓝 ((x₀, x₀) : P n), ‖q.1 - q.2‖ < RhoE n K := by
      refine hnorm.eventually_lt continuousAt_const ?_
      simpa using RhoE_pos (n := n) K
    have e3 : ∀ᶠ q in 𝓝 ((x₀, x₀) : P n), Real.sqrt (LamC n K) * ‖q.1 - q.2‖ < 2 * C.r m s q.2 := by
      refine (continuousAt_const.mul hnorm).eventually_lt (continuousAt_const.mul hRcont) ?_
      simp; exact hρ0
    have hz : (C.cut θ₀ m s) =ᶠ[𝓝 ((x₀, x₀) : P n)] fun _ => (0 : ℝ) := by
      filter_upwards [e1, e2, e3] with q hq2 hq3 hq4
      have hup := ed_upper C hC (interior_subset hq2) hq3
      have hne : C.ed q.1 q.2 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
      have hdle := d_le_of_ed_le C (by positivity) hup
      rw [show q = (q.1, q.2) from rfl, cut_eq hθ C hne (hRpos _)]
      apply hθ.2.1
      rw [div_le_iff₀ (hRpos _)]
      linarith
    exact hconst hz (by simp)
  by_cases hB : EC n K * C.r m s y₀ < ‖x₀ - y₀‖
  · -- the cutoff is 1 far from the diagonal
    have e2 : ∀ᶠ q in 𝓝 ((x₀, y₀) : P n), EC n K * C.r m s q.2 < ‖q.1 - q.2‖ :=
      (continuousAt_const.mul hRcont).eventually_lt hnorm hB
    have hz : (C.cut θ₀ m s) =ᶠ[𝓝 ((x₀, y₀) : P n)] fun _ => (1 : ℝ) := by
      filter_upwards [e2] with q hq
      have h4 := ed_lower C hC hq
      unfold Collar.cut
      have : ¬ C.ed q.1 q.2 < ENNReal.ofReal (3 * C.r m s q.2) := by
        rw [not_lt]
        exact le_trans (ENNReal.ofReal_le_ofReal (by linarith [hRpos q.2])) h4
      simp only [this, if_false]
    exact hconst hz (by simp)
  · -- the short regime
    rw [not_lt] at hB
    obtain ⟨hdsm, hfin, hdj⟩ := hreg C hC y₀ hp _ hρ0 hrle x₀ hA hB
    have hdcont : ContinuousAt (fun q : P n => C.d q.1 q.2) (x₀, y₀) := hdsm.continuousAt
    have hEq : (C.cut θ₀ m s) =ᶠ[𝓝 ((x₀, y₀) : P n)]
        fun q => θ₀ (C.d q.1 q.2 / C.r m s q.2) := by
      filter_upwards [hfin] with q hq
      rw [show q = (q.1, q.2) from rfl, cut_eq hθ C hq (hRpos _)]
    have hdnn : 0 ≤ C.d x₀ y₀ := ENNReal.toReal_nonneg
    by_cases hlt : C.d x₀ y₀ < 2 * C.r m s y₀
    · have e2 : ∀ᶠ q in 𝓝 ((x₀, y₀) : P n), C.d q.1 q.2 < 2 * C.r m s q.2 :=
        hdcont.eventually_lt (continuousAt_const.mul hRcont) hlt
      have hz : (C.cut θ₀ m s) =ᶠ[𝓝 ((x₀, y₀) : P n)] fun _ => (0 : ℝ) := by
        filter_upwards [hEq, e2] with q h1 h2
        rw [h1]
        apply hθ.2.1
        rw [div_le_iff₀ (hRpos _)]
        linarith
      exact hconst hz (by simp)
    rw [not_lt] at hlt
    by_cases hgt : 3 * C.r m s y₀ < C.d x₀ y₀
    · have e2 : ∀ᶠ q in 𝓝 ((x₀, y₀) : P n), 3 * C.r m s q.2 < C.d q.1 q.2 :=
        (continuousAt_const.mul hRcont).eventually_lt hdcont hgt
      have hz : (C.cut θ₀ m s) =ᶠ[𝓝 ((x₀, y₀) : P n)] fun _ => (1 : ℝ) := by
        filter_upwards [hEq, e2] with q h1 h2
        rw [h1]
        apply hθ.2.2
        rw [le_div_iff₀ (hRpos _)]
        linarith
      exact hconst hz (by simp)
    rw [not_lt] at hgt
    -- the quantitative regime `2r ≤ d ≤ 3r`
    have hRat : ContDiffAt ℝ ∞ (fun q : P n => C.r m s q.2) (x₀, y₀) :=
      hRsm.contDiffAt hnp
    have hF : ContDiffAt ℝ ∞ (fun q : P n => θ₀ (C.d q.1 q.2 / C.r m s q.2)) (x₀, y₀) :=
      hθ.1.contDiffAt.comp (x₀, y₀) (hdsm.div hRat hρ0.ne')
    refine ⟨hF.congr_of_eventuallyEq hEq, fun k => ?_⟩
    rw [D4Local.iteratedFDeriv_congr_nhds hEq]
    have hdk : ContDiffAt ℝ (k : ℕ∞ω) (fun q : P n => C.d q.1 q.2) (x₀, y₀) :=
      hdsm.of_le (by exact_mod_cast le_top)
    have hev : ∀ᶠ q in 𝓝 ((x₀, y₀) : P n),
        ContDiffAt ℝ (k : ℕ∞ω) (fun q : P n => C.d q.1 q.2) q :=
      hdk.eventually (by simp)
    obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 (hev.and e1)
    have hdV : ContDiffOn ℝ (k : ℕ∞ω) (fun q : P n => C.d q.1 q.2) V :=
      fun q hq => (hV hq).1.contDiffWithinAt
    have hRV : ContDiffOn ℝ (k : ℕ∞ω) (fun q : P n => C.r m s q.2) V :=
      (hRsm.of_le (by exact_mod_cast le_top)).mono (fun q hq => (hV hq).2)
    have hΘ' : ∀ i ≤ k, ∀ u, ‖iteratedFDeriv ℝ i θ₀ u‖ ≤ Θ' k := by
      intro i hi u
      refine (hΘ i u).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun i => |Θ i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have hCd' : 0 ≤ Cd' k := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdj' : ∀ j : ℕ, 1 ≤ j → j ≤ k →
        ‖iteratedFDeriv ℝ j (fun q : P n => C.d q.1 q.2) (x₀, y₀)‖ ≤
          Cd' k * C.r m s y₀ ^ (1 - (j : ℤ)) := by
      intro j hj1 hjk
      refine (hdj j hj1).trans ?_
      have hCdj : Cd j ≤ Cd' k := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |Cd i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega)))
      have hexp : (1 - (j : ℤ)) ≤ 0 := by omega
      have hz := zpow_anti' hρ0 (by linarith) hexp (b := C.d x₀ y₀)
      exact mul_le_mul hCdj hz (zpow_nonneg hdnn _) hCd'
    have hRj : ∀ i : ℕ, 1 ≤ i → i ≤ k →
        ‖iteratedFDeriv ℝ i (fun q : P n => C.r m s q.2) (x₀, y₀)‖ ≤
          C₁ k ^ i / C.r m s y₀ ^ (i - 1) := by
      intro i hi1 hik
      refine (norm_iteratedFDeriv_snd_le (f := C.r m s) isOpen_interior
        ((r_contDiffOn C hsp).mono (fun y hy => Y_sub_Ωc C (interior_subset hy))) hp i).trans ?_
      exact hC₁ k C hC m hm s hs y₀ (interior_subset hp) i hi1 hik
    have hfdb := fdb_cut k hθ.1 (Θ := Θ' k) hΘ' hCd' (C₁ := C₁ k) (hC₁pos k).le hVo hpV hdV hRV
      (fun q hq => hRpos q.2) hρ0 rfl
      (by rw [Real.norm_of_nonneg hdnn]; exact hgt) hdj' hRj
    refine hfdb.trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_pos hρ0 _).le

end CutReg

/-- Cut regularity: `θ` is smooth on `{y ∈ Y°}` and `|∂^k θ| ≤ C_k r^{-k}` uniformly in the
bounded class, for `m` large. -/
theorem cutReg (n : ℕ) : CutRegStmt n := by
  intro hn K θ₀ hθ
  obtain ⟨ρ₁, Cj, hρ₁, hCj1, hmain⟩ := CutReg.cut_regular_at (n := n) K hθ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hρ₁ BG.W0_lt_one
  refine ⟨max N 1, Cj, fun m hm s hs C hC => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have key : ∀ p : P n, p.2 ∈ interior C.Y →
      ContDiffAt ℝ ∞ (C.cut θ₀ m s) p ∧
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k (C.cut θ₀ m s) p‖ ≤ Cj k * C.r m s p.2 ^ (-(k : ℤ)) := by
    intro p hp
    refine hmain C hC m hm1 s hs p hp ?_
    refine (CutReg.r_le_W0pow C hs (interior_subset hp)).trans ?_
    exact ((pow_le_pow_of_le_one BG.W0_pos.le BG.W0_lt_one.le hmN).trans hN.le)
  refine ⟨fun p hp => (key p hp).1.contDiffWithinAt, fun k p hp => ?_⟩
  rw [Real.rpow_neg_natCast]
  exact (key p hp).2 k

end LocalCalderon.Thm21.Geom
