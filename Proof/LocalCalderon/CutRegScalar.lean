module

public import Proof.LocalCalderon.Thm21LeavesRadius
import Proof.LocalCalderon.CollarD1Radius
import Mathlib

/-! # Cut regularity: weighted jets of `w_s^m` (scalar part)

The derivatives of `g_s = w_s'` (a logistic function at scale `s`) satisfy
`|g_s^{(k)}| ≤ S_k w_s^{-k}`; from this, `|(w_s^a)^{(i)}| ≤ c_i a^i w_s^{a-i}` uniformly in `a`,
`s` and `t`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.CutReg
open LocalCalderon.Thm21 Set Filter
open scoped ContDiff Topology

/-- The logistic function at scale `s`: the derivative of `wS s`. -/
def gS (s t : ℝ) : ℝ := Real.exp (t / s) / (1 + Real.exp (t / s))

theorem hasDerivAt_gS {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (gS s) (gS s t * (1 - gS s t) / s) t := by
  have h1 : HasDerivAt (fun t => Real.exp (t / s)) (Real.exp (t / s) / s) t := by
    have := ((hasDerivAt_id t).div_const s).exp
    simpa [div_eq_mul_inv, mul_comm] using this
  have h2 := h1.div (h1.const_add 1) (by positivity)
  have h3 : HasDerivAt (gS s) _ t := h2
  refine h3.congr_deriv ?_
  unfold gS
  have : (1 + Real.exp (t / s)) ≠ 0 := by positivity
  field_simp

theorem gS_nonneg (s t : ℝ) : 0 ≤ gS s t := by unfold gS; positivity

theorem gS_le_one (s t : ℝ) : gS s t ≤ 1 := by
  unfold gS
  rw [div_le_one (by positivity)]
  linarith

theorem contDiff_gS {s : ℝ} (_hs : 0 < s) : ContDiff ℝ ∞ (gS s) := by
  unfold gS
  have h : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (t / s)) := by
    fun_prop
  exact h.div (contDiff_const.add h) (fun t => by positivity)

/-- Iterated derivatives of `gS` are `s^{-(i+1)} g (1-g) P_i(g)` for a polynomial `P_i`. -/
theorem iter_gS (i : ℕ) : ∃ P : Polynomial ℝ, ∀ s : ℝ, 0 < s → ∀ t : ℝ,
    iteratedDeriv (i + 1) (gS s) t =
      (s ^ (i + 1))⁻¹ * (gS s t * (1 - gS s t) * P.eval (gS s t)) := by
  induction i with
  | zero =>
    refine ⟨1, fun s hs t => ?_⟩
    rw [iteratedDeriv_one, (hasDerivAt_gS hs t).deriv]
    simp [div_eq_inv_mul]
  | succ i ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨(1 - 2 * Polynomial.X) * P + Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative P, ?_⟩
    intro s hs t
    have hfun : iteratedDeriv (i + 1) (gS s) =
        fun t => (s ^ (i + 1))⁻¹ * (gS s t * (1 - gS s t) * P.eval (gS s t)) :=
      funext (hP s hs)
    rw [iteratedDeriv_succ, hfun]
    have hg := hasDerivAt_gS hs t
    have hP' : HasDerivAt (fun t => P.eval (gS s t))
        (Polynomial.eval (gS s t) (Polynomial.derivative P) * (gS s t * (1 - gS s t) / s)) t :=
      (Polynomial.hasDerivAt P (gS s t)).comp t hg
    have h3 : HasDerivAt (fun t => (s ^ (i + 1))⁻¹ * (gS s t * (1 - gS s t) * P.eval (gS s t))) _ t :=
      (((hg.mul (hg.const_sub 1)).mul hP').const_mul ((s ^ (i + 1))⁻¹))
    rw [h3.deriv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have : s ≠ 0 := hs.ne'
    simp only [Pi.mul_apply]
    field_simp
    ring


/-- `wS s` has derivative `gS s`. -/
theorem hasDerivAt_wS' {s : ℝ} (hs : 0 < s) (t : ℝ) : HasDerivAt (wS s) (gS s t) t :=
  RadiusAux.hasDerivAt_wS s t hs.ne'

theorem contDiff_wS' {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (wS s) :=
  LocalCalderon.Thm21.Geom.D1.contDiff_wS hs

/-- `(w/s)^a g(1-g)` is bounded uniformly. -/
theorem ell_g_bound (a : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (wS s t / s) ^ a * (gS s t * (1 - gS s t)) ≤ a.factorial * Real.exp 1 := by
  set u := t / s with hu
  have hw : wS s t / s = Real.log (1 + Real.exp u) := by
    unfold wS; rw [← hu]; field_simp
  rw [hw]
  have hE : 0 < Real.exp u := Real.exp_pos u
  have hgp : gS s t * (1 - gS s t) = Real.exp u / (1 + Real.exp u) ^ 2 := by
    unfold gS; rw [← hu]; field_simp; ring
  rw [hgp]
  have hell0 : 0 ≤ Real.log (1 + Real.exp u) := Real.log_nonneg (by linarith)
  have hfac : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero a)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hp0 : 0 ≤ Real.exp u / (1 + Real.exp u) ^ 2 := by positivity
  rcases le_total u 0 with hu0 | hu0
  · have hE1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu0
    have hl1 : Real.log (1 + Real.exp u) ≤ 1 := by
      have : Real.log (1 + Real.exp u) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
      linarith [Real.log_two_lt_d9]
    have hq : Real.exp u / (1 + Real.exp u) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc Real.log (1 + Real.exp u) ^ a * (Real.exp u / (1 + Real.exp u) ^ 2)
        ≤ 1 ^ a * 1 := by gcongr
      _ = 1 := by simp
      _ ≤ a.factorial * Real.exp 1 := by nlinarith
  · have hE1 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have hl1 : Real.log (1 + Real.exp u) ≤ u + 1 := by
      have h2 : Real.log (1 + Real.exp u) ≤ Real.log (2 * Real.exp u) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) hE.ne', Real.log_exp] at h2
      linarith [Real.log_two_lt_d9]
    have hq : Real.exp u / (1 + Real.exp u) ^ 2 ≤ Real.exp (-u) := by
      rw [Real.exp_neg, div_le_iff₀ (by positivity)]
      have : Real.exp u * (Real.exp u)⁻¹ = 1 := mul_inv_cancel₀ hE.ne'
      have h3 : Real.exp u ≤ (Real.exp u)⁻¹ * (1 + Real.exp u) ^ 2 := by
        have : (Real.exp u)⁻¹ * (1 + Real.exp u) ^ 2 = (Real.exp u)⁻¹ + 2 + Real.exp u := by
          field_simp; ring
        rw [this]
        have : 0 < (Real.exp u)⁻¹ := inv_pos.mpr hE
        linarith
      exact h3
    have hpw : (u + 1) ^ a ≤ a.factorial * Real.exp (u + 1) := by
      have := Real.pow_div_factorial_le_exp (u + 1) (by linarith) a
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    calc Real.log (1 + Real.exp u) ^ a * (Real.exp u / (1 + Real.exp u) ^ 2)
        ≤ (u + 1) ^ a * Real.exp (-u) := by gcongr
      _ ≤ (a.factorial * Real.exp (u + 1)) * Real.exp (-u) := by gcongr
      _ = a.factorial * Real.exp 1 := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Weighted bounds for the derivatives of `gS`. -/
theorem gS_weighted : ∃ S : ℕ → ℝ, (∀ k, 0 ≤ S k) ∧ ∀ k : ℕ, ∀ s : ℝ, 0 < s → ∀ t : ℝ,
    |iteratedDeriv k (gS s) t| ≤ S k * wS s t ^ (-(k : ℤ)) := by
  have h : ∀ k : ℕ, ∃ S : ℝ, 0 ≤ S ∧ ∀ s : ℝ, 0 < s → ∀ t : ℝ,
      |iteratedDeriv k (gS s) t| ≤ S * wS s t ^ (-(k : ℤ)) := by
    intro k
    cases k with
    | zero =>
      refine ⟨1, zero_le_one, fun s hs t => ?_⟩
      simp only [iteratedDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      rw [abs_of_nonneg (gS_nonneg s t)]
      exact gS_le_one s t
    | succ i =>
      obtain ⟨P, hP⟩ := iter_gS i
      obtain ⟨q, hq⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        P.continuous.continuousOn
      have hq0 : 0 ≤ q := (norm_nonneg _).trans (hq 0 ⟨le_rfl, zero_le_one⟩)
      refine ⟨q * (i + 1).factorial * Real.exp 1, by positivity, fun s hs t => ?_⟩
      have hw : 0 < wS s t := RadiusAux.wS_pos s t hs
      have hg0 := gS_nonneg s t
      have hg1 := gS_le_one s t
      have hPb : |P.eval (gS s t)| ≤ q := by
        have := hq (gS s t) ⟨hg0, hg1⟩
        simpa using this
      have hb := ell_g_bound (i + 1) hs t
      rw [hP s hs t, zpow_neg, zpow_natCast]
      have hsp : 0 < s ^ (i + 1) := by positivity
      have hwp : 0 < wS s t ^ (i + 1) := by positivity
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hsp.le),
        abs_of_nonneg hg0, abs_of_nonneg (sub_nonneg.mpr hg1)]
      rw [← div_eq_mul_inv, le_div_iff₀ hwp]
      have e1 : wS s t ^ (i + 1) = s ^ (i + 1) * (wS s t / s) ^ (i + 1) := by
        rw [← mul_pow]; congr 1; field_simp
      rw [e1]
      have hn : 0 ≤ gS s t * (1 - gS s t) := mul_nonneg hg0 (sub_nonneg.mpr hg1)
      calc (s ^ (i + 1))⁻¹ * (gS s t * (1 - gS s t) * |P.eval (gS s t)|) *
            (s ^ (i + 1) * (wS s t / s) ^ (i + 1))
          = ((wS s t / s) ^ (i + 1) * (gS s t * (1 - gS s t))) * |P.eval (gS s t)| := by
            field_simp
        _ ≤ ((i + 1).factorial * Real.exp 1) * q := by
            gcongr
        _ = _ := by ring
  choose S hS0 hS using h
  exact ⟨S, hS0, hS⟩


theorem contDiff_wS_pow {s : ℝ} (hs : 0 < s) (a : ℕ) : ContDiff ℝ ∞ (fun τ => wS s τ ^ a) :=
  (contDiff_wS' hs).pow a

/-- Weighted jets of `w_s^a`: `|(w_s^a)^{(i)}| ≤ c_i a^i w_s^{a-i}`, uniformly in `a`, `s`, `t`. -/
theorem pow_jets : ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ (i a : ℕ) (s : ℝ), 0 < s → ∀ t : ℝ,
    |iteratedDeriv i (fun τ => wS s τ ^ a) t| ≤ c i * (a : ℝ) ^ i * wS s t ^ ((a : ℤ) - i) := by
  obtain ⟨S, hS0, hS⟩ := gS_weighted
  have key : ∀ N : ℕ, ∃ c : ℕ → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ i ≤ N, ∀ (a : ℕ) (s : ℝ), 0 < s →
      ∀ t : ℝ, |iteratedDeriv i (fun τ => wS s τ ^ a) t| ≤
        c i * (a : ℝ) ^ i * wS s t ^ ((a : ℤ) - i) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
      intro i hi a s hs t
      have : i = 0 := by omega
      subst this
      simp only [iteratedDeriv_zero, Nat.cast_zero, pow_zero, mul_one, one_mul, sub_zero]
      rw [abs_of_nonneg (pow_nonneg (RadiusAux.wS_pos s t hs).le a), zpow_natCast]
    | succ N ih =>
      obtain ⟨c, hc0, hc⟩ := ih
      let cn : ℝ := ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * c l * S (N - l)
      have hcn : 0 ≤ cn := Finset.sum_nonneg fun l _ => by
        have := hc0 l; have := hS0 (N - l); positivity
      refine ⟨fun i => if i = N + 1 then cn else c i, fun i => by
        by_cases h : i = N + 1 <;> simp [h, hcn, hc0], ?_⟩
      intro i hi a s hs t
      rcases Nat.lt_or_ge i (N + 1) with hlt | hge
      · have := hc i (by omega) a s hs t
        simpa [show i ≠ N + 1 by omega] using this
      · have hi' : i = N + 1 := by omega
        subst hi'
        simp only [ite_true]
        have hw : 0 < wS s t := RadiusAux.wS_pos s t hs
        cases a with
        | zero =>
          simp only [pow_zero]
          rw [iteratedDeriv_succ']
          have : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
            funext x; simp
          simp only [this]
          have : iteratedDeriv N (fun _ : ℝ => (0 : ℝ)) t = 0 := by
            rw [iteratedDeriv_eq_iteratedFDeriv]; simp
          simp [this]
        | succ a =>
          have hder : deriv (fun τ => wS s τ ^ (a + 1)) =
              fun τ => ((a : ℝ) + 1) * (wS s τ ^ a * gS s τ) := by
            funext τ
            have h : HasDerivAt (fun τ => wS s τ ^ (a + 1))
                (((a + 1 : ℕ) : ℝ) * wS s τ ^ (a + 1 - 1) * gS s τ) τ :=
              (hasDerivAt_wS' hs τ).pow (a + 1)
            rw [h.deriv]; simp; ring
          rw [iteratedDeriv_succ', hder, iteratedDeriv_const_mul_field]
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1)]
          have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
            (f := fun τ => wS s τ ^ a) (g := gS s) (contDiff_wS_pow hs a) (contDiff_gS hs) t
            (n := N) (by exact_mod_cast le_top)
          simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hmul
          have hterm : ∀ l ∈ Finset.range (N + 1),
              (N.choose l : ℝ) * |iteratedDeriv l (fun τ => wS s τ ^ a) t| *
                |iteratedDeriv (N - l) (gS s) t| ≤
              (N.choose l : ℝ) * c l * S (N - l) * (a : ℝ) ^ l * wS s t ^ (((a + 1 : ℕ) : ℤ) - (N + 1 : ℕ)) := by
            intro l hl
            have hl' : l ≤ N := by simpa [Nat.lt_succ_iff] using hl
            have h1 := hc l (by omega) a s hs t
            have h2 := hS (N - l) s hs t
            have hch : (0 : ℝ) ≤ N.choose l := Nat.cast_nonneg _
            have hcl := hc0 l
            have hSl := hS0 (N - l)
            have e : wS s t ^ ((a : ℤ) - l) * wS s t ^ (-((N - l : ℕ) : ℤ)) =
                wS s t ^ (((a + 1 : ℕ) : ℤ) - (N + 1 : ℕ)) := by
              rw [← zpow_add₀ hw.ne']; congr 1; push_cast; omega
            calc (N.choose l : ℝ) * |iteratedDeriv l (fun τ => wS s τ ^ a) t| *
                  |iteratedDeriv (N - l) (gS s) t|
                ≤ (N.choose l : ℝ) * (c l * (a : ℝ) ^ l * wS s t ^ ((a : ℤ) - l)) *
                    (S (N - l) * wS s t ^ (-((N - l : ℕ) : ℤ))) := by
                  gcongr
              _ = (N.choose l : ℝ) * c l * S (N - l) * (a : ℝ) ^ l *
                    (wS s t ^ ((a : ℤ) - l) * wS s t ^ (-((N - l : ℕ) : ℤ))) := by ring
              _ = _ := by rw [e]
          have hsum := (Finset.sum_le_sum hterm)
          have hpow : ∀ l ∈ Finset.range (N + 1), ((a : ℝ) + 1) * (a : ℝ) ^ l ≤ ((a : ℝ) + 1) ^ (N + 1) := by
            intro l hl
            have hl' : l ≤ N := by simpa [Nat.lt_succ_iff] using hl
            calc ((a : ℝ) + 1) * (a : ℝ) ^ l ≤ ((a : ℝ) + 1) * ((a : ℝ) + 1) ^ l := by
                  gcongr; linarith
              _ ≤ ((a : ℝ) + 1) * ((a : ℝ) + 1) ^ N := by
                  gcongr; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
              _ = _ := by ring
          calc ((a : ℝ) + 1) * |iteratedDeriv N (fun τ => wS s τ ^ a * gS s τ) t|
              ≤ ((a : ℝ) + 1) * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) *
                  |iteratedDeriv l (fun τ => wS s τ ^ a) t| * |iteratedDeriv (N - l) (gS s) t| := by
                gcongr
            _ ≤ ((a : ℝ) + 1) * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * c l * S (N - l) *
                  (a : ℝ) ^ l * wS s t ^ (((a + 1 : ℕ) : ℤ) - (N + 1 : ℕ)) := by gcongr
            _ = (∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * c l * S (N - l) *
                  (((a : ℝ) + 1) * (a : ℝ) ^ l)) * wS s t ^ (((a + 1 : ℕ) : ℤ) - (N + 1 : ℕ)) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ => by ring
            _ ≤ (∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * c l * S (N - l) *
                  ((a : ℝ) + 1) ^ (N + 1)) * wS s t ^ (((a + 1 : ℕ) : ℤ) - (N + 1 : ℕ)) := by
                gcongr with l hl
                · have := hc0 l; have := hS0 (N - l); positivity
                · exact hpow l hl
            _ = cn * (((a + 1 : ℕ) : ℝ)) ^ (N + 1) * wS s t ^ (((a + 1 : ℕ) : ℤ) - (N + 1 : ℕ)) := by
                rw [← Finset.sum_mul]; push_cast; ring
  choose c hc0 hc using key
  exact ⟨fun i => c i i, fun i => hc0 i i, fun i a s hs t => by
    simpa using hc i i le_rfl a s hs t⟩

end LocalCalderon.Thm21.Geom.CutReg
