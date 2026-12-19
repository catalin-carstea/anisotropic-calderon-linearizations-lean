module
public import Proof.LocalCalderon.ENodeDefs
import Mathlib

/-! # E6 scaling argument: uniform quadratic test bounds for all `s` force the test pairings to
vanish near `0` (TeX 1277–1311).  Only the analytic part: `rS`-asymptotics and the passage
`s → 0`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace ENodeE6

theorem tendsto_rpow_exp (α β : ℝ) (hβ : 0 < β) :
    Tendsto (fun s : ℝ => s ^ α * Real.exp (-β / s)) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-α) β hβ
  have h2 : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  refine (h.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  simp only [Function.comp]
  rw [Real.inv_rpow hs'.le, Real.rpow_neg hs'.le, inv_inv, div_eq_mul_inv]

theorem wS_pos' {s t : ℝ} (hs : 0 < s) : 0 < wS s t :=
  mul_pos hs (Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos _)))

theorem wS_le_exp {s t : ℝ} (hs : 0 < s) : wS s t ≤ s * Real.exp (t / s) := by
  unfold wS
  have := Real.log_le_sub_one_of_pos (x := 1 + Real.exp (t / s)) (by positivity)
  nlinarith

theorem exp_le_wS {s t : ℝ} (hs : 0 < s) (ht : t ≤ 0) : s / 2 * Real.exp (t / s) ≤ wS s t := by
  unfold wS
  have hx : Real.exp (t / s) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg ht hs.le
  have h1 := Real.one_sub_inv_le_log_of_pos (x := 1 + Real.exp (t / s)) (by positivity)
  have h2 : Real.exp (t / s) / 2 ≤ 1 - (1 + Real.exp (t / s))⁻¹ := by
    have hp : 0 < Real.exp (t / s) := Real.exp_pos _
    rw [show 1 - (1 + Real.exp (t / s))⁻¹ = Real.exp (t / s) / (1 + Real.exp (t / s)) by field_simp; ring]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  nlinarith

theorem sqrt_one_add_le (X : ℝ) (hX : 0 ≤ X) : (1 + X) ^ (1 / 2 : ℝ) ≤ 1 + X ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hX, Real.sqrt_nonneg X]

theorem B_pow (s t₀ c : ℝ) (hs : 0 < s) :
    (s / 2 * Real.exp (-t₀ / s)) ^ (-c) = 2 ^ c * (s ^ (-c) * Real.exp (c * t₀ / s)) := by
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.div_rpow hs.le (by norm_num),
    ← Real.exp_mul, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have : -t₀ / s * -c = c * t₀ / s := by ring
  rw [this]; field_simp

theorem decay_bound (t₀ ts p μ : ℝ) (m : ℕ) (hm : 1 ≤ m) (ht₀ : 0 < t₀) (hts : 0 < ts)
    (hp : 0 < p) (hμ : 0 ≤ μ) (M : ℝ) (hM : 0 ≤ M) {s : ℝ} (hs : 0 < s) :
    (wS s (-ts) ^ m) ^ p * (1 + (wS s (-t₀) ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ) ≤
      s ^ ((m : ℝ) * p) * Real.exp (-((m : ℝ) * p * ts) / s) +
      (2 ^ ((m : ℝ) * μ / 2) * M ^ (1 / 2 : ℝ)) *
        (s ^ ((m : ℝ) * p - m * μ / 2) *
          Real.exp (-((m : ℝ) * (p * ts - μ * t₀ / 2)) / s)) := by
  set A := s * Real.exp (-ts / s) with hA
  set B := s / 2 * Real.exp (-t₀ / s) with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hR : wS s (-ts) ≤ A := wS_le_exp hs
  have hRpos : 0 < wS s (-ts) := wS_pos' hs
  have hρ : B ≤ wS s (-t₀) := exp_le_wS hs (by linarith)
  have hρpos : 0 < wS s (-t₀) := wS_pos' hs
  have h1 : (wS s (-ts) ^ m) ^ p ≤ (A ^ m) ^ p :=
    Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hRpos.le hR m) hp.le
  have h2 : (wS s (-t₀) ^ m) ^ (-μ) ≤ (B ^ m) ^ (-μ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_left₀ hBpos.le hρ m) (by linarith)
  have h3 : (1 + (wS s (-t₀) ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ) ≤
      1 + ((B ^ m) ^ (-μ)) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
    calc (1 + (wS s (-t₀) ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ)
        ≤ (1 + (B ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
          have := mul_le_mul_of_nonneg_right h2 hM
          linarith
      _ ≤ 1 + ((B ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ) := sqrt_one_add_le _ (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) hM]
  have hAp : (A ^ m) ^ p = s ^ ((m : ℝ) * p) * Real.exp (-((m : ℝ) * p * ts) / s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le, hA, Real.mul_rpow hs.le (Real.exp_pos _).le,
      ← Real.exp_mul]
    congr 2
    ring
  have hBp : ((B ^ m) ^ (-μ)) ^ (1 / 2 : ℝ) =
      2 ^ ((m : ℝ) * μ / 2) * (s ^ (-((m : ℝ) * μ / 2)) *
        Real.exp ((m : ℝ) * μ / 2 * t₀ / s)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le, ← Real.rpow_mul hBpos.le]
    rw [show (m : ℝ) * -μ * (1 / 2) = -((m : ℝ) * μ / 2) by ring, hB, B_pow s t₀ _ hs]
  calc (wS s (-ts) ^ m) ^ p * (1 + (wS s (-t₀) ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ)
      ≤ (A ^ m) ^ p * (1 + ((B ^ m) ^ (-μ)) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)) := by
        apply mul_le_mul h1 h3 (by positivity) (by positivity)
    _ = _ := by
        rw [hAp, hBp, mul_add, mul_one]
        congr 1
        have e1 : s ^ ((m : ℝ) * p) * Real.exp (-((m : ℝ) * p * ts) / s) *
            (2 ^ ((m : ℝ) * μ / 2) * (s ^ (-((m : ℝ) * μ / 2)) *
              Real.exp ((m : ℝ) * μ / 2 * t₀ / s)) * M ^ (1 / 2 : ℝ)) =
            (2 ^ ((m : ℝ) * μ / 2) * M ^ (1 / 2 : ℝ)) *
              ((s ^ ((m : ℝ) * p) * s ^ (-((m : ℝ) * μ / 2))) *
                (Real.exp (-((m : ℝ) * p * ts) / s) * Real.exp ((m : ℝ) * μ / 2 * t₀ / s))) := by
          ring
        rw [e1, ← Real.rpow_add hs, ← Real.exp_add]
        congr 3
        ring

theorem decay_tendsto (t₀ ts p μ : ℝ) (m : ℕ) (hm : 1 ≤ m) (ht₀ : 0 < t₀) (hts : 0 < ts)
    (hp : 0 < p) (hμ : 0 ≤ μ) (hpμ : μ / 2 * t₀ < p * ts) (M : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun s : ℝ => (wS s (-ts) ^ m) ^ p * (1 + (wS s (-t₀) ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hβ1 : 0 < (m : ℝ) * p * ts := by positivity
  have hβ2 : 0 < (m : ℝ) * (p * ts - μ * t₀ / 2) := by
    apply mul_pos (by linarith); linarith
  have h1 := tendsto_rpow_exp ((m : ℝ) * p) _ hβ1
  have h2 := tendsto_rpow_exp ((m : ℝ) * p - m * μ / 2) _ hβ2
  have hlim : Tendsto (fun s : ℝ => s ^ ((m : ℝ) * p) * Real.exp (-((m : ℝ) * p * ts) / s) +
      (2 ^ ((m : ℝ) * μ / 2) * M ^ (1 / 2 : ℝ)) *
        (s ^ ((m : ℝ) * p - m * μ / 2) *
          Real.exp (-((m : ℝ) * (p * ts - μ * t₀ / 2)) / s))) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.add (h2.const_mul (2 ^ ((m : ℝ) * μ / 2) * M ^ (1 / 2 : ℝ)))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have := wS_pos' (s := s) (t := -ts) hs'
    have h2 : 0 ≤ wS s (-ts) ^ m := by positivity
    have h3 : 0 ≤ (wS s (-t₀) ^ m) ^ (-μ) * M := by
      have : 0 ≤ wS s (-t₀) := (wS_pos' hs').le
      positivity
    positivity
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact decay_bound t₀ ts p μ m hm ht₀ hts hp hμ M hM hs


theorem wS_mono {s : ℝ} (hs : 0 < s) : Monotone (wS s) := by
  intro a b hab
  unfold wS
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply Real.log_le_log (by positivity)
  have := Real.exp_le_exp.2 (div_le_div_of_nonneg_right hab hs.le)
  linarith

theorem c2norm_ne_top {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    c2norm φ ≠ ⊤ := by
  obtain ⟨C₀, h₀⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨C₁, h₁⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  obtain ⟨C₂, h₂⟩ := (hφ.continuous_iteratedFDeriv (m := 2) (by simp)).bounded_above_of_compact_support
    (hc.iteratedFDeriv (𝕜 := ℝ) 2)
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C₀ + C₁ + C₂)) ENNReal.ofReal_ne_top ?_
  unfold c2norm
  refine iSup_le fun x => ?_
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (add_le_add (add_le_add (h₀ x) (h₁ x)) (h₂ x))

/-- A uniform `ℝ≥0∞` bound that tends to zero forces the quantity to vanish. -/
theorem enorm_eq_zero_of_tendsto {e : ℝ≥0∞} {g : ℝ → ℝ} {Cm c : ℝ} (hCm : 0 < Cm) (hc : 0 ≤ c)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hb : ∀ s ∈ Ioc (0 : ℝ) 1, e ≤ ENNReal.ofReal (Cm * g s * c)) : e = 0 := by
  have h1 : Tendsto (fun s => ENNReal.ofReal (Cm * g s * c)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s => Cm * g s * c) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hg.const_mul Cm).mul_const c
    simpa using ENNReal.tendsto_ofReal this
  refine le_antisymm (ge_of_tendsto h1 ?_) bot_le
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs using hb s hs

/-- The test bounds, uniform in `s`, at one test function. -/
theorem epair_eq_zero_of_bounds (S : Setting n) {m : ℕ} (hm : 1 ≤ m)
    {T Sop : (E n → ℂ) → E n → ℂ} {l : ℕ} {θ : ℝ} {Adom : Set (E n)} {J a : E n → ℂ} {Cm' : ℝ}
    (hp : 0 < (n : ℝ) / 2 + l) (hθ : θ ≤ n) (hl : 0 < (l : ℝ) + θ / 2)
    (hAdom : Adom ⊆ S.C.Y) (hAdomM : MeasurableSet Adom)
    (hfin : ∫⁻ y in Adom, (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2) ≠ ⊤)
    (hvan : ∀ᵐ y ∂(volume.restrict Adom), y ∈ S.C.W → J y = 0 ∧ a y = 0)
    (hstd : S.C.StdFacts)
    (hTB : ∀ s ∈ Ioc (0 : ℝ) 1, S.TestBound T Sop m s l θ Adom J a Cm')
    (ts : ℝ) (hts : 0 < ts) (htsl : ts < S.C.t₀)
    (hpts : ((n : ℝ) - θ) / 2 * S.C.t₀ < ((n : ℝ) / 2 + l) * ts)
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hY0 : tsupport φ ⊆ S.C.Y₀)
    (hsupp : ∀ x ∈ tsupport φ, S.C.ψ x < S.C.t₀ - ts) (ν : Fin n → ℕ) (hν : ∑ i, ν i ≤ 3) :
    S.Epair T Sop (mono ν) φ = 0 := by
  set p : ℝ := (n : ℝ) / 2 + l with hpdef
  set μ : ℝ := (n : ℝ) - θ with hμdef
  have hμ : 0 ≤ μ := by linarith
  set M : ℝ := (∫⁻ y in Adom, (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2)).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  set c : ℝ := (c2norm φ).toReal with hcdef
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hct : c2norm φ = ENNReal.ofReal c := (ENNReal.ofReal_toReal (c2norm_ne_top hφ hc)).symm
  have ht₀ : 0 < S.C.t₀ := S.C.t₀_pos
  have hb : ∀ s ∈ Ioc (0 : ℝ) 1, ‖S.Epair T Sop (mono ν) φ‖ₑ ≤ ENNReal.ofReal (max Cm' 1 *
      ((wS s (-ts) ^ m) ^ p * (1 + (wS s (-S.C.t₀) ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ)) * c) := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hTBs := hTB s hs φ hφ hc hY0 ν hν
    set R : ℝ := wS s (-ts) ^ m with hR
    set ρ : ℝ := wS s (-S.C.t₀) ^ m with hρ
    have hRpos : 0 < R := pow_pos (wS_pos' hs0) m
    have hρpos : 0 < ρ := pow_pos (wS_pos' hs0) m
    have hr : ∀ x, S.C.r m s x = wS s (S.C.t x) ^ m := by
      intro x; simp [Collar.r, rS, hs0.ne']
    -- (a) the sup of `r` on the support
    have ha : S.C.rsup m s φ ≤ ENNReal.ofReal R := by
      unfold Collar.rsup
      refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
      rw [hr]
      have hx' := hsupp x hx
      refine pow_le_pow_left₀ (wS_pos' hs0).le (wS_mono hs0 ?_) m
      simp only [Collar.t]; linarith
    have hb1 : S.C.rsup m s φ ^ p ≤ ENNReal.ofReal (R ^ p) := by
      calc S.C.rsup m s φ ^ p ≤ ENNReal.ofReal R ^ p := ENNReal.rpow_le_rpow ha hp.le
        _ = _ := ENNReal.ofReal_rpow_of_nonneg hRpos.le hp.le |>.symm.symm
    -- (c) the annulus functional
    have hc1 : S.C.As2 m s θ Adom J a ≤ ENNReal.ofReal (1 + ρ ^ (-μ) * M) := by
      unfold Collar.As2
      have hint : ∫⁻ y in Adom, ENNReal.ofReal (S.C.r m s y ^ (θ - n)) *
          (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2) ≤ ENNReal.ofReal (ρ ^ (-μ)) *
            ∫⁻ y in Adom, (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [hvan, ae_restrict_mem hAdomM] with y hy hyA
        by_cases hyW : y ∈ S.C.W
        · obtain ⟨h1, h2⟩ := hy hyW
          simp [h1, h2]
        · have hyY := hAdom hyA
          have hψ : 0 ≤ S.C.ψ y := by
            by_contra hneg
            exact hyW (hstd.negW y hyY (not_le.1 hneg))
          have hrl : ρ ≤ S.C.r m s y := by
            rw [hr]
            refine pow_le_pow_left₀ (wS_pos' hs0).le (wS_mono hs0 ?_) m
            simp only [Collar.t]; linarith
          have := Real.rpow_le_rpow_of_nonpos hρpos hrl (show θ - n ≤ 0 by linarith)
          rw [show -μ = θ - n by rw [hμdef]; ring]
          gcongr
      calc 1 + ∫⁻ y in Adom, ENNReal.ofReal (S.C.r m s y ^ (θ - n)) * (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2)
          ≤ 1 + ENNReal.ofReal (ρ ^ (-μ)) * ENNReal.ofReal M := by
            gcongr
            refine hint.trans (le_of_eq ?_)
            rw [hM, ENNReal.ofReal_toReal hfin]
        _ = ENNReal.ofReal (1 + ρ ^ (-μ) * M) := by
            rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by positivity)]
            simp
    have hc2 : S.C.As2 m s θ Adom J a ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ((1 + ρ ^ (-μ) * M) ^ (1 / 2 : ℝ)) := by
      calc S.C.As2 m s θ Adom J a ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 + ρ ^ (-μ) * M) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hc1 (by norm_num)
        _ = _ := (ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num))
    have hCm : 0 < max Cm' 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine hTBs.trans ?_
    rw [hct]
    have hg0 : 0 ≤ R ^ p * (1 + ρ ^ (-μ) * M) ^ (1 / 2 : ℝ) := by positivity
    have e1 : ENNReal.ofReal (max Cm' 1 * (R ^ p * (1 + ρ ^ (-μ) * M) ^ (1 / 2 : ℝ)) * c) =
        ENNReal.ofReal (max Cm' 1) * (ENNReal.ofReal (R ^ p) *
          ENNReal.ofReal ((1 + ρ ^ (-μ) * M) ^ (1 / 2 : ℝ))) * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hCm.le,
        ENNReal.ofReal_mul (by positivity)]
    rw [e1]
    calc ENNReal.ofReal Cm' * S.C.rsup m s φ ^ p *
          S.C.As2 m s θ Adom J a ^ (1 / 2 : ℝ) * ENNReal.ofReal c
        = ENNReal.ofReal Cm' * (S.C.rsup m s φ ^ p * S.C.As2 m s θ Adom J a ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal c := by ring
      _ ≤ _ := by
        gcongr
        exact le_max_left _ _
  have hg := decay_tendsto S.C.t₀ ts p μ m hm ht₀ hts hp hμ (by rw [hμdef, hpdef]; exact hpts) M hM0
  have := enorm_eq_zero_of_tendsto (e := ‖S.Epair T Sop (mono ν) φ‖ₑ) (g := fun s =>
    (wS s (-ts) ^ m) ^ p * (1 + (wS s (-S.C.t₀) ^ m) ^ (-μ) * M) ^ (1 / 2 : ℝ))
    (Cm := max Cm' 1) (c := c) (lt_of_lt_of_le one_pos (le_max_right _ _)) hc0 hg hb
  simpa using this

/-- Uniform test bounds for all `s ∈ (0,1]` force `ℰ` to annihilate monomials against every test
function supported in a small ball about `0` (TeX 1305–1311). -/
theorem epair_eq_zero_near (S : Setting n) {m : ℕ} (hm : 1 ≤ m)
    {T Sop : (E n → ℂ) → E n → ℂ} {l : ℕ} {θ : ℝ} {Adom : Set (E n)} {J a : E n → ℂ} {Cm' : ℝ}
    (hp : 0 < (n : ℝ) / 2 + l) (hθ : θ ≤ n) (hl : 0 < (l : ℝ) + θ / 2)
    (hAdom : Adom ⊆ S.C.Y) (hAdomM : MeasurableSet Adom)
    (hfin : ∫⁻ y in Adom, (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2) ≠ ⊤)
    (hvan : ∀ᵐ y ∂(volume.restrict Adom), y ∈ S.C.W → J y = 0 ∧ a y = 0)
    (hstd : S.C.StdFacts)
    (hTB : ∀ s ∈ Ioc (0 : ℝ) 1, S.TestBound T Sop m s l θ Adom J a Cm') :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (0 : E n) ρ ⊆ S.C.Y₀ ∧
      ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball 0 ρ →
        ∀ ν : Fin n → ℕ, ∑ i, ν i ≤ 3 → S.Epair T Sop (mono ν) φ = 0 := by
  set μ : ℝ := (n : ℝ) - θ with hμdef
  set p : ℝ := (n : ℝ) / 2 + l with hpdef
  have ht₀ : 0 < S.C.t₀ := S.C.t₀_pos
  have hμp : μ / 2 < p := by rw [hμdef, hpdef]; linarith
  set lam : ℝ := (μ / 2 + p) / (2 * p) with hlam
  have hlam1 : lam < 1 := by
    rw [hlam, div_lt_one (by positivity)]; linarith
  have hlam0 : 0 < lam := by
    have : 0 < μ / 2 + p := by
      have : 0 ≤ μ := by rw [hμdef]; linarith
      linarith
    positivity
  set ts : ℝ := S.C.t₀ * lam with hts
  have hts0 : 0 < ts := by positivity
  have htsl : ts < S.C.t₀ := by
    rw [hts]; nlinarith
  have hpts : μ / 2 * S.C.t₀ < p * ts := by
    have : p * ts = S.C.t₀ * ((μ / 2 + p) / 2) := by
      rw [hts, hlam]; field_simp
    rw [this]; nlinarith
  have h0Y : (0 : E n) ∈ S.C.Y₀ := S.C.Yh_sub S.C.zero_mem
  have h0Ωc : (0 : E n) ∈ (S.C.Ωc : Set (E n)) := by
    have := S.C.zero_mem
    rw [S.C.Yh_def] at this
    exact this.1
  have hcont : ContinuousAt S.C.ψ 0 :=
    S.C.ψ_smooth.continuousOn.continuousAt (S.C.Ωc.isOpen.mem_nhds h0Ωc)
  have hev : ∀ᶠ x in 𝓝 (0 : E n), S.C.ψ x < S.C.t₀ - ts := by
    refine hcont.eventually_lt continuousAt_const ?_
    rw [hstd.psi0]; linarith
  have hnb : S.C.Y₀ ∩ {x | S.C.ψ x < S.C.t₀ - ts} ∈ 𝓝 (0 : E n) :=
    Filter.inter_mem (S.C.Y₀_open.mem_nhds h0Y) hev
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnb
  refine ⟨ρ, hρ, fun x hx => (hball hx).1, fun φ hφ hc hsupp ν hν => ?_⟩
  exact epair_eq_zero_of_bounds S hm hp hθ hl hAdom hAdomM hfin hvan hstd hTB ts hts0 htsl hpts hφ hc
    (fun x hx => (hball (hsupp hx)).1) (fun x hx => (hball (hsupp hx)).2) ν hν

end ENodeE6

end LocalCalderon.Thm21.Geom
