module

public import Mathlib
import Mathlib

-- Adapted from Proof/CalderonN/Radius.lean (calderon-theorem-1-1)
-- Adapted from Proof/CalderonN/SoftplusProfile.lean (calderon-theorem-1-1)
-- Adapted from Proof/CalderonN/SoftplusJets.lean (calderon-theorem-1-1)

/-! Leaf D2 of the Theorem 2.1 design: the softplus radius profile (TeX 836–873).
-- Adapted from Proof/CalderonN/{Radius,SoftplusProfile,SoftplusJets}.lean
-- (calderon-theorem-1-1, itself adapted from the earlier anisotropic Calderón formalization,
-- revision d6704c49395a38eb07e0249afeb8ea83d67971cc). -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace LocalCalderon.Thm21

/-- `w_s(t) = s log(1 + e^{t/s})` (TeX (radius), 843). -/
def wS (s t : ℝ) : ℝ := s * Real.log (1 + Real.exp (t / s))

/-- `r_s = w_s^m`, extended by `r_0 = t_+^m`. -/
def rS (m : ℕ) (s t : ℝ) : ℝ := if s = 0 then max t 0 ^ m else wS s t ^ m

namespace RadiusAux

private theorem log_one_add_exp_pos (t : ℝ) : 0 < Real.log (1 + Real.exp t) :=
  Real.log_pos (lt_add_of_pos_right 1 (Real.exp_pos t))

theorem wS_pos_aux {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < wS δ t :=
  mul_pos hδ (log_one_add_exp_pos (t / δ))

theorem hasDerivAt_wS_aux {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) :
    HasDerivAt (wS δ) (Real.exp (t / δ) / (1 + Real.exp (t / δ))) t := by
  have hexp := ((hasDerivAt_id' t).div_const δ).exp
  have hsum := (hasDerivAt_const t (1 : ℝ)).add hexp
  have hlog := hsum.log (show 1 + Real.exp (t / δ) ≠ 0 by positivity)
  convert hlog.const_mul δ using 1
  · rfl
  · simp only [Pi.add_apply, zero_add, one_div]
    field_simp [hδ]

private theorem scale_deriv_pos (s : ℝ) :
    0 < Real.log (1 + Real.exp s) - s * Real.exp s / (1 + Real.exp s) := by
  by_cases hs : s ≤ 0
  · exact sub_pos.mpr ((div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hs (Real.exp_pos s).le) (by positivity)).trans_lt
      (log_one_add_exp_pos s))
  · have hs' : 0 < s := lt_of_not_ge hs
    have hlt : s < Real.log (1 + Real.exp s) := by
      calc
        s = Real.log (Real.exp s) := (Real.log_exp s).symm
        _ < Real.log (1 + Real.exp s) := Real.log_lt_log (Real.exp_pos s) (by linarith only)
    have hfrac : s * Real.exp s / (1 + Real.exp s) < s := by
      apply (div_lt_iff₀ (by positivity)).2
      rw [mul_add, mul_one]
      linarith
    exact sub_pos.mpr (hfrac.trans hlt)

private theorem hasDerivAt_wS_scale (t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun s => wS s t)
      (Real.log (1 + Real.exp (t / δ)) -
        (t / δ) * Real.exp (t / δ) / (1 + Real.exp (t / δ))) δ := by
  have hq := (hasDerivAt_const δ t).div (hasDerivAt_id' δ) hδ.ne'
  have hs := (hasDerivAt_const δ (1 : ℝ)).add hq.exp
  have hl := hs.log (show 1 + Real.exp (t / δ) ≠ 0 by positivity)
  convert (hasDerivAt_id' δ).mul hl using 1
  · rfl
  · simp only [Pi.add_apply, Pi.div_apply, zero_mul, one_mul, zero_add, zero_sub]
    field_simp [hδ.ne']
    ring

/-- Moving from a smaller positive δ to a larger δ increases the profile. -/
theorem strictMonoOn_wS_scale_aux (t : ℝ) :
    StrictMonoOn (fun δ => wS δ t) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · exact fun δ hδ => (hasDerivAt_wS_scale t hδ).continuousAt.continuousWithinAt
  · intro δ hδ
    rw [interior_Ioi] at hδ
    rw [(hasDerivAt_wS_scale t hδ).deriv]
    exact scale_deriv_pos _


noncomputable def logSlope (δ t : ℝ) : ℝ :=
  Real.exp (t/δ) / (δ * (1+Real.exp (t/δ)) * Real.log (1+Real.exp (t/δ)))

noncomputable def logSlopeDerivative (δ t : ℝ) : ℝ :=
  Real.exp (t/δ) * (Real.log (1+Real.exp (t/δ))-Real.exp (t/δ)) /
    (δ^2 * (1+Real.exp (t/δ))^2 * (Real.log (1+Real.exp (t/δ)))^2)

lemma log_exp_add_one_pos (s : ℝ) : 0 < Real.log (1+Real.exp s) := by
  apply Real.log_pos
  linarith [Real.exp_pos s]

lemma wS_pos (δ t : ℝ) (hδ : 0 < δ) : 0 < wS δ t :=
  wS_pos_aux hδ t

theorem hasDerivAt_wS (δ t : ℝ) (hδ : δ ≠ 0) :
    HasDerivAt (wS δ) (Real.exp (t/δ)/(1+Real.exp (t/δ))) t :=
  hasDerivAt_wS_aux hδ t

lemma wS_derivative_pos (δ t : ℝ) : 0 < Real.exp (t/δ)/(1+Real.exp (t/δ)) := by
  positivity

lemma wS_derivative_lt_one (δ t : ℝ) : Real.exp (t/δ)/(1+Real.exp (t/δ)) < 1 := by
  apply (div_lt_one (by positivity)).2
  linarith

lemma logSlope_pos (δ t : ℝ) (hδ : 0 < δ) : 0 < logSlope δ t := by
  unfold logSlope
  exact div_pos (Real.exp_pos _) (by positivity [log_exp_add_one_pos (t/δ)])

theorem hasDerivAt_log_wS (δ t : ℝ) (hδ : 0 < δ) :
    HasDerivAt (fun u => Real.log (wS δ u)) (logSlope δ t) t := by
  have h := (hasDerivAt_wS δ t (ne_of_gt hδ)).log (ne_of_gt (wS_pos δ t hδ))
  convert h using 1
  unfold wS logSlope
  field_simp

theorem hasDerivAt_logSlope (δ t : ℝ) (hδ : 0 < δ) :
    HasDerivAt (logSlope δ) (logSlopeDerivative δ t) t := by
  have hLp := log_exp_add_one_pos (t/δ)
  have he : HasDerivAt (fun u : ℝ => Real.exp (u/δ)) (Real.exp (t/δ)/δ) t := by
    simpa only [id_eq,div_eq_mul_inv,one_mul] using ((hasDerivAt_id' t).div_const δ).exp
  have hs : HasDerivAt (fun u : ℝ => 1+Real.exp (u/δ)) (Real.exp (t/δ)/δ) t := by
    convert! (hasDerivAt_const t (1:ℝ)).add he using 1 <;> simp only [Pi.add_apply,zero_add]
  have hL := hs.log (by positivity)
  have hden : HasDerivAt
      (fun u : ℝ => δ*(1+Real.exp (u/δ))*Real.log (1+Real.exp (u/δ)))
      (δ*(Real.exp (t/δ)/δ)*Real.log (1+Real.exp (t/δ))+
        δ*(1+Real.exp (t/δ))*((Real.exp (t/δ)/δ)/(1+Real.exp (t/δ)))) t := by
    convert! (hs.const_mul δ).mul hL using 1 <;> simp only [Pi.mul_apply]
  have h := he.div hden (by positivity)
  convert h using 1
  · rfl
  · unfold logSlopeDerivative
    field_simp [ne_of_gt hδ,ne_of_gt hLp]
    <;> ring

lemma logSlopeDerivative_neg (δ t : ℝ) (hδ : 0 < δ) : logSlopeDerivative δ t < 0 := by
  have he : 0 < Real.exp (t/δ) := Real.exp_pos _
  have hL : Real.log (1+Real.exp (t/δ)) < Real.exp (t/δ) := by
    have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1+Real.exp (t/δ))
      (by linarith : 1+Real.exp (t/δ) ≠ 1)
    linarith
  unfold logSlopeDerivative
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg he (sub_neg.mpr hL))
    (by positivity [log_exp_add_one_pos (t/δ)])

lemma logSlope_mul_wS (δ t : ℝ) (hδ : 0 < δ) :
    logSlope δ t * wS δ t = Real.exp (t/δ)/(1+Real.exp (t/δ)) := by
  have hL : Real.log (1+Real.exp (t/δ)) ≠ 0 := ne_of_gt (log_exp_add_one_pos _)
  unfold logSlope wS
  field_simp

lemma logSlope_le_inv_wS (δ t : ℝ) (hδ : 0 < δ) :
    logSlope δ t ≤ 1 / wS δ t := by
  apply (le_div_iff₀ (wS_pos δ t hδ)).2
  rw [logSlope_mul_wS δ t hδ]
  exact le_of_lt (wS_derivative_lt_one δ t)

lemma le_wS (δ t : ℝ) (hδ : 0 < δ) : t ≤ wS δ t := by
  have h := Real.log_le_log (Real.exp_pos (t/δ))
    (by linarith : Real.exp (t/δ) ≤ 1+Real.exp (t/δ))
  rw [Real.log_exp] at h
  have hm := mul_le_mul_of_nonneg_left h (le_of_lt hδ)
  unfold wS
  have hi : δ * (t/δ) = t := by field_simp
  simpa only [hi] using hm

lemma wS_le_delta_log_two (δ t : ℝ) (hδ : 0 < δ) (ht : t ≤ 0) :
    wS δ t ≤ δ * Real.log 2 := by
  have he : Real.exp (t/δ) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg ht (le_of_lt hδ))
  have h := Real.log_le_log (by positivity : 0 < 1+Real.exp (t/δ))
    (by linarith : 1+Real.exp (t/δ) ≤ 2)
  exact mul_le_mul_of_nonneg_left h (le_of_lt hδ)

theorem strictMono_wS (δ : ℝ) (hδ : 0 < δ) : StrictMono (wS δ) :=
  strictMono_of_hasDerivAt_pos (fun t => hasDerivAt_wS δ t (ne_of_gt hδ))
    (fun t => wS_derivative_pos δ t)

theorem strictMonoOn_wS_delta (t : ℝ) :
    StrictMonoOn (fun δ => wS δ t) (Set.Ioi 0) :=
  strictMonoOn_wS_scale_aux t

lemma wS_le_unit (δ t : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    wS δ t ≤ wS 1 t :=
  (strictMonoOn_wS_delta t).monotoneOn hδ (by norm_num) hδ₁

lemma wS_le_log_exp_upper (δ t T : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ht : t ≤ T) :
    wS δ t ≤ Real.log (1+Real.exp T) := by
  have h := (wS_le_unit δ t hδ hδ₁).trans
    ((strictMono_wS 1 (by norm_num)).monotone ht)
  simpa only [wS,div_one,one_mul] using h

lemma wS_small_of_nonpos (δ t ε : ℝ) (hδ : 0 < δ) (ht : t ≤ 0)
    (hsmall : δ ≤ ε / Real.log 2) : wS δ t ≤ ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (wS_le_delta_log_two δ t hδ ht).trans ((le_div_iff₀ hlog).mp hsmall)

theorem radius_gradient_scale_bound (δ t R C b : ℝ) (p : ℕ)
    (hδ : 0 < δ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hp : 2 ≤ p) (hbound : b ≤ (p:ℝ)*C*logSlope δ t) :
    (R*(wS δ t)^p)*b^2 ≤ R*(p:ℝ)^2*C^2*(wS δ t)^(p-2) := by
  have hℓ := wS_pos δ t hδ
  have ha := logSlope_pos δ t hδ
  have hsq : b^2 ≤ ((p:ℝ)*C*logSlope δ t)^2 := by
    nlinarith
  have hm : 0≤logSlope δ t*wS δ t := by positivity
  have hm₁ : logSlope δ t*wS δ t≤1 := by
    rw [logSlope_mul_wS δ t hδ]
    exact le_of_lt (wS_derivative_lt_one δ t)
  have hsq₁ : (logSlope δ t*wS δ t)^2≤1 := by nlinarith
  have hpow : (wS δ t)^p = (wS δ t)^(p-2)*(wS δ t)^2 := by
    rw [← pow_add]
    congr 1
    omega
  calc
    (R*(wS δ t)^p)*b^2 ≤ (R*(wS δ t)^p)*((p:ℝ)*C*logSlope δ t)^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (R*(p:ℝ)^2*C^2*(wS δ t)^(p-2))*(logSlope δ t*wS δ t)^2 := by
      rw [hpow]
      ring
    _ ≤ (R*(p:ℝ)^2*C^2*(wS δ t)^(p-2))*1 :=
      mul_le_mul_of_nonneg_left hsq₁ (by positivity)
    _ = R*(p:ℝ)^2*C^2*(wS δ t)^(p-2) := mul_one _

theorem radius_gradient_uniform_scale_bound (δ t T R C b : ℝ) (p : ℕ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (ht : t ≤ T)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hp : 2 ≤ p) (hbound : b ≤ (p:ℝ)*C*logSlope δ t) :
    (R*(wS δ t)^p)*b^2 ≤ R*(p:ℝ)^2*C^2*(Real.log (1+Real.exp T))^(p-2) := by
  have hbase := radius_gradient_scale_bound δ t R C b p hδ hR hC hb hp hbound
  have hpow := pow_le_pow_left₀ (le_of_lt (wS_pos δ t hδ))
    (wS_le_log_exp_upper δ t T hδ hδ₁ ht) (p-2)
  exact hbase.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

lemma one_lt_logSlope_mul_delta_add_wS (δ s : ℝ) (hδ : 0 < δ) :
    1 < logSlope δ s * (δ + wS δ s) := by
  have he := Real.exp_pos (s/δ)
  have hL := log_exp_add_one_pos (s/δ)
  have hLe : Real.log (1 + Real.exp (s/δ)) < Real.exp (s/δ) := by
    have h := Real.log_lt_sub_one_of_pos
      (by positivity : 0 < 1 + Real.exp (s/δ))
      (by linarith : 1 + Real.exp (s/δ) ≠ 1)
    linarith
  unfold logSlope wS
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ (by positivity :
    0 < δ * (1 + Real.exp (s/δ)) * Real.log (1 + Real.exp (s/δ)))).2
  nlinarith [mul_pos hδ (sub_pos.mpr hLe)]

lemma logSlope_uniform_lower_bound (δ s T : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : s ≤ T) :
    1 / (1 + Real.log (1 + Real.exp T)) ≤ logSlope δ s := by
  have hU : 0 < 1 + Real.log (1 + Real.exp T) := by
    linarith [log_exp_add_one_pos T]
  have ha := logSlope_pos δ s hδ
  have hb : δ + wS δ s ≤ 1 + Real.log (1 + Real.exp T) := by
    linarith [wS_le_log_exp_upper δ s T hδ hδ1 hs]
  apply (div_le_iff₀ hU).2
  exact le_trans (le_of_lt (one_lt_logSlope_mul_delta_add_wS δ s hδ))
    (mul_le_mul_of_nonneg_left hb (le_of_lt ha))



def logistic (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z)

def logisticComplement (z : ℝ) : ℝ := 1 / (1 + Real.exp z)

def logExp (z : ℝ) : ℝ := Real.log (1 + Real.exp z)

lemma logistic_pos (z : ℝ) : 0 < logistic z := by
  unfold logistic
  positivity

lemma logisticComplement_pos (z : ℝ) : 0 < logisticComplement z := by
  unfold logisticComplement
  positivity

lemma logistic_add_complement (z : ℝ) : logistic z + logisticComplement z = 1 := by
  unfold logistic logisticComplement
  field_simp
  <;> ring

lemma logistic_lt_one (z : ℝ) : logistic z < 1 := by
  linarith [logistic_add_complement z, logisticComplement_pos z]

lemma logisticComplement_lt_one (z : ℝ) : logisticComplement z < 1 := by
  linarith [logistic_add_complement z, logistic_pos z]

lemma logExp_pos (z : ℝ) : 0 < logExp z := log_exp_add_one_pos z

lemma logisticComplement_eq_exp_neg (z : ℝ) :
    logisticComplement z = Real.exp (-logExp z) := by
  unfold logisticComplement logExp
  rw [Real.exp_neg, Real.exp_log (by positivity)]
  simp only [one_div]

lemma hasDerivAt_logistic (z : ℝ) :
    HasDerivAt logistic (logistic z * logisticComplement z) z := by
  have he := Real.hasDerivAt_exp z
  have h := he.div ((hasDerivAt_const z (1 : ℝ)).add he) (by positivity : 1 + Real.exp z ≠ 0)
  convert! h using 1 <;> simp [logistic, logisticComplement]
  field_simp
  <;> ring

lemma hasDerivAt_logisticComplement (z : ℝ) :
    HasDerivAt logisticComplement (-logistic z * logisticComplement z) z := by
  have h := (hasDerivAt_const z (1 : ℝ)).div
    ((hasDerivAt_const z (1 : ℝ)).add (Real.hasDerivAt_exp z)) (by positivity : 1 + Real.exp z ≠ 0)
  convert! h using 1 <;> simp [logistic, logisticComplement]
  field_simp
  <;> ring

lemma hasDerivAt_logExp (z : ℝ) : HasDerivAt logExp (logistic z) z := by
  have h := ((hasDerivAt_const z (1 : ℝ)).add (Real.hasDerivAt_exp z)).log
    (by positivity : 1 + Real.exp z ≠ 0)
  change HasDerivAt (fun y => Real.log (1 + Real.exp y)) (Real.exp z / (1 + Real.exp z)) z
  simpa only [Pi.add_apply, zero_add] using h

lemma logExp_le_two_mul_logistic (z : ℝ) (hq : logistic z ≤ 1 / 2) :
    logExp z ≤ 2 * logistic z := by
  have hlog : logExp z ≤ Real.exp z := by
    unfold logExp
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp z)
    linarith
  have hw : 1 / 2 ≤ logisticComplement z := by
    linarith [logistic_add_complement z]
  have he : Real.exp z * logisticComplement z = logistic z := by
    unfold logistic logisticComplement
    ring
  have hmul := mul_le_mul_of_nonneg_left hw (Real.exp_pos z).le
  nlinarith

lemma logExp_pow_mul_complement_le_factorial (z : ℝ) (n : ℕ) :
    logExp z ^ n * logisticComplement z ≤ (n.factorial : ℝ) := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (logExp z) (logExp_pos z).le n)
  have he : Real.exp (logExp z) * logisticComplement z = 1 := by
    unfold logExp logisticComplement
    rw [Real.exp_log (by positivity)]
    field_simp
  have hm := mul_le_mul_of_nonneg_right h (logisticComplement_pos z).le
  nlinarith

/-- The finite terms in the normalized derivative numerator. -/
structure ProfileJetTerm where
  coeff : ℝ
  qPower : ℕ
  complementPower : ℕ
  logPower : ℕ

def ProfileJetTerm.value (t : ProfileJetTerm) (z : ℝ) : ℝ :=
  t.coeff * logistic z ^ t.qPower * logisticComplement z ^ t.complementPower *
    logExp z ^ t.logPower

def ProfileJetTerm.admissible (t : ProfileJetTerm) (j : ℕ) : Prop :=
  t.coeff ≠ 0 → j ≤ t.qPower + t.logPower ∧
    (0 < t.logPower → 0 < t.complementPower)

def ProfileJetTerm.next (j : ℕ) (t : ProfileJetTerm) : List ProfileJetTerm :=
  [⟨t.coeff * t.qPower, t.qPower, t.complementPower + 1, t.logPower + 1⟩,
   ⟨-t.coeff * t.complementPower, t.qPower + 1, t.complementPower, t.logPower + 1⟩,
   ⟨t.coeff * ((t.logPower : ℝ) - j), t.qPower + 1, t.complementPower, t.logPower⟩]

lemma ProfileJetTerm.admissible_next (t : ProfileJetTerm) (j : ℕ)
    (ht : t.admissible j) : ∀ s ∈ t.next j, s.admissible (j + 1) := by
  intro s hs
  simp only [ProfileJetTerm.next, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · intro hn
    dsimp only at hn ⊢
    have hc : t.coeff ≠ 0 := by intro h; simp [h] at hn
    obtain ⟨ha, hb⟩ := ht hc
    exact ⟨by omega, by omega⟩
  · intro hn
    dsimp only at hn ⊢
    have hc : t.coeff ≠ 0 := by intro h; simp [h] at hn
    have hb : 0 < t.complementPower := by
      by_contra h
      have hz : t.complementPower = 0 := by omega
      simp [hz] at hn
    obtain ⟨ha, _⟩ := ht hc
    exact ⟨by omega, fun _ => hb⟩
  · intro hn
    dsimp only at hn ⊢
    have hc : t.coeff ≠ 0 := by intro h; simp [h] at hn
    obtain ⟨ha, hb⟩ := ht hc
    exact ⟨by omega, hb⟩

lemma profile_jet_monomial_bound (z : ℝ) (a b c j : ℕ)
    (hdegree : j ≤ a + c) (hlog : 0 < c → 0 < b) :
    logistic z ^ a * logisticComplement z ^ b * logExp z ^ c ≤
      (2 : ℝ) ^ (c + j) * (c.factorial : ℝ) * logistic z ^ j := by
  have hq0 := (logistic_pos z).le
  have hw0 := (logisticComplement_pos z).le
  have hq1 := (logistic_lt_one z).le
  have hw1 := (logisticComplement_lt_one z).le
  have hqp : logistic z ^ a ≤ 1 := pow_le_one₀ hq0 hq1
  have hwp : logisticComplement z ^ b ≤ 1 := pow_le_one₀ hw0 hw1
  have hcFact : (1 : ℝ) ≤ c.factorial := by exact_mod_cast Nat.factorial_pos c
  have htwo : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  by_cases hsmall : logistic z ≤ 1 / 2
  · have hL := pow_le_pow_left₀ (logExp_pos z).le
      (logExp_le_two_mul_logistic z hsmall) c
    have hdegree' : logistic z ^ (a + c) ≤ logistic z ^ j :=
      pow_le_pow_of_le_one hq0 hq1 hdegree
    have hm := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ logistic z ^ a * logisticComplement z ^ b by positivity)
    have hw := mul_le_mul_of_nonneg_left hwp
      (show 0 ≤ logistic z ^ a * (2 * logistic z) ^ c by positivity)
    have hbase : logistic z ^ a * logisticComplement z ^ b * logExp z ^ c ≤
        2 ^ c * logistic z ^ (a + c) := by
      calc
        _ ≤ logistic z ^ a * logisticComplement z ^ b * (2 * logistic z) ^ c := hm
        _ ≤ logistic z ^ a * (2 * logistic z) ^ c := by nlinarith [hw]
        _ = _ := by rw [mul_pow, pow_add]; ring
    have hfirst := mul_le_mul_of_nonneg_left hdegree' (show 0 ≤ (2 : ℝ) ^ c by positivity)
    have hbig : (2 : ℝ) ^ c ≤ 2 ^ (c + j) * c.factorial := by
      rw [pow_add]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) c,
        mul_le_mul htwo hcFact (by norm_num) (by positivity : (0 : ℝ) ≤ 2 ^ j)]
    exact hbase.trans (hfirst.trans (mul_le_mul_of_nonneg_right hbig (by positivity)))
  · have hhalf : (1 / 2 : ℝ) ≤ logistic z := le_of_not_ge hsmall
    have hqj := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf j
    have hj : (1 : ℝ) ≤ 2 ^ j * logistic z ^ j := by
      have hh := mul_le_mul_of_nonneg_left hqj (show (0 : ℝ) ≤ 2 ^ j by positivity)
      have he : (2 : ℝ) ^ j * (1 / 2) ^ j = 1 := by rw [← mul_pow]; norm_num
      rwa [he] at hh
    have hbase : logistic z ^ a * logisticComplement z ^ b * logExp z ^ c ≤ c.factorial := by
      by_cases hc : c = 0
      · simp only [hc, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
        nlinarith [mul_le_mul hqp hwp (by positivity : (0 : ℝ) ≤ logisticComplement z ^ b) (by norm_num : (0 : ℝ) ≤ 1)]
      · have hb := hlog (Nat.pos_of_ne_zero hc)
        have hw : logisticComplement z ^ b ≤ logisticComplement z := by
          simpa using pow_le_pow_of_le_one hw0 hw1 hb
        have hm : logistic z ^ a * logisticComplement z ^ b ≤ logisticComplement z := by
          have h := mul_le_mul_of_nonneg_right hqp (show (0 : ℝ) ≤ logisticComplement z ^ b by positivity)
          nlinarith
        have h := mul_le_mul_of_nonneg_right hm (pow_nonneg (logExp_pos z).le c)
        exact h.trans (by simpa [mul_comm] using logExp_pow_mul_complement_le_factorial z c)
    have h2c : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have hbig : (c.factorial : ℝ) ≤ 2 ^ (c + j) * c.factorial * logistic z ^ j := by
      rw [pow_add]
      nlinarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ (2 : ℝ) ^ c * c.factorial by positivity),
        mul_le_mul_of_nonneg_right h2c (show 0 ≤ (c.factorial : ℝ) by positivity)]
    exact hbase.trans hbig

def ProfileJetTerm.bound (t : ProfileJetTerm) (j : ℕ) : ℝ :=
  |t.coeff| * 2 ^ (t.logPower + j) * t.logPower.factorial

lemma ProfileJetTerm.abs_value_le (t : ProfileJetTerm) (j : ℕ)
    (ht : t.admissible j) (z : ℝ) :
    |t.value z| ≤ t.bound j * logistic z ^ j := by
  by_cases hc : t.coeff = 0
  · simp [ProfileJetTerm.value, ProfileJetTerm.bound, hc]
  · obtain ⟨hd, hb⟩ := ht hc
    have h := mul_le_mul_of_nonneg_left
      (profile_jet_monomial_bound z t.qPower t.complementPower t.logPower j hd hb)
      (abs_nonneg t.coeff)
    simpa [ProfileJetTerm.value, ProfileJetTerm.bound, abs_mul,
      abs_of_pos (logistic_pos z), abs_of_pos (logisticComplement_pos z),
      abs_of_pos (logExp_pos z), mul_assoc] using h

def profileJetTerms : ℕ → List ProfileJetTerm
  | 0 => [⟨1, 1, 0, 0⟩]
  | n + 1 => (profileJetTerms n).flatMap (ProfileJetTerm.next (n + 1))

lemma profileJetTerms_admissible (n : ℕ) :
    ∀ t ∈ profileJetTerms n, t.admissible (n + 1) := by
  induction n with
  | zero =>
    intro t ht
    simp only [profileJetTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    simp [ProfileJetTerm.admissible]
  | succ n ih =>
    intro t ht
    obtain ⟨s, hs, ht⟩ := List.mem_flatMap.mp ht
    exact s.admissible_next (n + 1) (ih s hs) t ht

def profileJetNumerator (n : ℕ) (z : ℝ) : ℝ :=
  ((profileJetTerms n).map (fun t => t.value z)).sum

def profileJetBound (n : ℕ) : ℝ :=
  ((profileJetTerms n).map (fun t => t.bound (n + 1))).sum

lemma profileJetNumerator_bound (n : ℕ) (z : ℝ) :
    |profileJetNumerator n z| ≤ profileJetBound n * logistic z ^ (n + 1) := by
  unfold profileJetNumerator profileJetBound
  have hgen : ∀ ts : List ProfileJetTerm,
      (∀ t ∈ ts, t.admissible (n + 1)) →
      |(ts.map (fun t => t.value z)).sum| ≤
        (ts.map (fun t => t.bound (n + 1))).sum * logistic z ^ (n + 1) := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro ht
      have hfirst := t.abs_value_le (n + 1) (ht t (by simp)) z
      have hrest := ih (fun s hs => ht s (by simp [hs]))
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (by nlinarith)
  exact hgen _ (profileJetTerms_admissible n)

def ProfileJetTerm.normalizedValue (t : ProfileJetTerm) (j : ℕ) (z : ℝ) : ℝ :=
  t.coeff * logistic z ^ t.qPower * logisticComplement z ^ t.complementPower *
    logExp z ^ ((t.logPower : ℤ) - j)

lemma ProfileJetTerm.normalizedValue_eq_div (t : ProfileJetTerm) (j : ℕ) (z : ℝ) :
    t.normalizedValue j z = t.value z / logExp z ^ j := by
  unfold ProfileJetTerm.normalizedValue ProfileJetTerm.value
  rw [zpow_sub₀ (ne_of_gt (logExp_pos z)), zpow_natCast, zpow_natCast]
  ring

lemma hasDerivAt_pow_of_mul (f : ℝ → ℝ) (x a : ℝ) (n : ℕ)
    (hf : HasDerivAt f (f x * a) x) :
    HasDerivAt (fun y => f y ^ n) ((n : ℝ) * f x ^ n * a) x := by
  cases n with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ n =>
    convert! hf.pow (n + 1) using 1
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

lemma ProfileJetTerm.hasDerivAt_normalizedValue (t : ProfileJetTerm) (j : ℕ) (z : ℝ) :
    HasDerivAt (t.normalizedValue j)
      (((t.next j).map (fun s => s.normalizedValue (j + 1) z)).sum) z := by
  have hq := hasDerivAt_pow_of_mul logistic z (logisticComplement z) t.qPower
    (hasDerivAt_logistic z)
  have hw := hasDerivAt_pow_of_mul logisticComplement z (-logistic z) t.complementPower
    (by simpa [mul_comm] using hasDerivAt_logisticComplement z)
  have hL := (hasDerivAt_zpow ((t.logPower : ℤ) - j) (logExp z)
    (Or.inl (ne_of_gt (logExp_pos z)))).comp z (hasDerivAt_logExp z)
  have h := (((hasDerivAt_const z t.coeff).mul hq).mul hw).mul hL
  convert! h using 1
  have h1 : ((t.logPower + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) =
      (t.logPower : ℤ) - j := by omega
  have h2 : (t.logPower : ℤ) - ((j + 1 : ℕ) : ℤ) =
      (t.logPower : ℤ) - j - 1 := by omega
  simp only [ProfileJetTerm.next, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, ProfileJetTerm.normalizedValue, pow_succ, Function.comp_apply,
    Pi.mul_apply, h1, h2, Int.cast_sub, Int.cast_natCast, zero_mul, zero_add]
  ring

def profileJet (n : ℕ) (z : ℝ) : ℝ :=
  ((profileJetTerms n).map (fun t => t.normalizedValue (n + 1) z)).sum

lemma hasDerivAt_profileJet (n : ℕ) (z : ℝ) :
    HasDerivAt (profileJet n) (profileJet (n + 1) z) z := by
  have hgen : ∀ ts : List ProfileJetTerm,
      HasDerivAt (fun x => (ts.map (fun t => t.normalizedValue (n + 1) x)).sum)
        ((ts.flatMap (ProfileJetTerm.next (n + 1))).map
          (fun t => t.normalizedValue (n + 2) z)).sum z := by
    intro ts
    induction ts with
    | nil => simpa using hasDerivAt_const z (0 : ℝ)
    | cons t ts ih =>
      have h := (t.hasDerivAt_normalizedValue (n + 1) z).add ih
      convert! h using 1
      simp only [List.flatMap_cons, List.map_append, List.sum_append]
  exact hgen (profileJetTerms n)

lemma profileJet_eq_div (n : ℕ) (z : ℝ) :
    profileJet n z = profileJetNumerator n z / logExp z ^ (n + 1) := by
  unfold profileJet profileJetNumerator
  simp only [ProfileJetTerm.normalizedValue_eq_div, div_eq_mul_inv, List.sum_map_mul_right]

lemma profileJet_abs_le (n : ℕ) (z : ℝ) :
    |profileJet n z| ≤ profileJetBound n * (logistic z / logExp z) ^ (n + 1) := by
  rw [profileJet_eq_div, abs_div, abs_of_pos (pow_pos (logExp_pos z) _)]
  have h := div_le_div_of_nonneg_right (profileJetNumerator_bound n z)
    (pow_nonneg (logExp_pos z).le (n + 1))
  simpa [div_pow, mul_div_assoc] using h

def logLogExp (z : ℝ) : ℝ := Real.log (logExp z)

lemma contDiff_logLogExp : ContDiff ℝ ∞ logLogExp := by
  have hL : ContDiff ℝ ∞ logExp := by
    apply (contDiff_const.add Real.contDiff_exp).log
    intro z
    positivity
  exact hL.log (fun z => ne_of_gt (logExp_pos z))

lemma hasDerivAt_logLogExp (z : ℝ) :
    HasDerivAt logLogExp (profileJet 0 z) z := by
  have h := (hasDerivAt_logExp z).log (ne_of_gt (logExp_pos z))
  change HasDerivAt (fun y => Real.log (logExp y)) (profileJet 0 z) z
  simpa [profileJet_eq_div, profileJetNumerator, profileJetTerms,
    ProfileJetTerm.value] using h

lemma iteratedDeriv_logLogExp_eq_profileJet (n : ℕ) :
    iteratedDeriv (n + 1) logLogExp = profileJet n := by
  induction n with
  | zero =>
    funext z
    simpa only [Nat.zero_add, iteratedDeriv_one] using (hasDerivAt_logLogExp z).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    exact (hasDerivAt_profileJet n z).deriv

theorem abs_iteratedDeriv_logLogExp_le (n : ℕ) (z : ℝ) :
    |iteratedDeriv (n + 1) logLogExp z| ≤
      profileJetBound n * (logistic z / logExp z) ^ (n + 1) := by
  rw [iteratedDeriv_logLogExp_eq_profileJet]
  exact profileJet_abs_le n z

lemma log_wS_eq_log_delta_add_logLogExp (δ t : ℝ) (hδ : 0 < δ) :
    Real.log (wS δ t) = Real.log δ + logLogExp (t / δ) := by
  unfold wS logLogExp logExp
  rw [Real.log_mul (ne_of_gt hδ) (ne_of_gt (log_exp_add_one_pos _))]

lemma logSlope_eq_logistic_div_logExp (δ t : ℝ) (hδ : 0 < δ) :
    logSlope δ t = δ⁻¹ * (logistic (t / δ) / logExp (t / δ)) := by
  unfold logSlope logistic logExp
  field_simp [ne_of_gt hδ]

theorem abs_iteratedDeriv_log_wS_le (n : ℕ) (δ t : ℝ) (hδ : 0 < δ) :
    |iteratedDeriv (n + 1) (fun s => Real.log (wS δ s)) t| ≤
      profileJetBound n * logSlope δ t ^ (n + 1) := by
  have he : (fun s => Real.log (wS δ s)) =
      fun s => Real.log δ + logLogExp (δ⁻¹ * s) := by
    funext s
    rw [log_wS_eq_log_delta_add_logLogExp δ s hδ]
    congr 1
    ring
  rw [he, iteratedDeriv_const_add (by omega),
    iteratedDeriv_comp_const_mul (contDiff_logLogExp.of_le (by simp)) δ⁻¹]
  rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hδ) _)]
  have h := mul_le_mul_of_nonneg_left
    (abs_iteratedDeriv_logLogExp_le n (δ⁻¹ * t))
    (pow_nonneg (inv_pos.mpr hδ).le (n + 1))
  rw [logSlope_eq_logistic_div_logExp δ t hδ, mul_pow]
  have he : δ⁻¹ * t = t / δ := by ring
  rw [he] at h
  convert h using 1 <;> ring

lemma profileJetBound_nonneg (n : ℕ) : 0 ≤ profileJetBound n := by
  unfold profileJetBound
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
  unfold ProfileJetTerm.bound
  positivity

theorem exists_uniform_log_wS_jet_bound (j : ℕ) (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ t : ℝ, 0 < δ →
      |iteratedDeriv j (fun s => Real.log (wS δ s)) t| ≤
        C * logSlope δ t ^ j := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨j - 1, by omega⟩
  refine ⟨profileJetBound n + 1, by linarith [profileJetBound_nonneg n], ?_⟩
  intro δ t hδ
  have h := abs_iteratedDeriv_log_wS_le n δ t hδ
  have hs := pow_nonneg (logSlope_pos δ t hδ).le (n + 1)
  nlinarith

theorem abs_iteratedDeriv_scalar_logProfile_le (n : ℕ) (δ c t : ℝ)
    (p : ℕ) (hδ : 0 < δ) (hp : 1 ≤ p) :
    |iteratedDeriv (n + 1) (fun s => c + (p : ℝ) * Real.log (wS δ s)) t| ≤
      profileJetBound n * ((p : ℝ) * logSlope δ t) ^ (n + 1) := by
  rw [iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
  have h := mul_le_mul_of_nonneg_left (abs_iteratedDeriv_log_wS_le n δ t hδ)
    (Nat.cast_nonneg p)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hpPow : (p : ℝ) ≤ (p : ℝ) ^ (n + 1) :=
    le_self_pow₀ hpR (by omega)
  have hr := mul_le_mul_of_nonneg_right hpPow
    (mul_nonneg (profileJetBound_nonneg n) (pow_nonneg (logSlope_pos δ t hδ).le (n + 1)))
  rw [mul_pow]
  nlinarith


theorem beta_eq (s t : ℝ) (hs : 0 < s) :
    (1 - Real.exp (-(wS s t) / s)) / wS s t = logSlope s t := by
  have hw : 0 < wS s t := wS_pos s t hs
  have hL := log_exp_add_one_pos (t / s)
  have hexp : Real.exp (-(wS s t) / s) = 1 / (1 + Real.exp (t / s)) := by
    have : -(wS s t) / s = -Real.log (1 + Real.exp (t / s)) := by
      unfold wS; field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity)]
    simp
  have h := logSlope_mul_wS s t hs
  rw [hexp, div_eq_iff hw.ne', h]
  field_simp
  ring

end RadiusAux

open RadiusAux in
/-- D2. The radius profile, TeX 843–873: `β = ∂ₜ log r = m(1 - e^{-w/s})/w`,
monotonicity in `s` and the derivative bounds `|∂ʲ log r| ≤ Cⱼ βʲ` uniformly in `s` and `m`
on `|t| < 1/16`, with `β ≥ c m` and `∂ₜβ ≤ 0`. -/
theorem radius_profile (m : ℕ) (hm : 2 ≤ m) :
    (∀ s t, 0 < s → HasDerivAt (fun t => Real.log (rS m s t))
      (m * (1 - Real.exp (-(wS s t) / s)) / wS s t) t) ∧
    (∀ t, StrictMonoOn (fun s => wS s t) (Ioi 0)) ∧
    (∃ c > (0 : ℝ), ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo (-(1 / 16 : ℝ)) (1 / 16),
      c * m ≤ m * (1 - Real.exp (-(wS s t) / s)) / wS s t) ∧
    ∀ j : ℕ, 1 ≤ j → ∃ C : ℝ, ∀ m' : ℕ, 2 ≤ m' → ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ t ∈ Ioo (-(1 / 16 : ℝ)) (1 / 16),
        |iteratedDeriv j (fun t => Real.log (rS m' s t)) t| ≤
          C * (m' * (1 - Real.exp (-(wS s t) / s)) / wS s t) ^ j := by
  have hrS : ∀ (m' : ℕ) (s : ℝ), 0 < s →
      (fun t => Real.log (rS m' s t)) = fun t => (m' : ℝ) * Real.log (wS s t) := by
    intro m' s hs
    funext u
    simp [rS, hs.ne', Real.log_pow]
  have hβ : ∀ (m' : ℕ) (s t : ℝ), 0 < s →
      (m' : ℝ) * (1 - Real.exp (-(wS s t) / s)) / wS s t = m' * logSlope s t := by
    intro m' s t hs
    rw [mul_div_assoc, beta_eq s t hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hs
    rw [hrS m s hs, hβ m s t hs]
    exact (hasDerivAt_log_wS s t hs).const_mul (m : ℝ)
  · exact fun t => strictMonoOn_wS_delta t
  · refine ⟨1 / (1 + Real.log (1 + Real.exp (1 / 16))), ?_, ?_⟩
    · have := log_exp_add_one_pos (1 / 16 : ℝ)
      positivity
    · intro s hs t ht
      rw [hβ m s t hs.1]
      have := logSlope_uniform_lower_bound s t (1 / 16) hs.1 hs.2 ht.2.le
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
  · intro j hj
    obtain ⟨C0, hC0, h⟩ := exists_uniform_log_wS_jet_bound j hj
    refine ⟨C0, fun m' hm' s hs t ht => ?_⟩
    rw [hβ m' s t hs.1, hrS m' s hs.1, iteratedDeriv_const_mul_field, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg m'), mul_pow]
    have h1 := mul_le_mul_of_nonneg_left (h s t hs.1) (Nat.cast_nonneg (α := ℝ) m')
    have hm1 : (1 : ℝ) ≤ m' := by exact_mod_cast (by omega : 1 ≤ m')
    have hmj : (m' : ℝ) ≤ (m' : ℝ) ^ j := le_self_pow₀ hm1 (by omega)
    have hls : 0 ≤ logSlope s t ^ j := pow_nonneg (logSlope_pos s t hs.1).le j
    calc (m' : ℝ) * |iteratedDeriv j (fun s_1 => Real.log (wS s s_1)) t|
        ≤ (m' : ℝ) * (C0 * logSlope s t ^ j) := h1
      _ = C0 * ((m' : ℝ) * logSlope s t ^ j) := by ring
      _ ≤ C0 * ((m' : ℝ) ^ j * logSlope s t ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmj hls) hC0.le

end LocalCalderon.Thm21
