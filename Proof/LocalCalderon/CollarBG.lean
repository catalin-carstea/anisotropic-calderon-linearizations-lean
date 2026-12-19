module
public import Proof.LocalCalderon.CollarDefs
import Mathlib
import Proof.LocalCalderon.CollarBridge
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD1Radius

/-! # Collar scale lemmas and the first-exit bound (D4, part of `short_radial`)

Scalar facts about `w_s`, `r = w_s^m`, `z = r^{1/18}` on the band `t ≤ 1/16`, uniform in
`s ∈ (0,1]`; the Cauchy–Schwarz bound `|dψ(v)| ≤ |v|_g` from the eikonal; and the first-exit
bound of `short_radial` (TeX 1029–1031): a point of the collar at `g`-distance `> 10 z(y)` from
`y ∈ Y` has `ℓ > 1/2`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace BG

/-! ### Scalars -/

/-- `w_s` is `1`-Lipschitz. -/
theorem wS_sub_le {s : ℝ} (hs : 0 < s) {t t' : ℝ} (h : t ≤ t') : wS s t' - wS s t ≤ t' - t := by
  have hd : ∀ u, HasDerivAt (wS s) (Real.exp (u / s) / (1 + Real.exp (u / s))) u :=
    fun u => RadiusAux.hasDerivAt_wS s u hs.ne'
  have := image_sub_le_mul_sub_of_deriv_le (f := wS s) (C := 1)
    (fun u => (hd u).differentiableAt) (fun u => by
      rw [(hd u).deriv]; exact (RadiusAux.wS_derivative_lt_one s u).le) h
  linarith

theorem wS_mono {s : ℝ} (hs : 0 < s) {t t' : ℝ} (h : t ≤ t') : wS s t ≤ wS s t' :=
  (RadiusAux.strictMono_wS s hs).monotone h

/-- The band bound `W0 = log 2 + 1/16 < 1`. -/
def W0 : ℝ := Real.log 2 + 1 / 16

theorem W0_pos : 0 < W0 := by
  unfold W0; have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith

theorem W0_lt_one : W0 < 1 := by
  unfold W0; have := Real.log_two_lt_d9; linarith

theorem wS_le_W0 {s t : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : t ≤ 1 / 16) : wS s t ≤ W0 := by
  refine (RadiusAux.wS_le_log_exp_upper s t (1 / 16) hs hs1 ht).trans ?_
  have h1 : (1 : ℝ) ≤ Real.exp (1 / 16) := Real.one_le_exp (by norm_num)
  have h2 : 1 + Real.exp (1 / 16) ≤ 2 * Real.exp (1 / 16) := by linarith
  calc Real.log (1 + Real.exp (1 / 16)) ≤ Real.log (2 * Real.exp (1 / 16)) :=
        Real.log_le_log (by positivity) h2
    _ = W0 := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]; rfl

/-- `(w^m)^{1/18} = w^{m/18}`. -/
theorem pow_rpow_18 {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    (w ^ m) ^ (1 / 18 : ℝ) = w ^ ((m : ℝ) / 18) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hw]; ring_nf

/-- For large `m`, `10 m z ≤ w` uniformly for `w ∈ (0, W0]` (`z = (w^m)^{1/18}`). -/
theorem scale_m0 : ∃ m₀ : ℕ, 36 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ w : ℝ, 0 < w → w ≤ W0 →
    10 * (m : ℝ) * (w ^ m) ^ (1 / 18 : ℝ) ≤ w := by
  set q : ℝ := W0 ^ (1 / 18 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos W0_pos _
  have hq1 : q < 1 := Real.rpow_lt_one W0_pos.le W0_lt_one (by norm_num)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := q)
    (by rw [abs_of_pos hq0]; exact hq1)
  have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 1 * q ^ m < W0 / 10 :=
    ht.eventually (gt_mem_nhds (by have := W0_pos; positivity))
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 hev
  refine ⟨max m₁ 36, le_max_right _ _, fun m hm w hw hwW => ?_⟩
  have hm1 := hm₁ m (le_of_max_le_left hm)
  have hm36 : (36 : ℝ) ≤ m := by exact_mod_cast le_of_max_le_right hm
  rw [pow_rpow_18 hw.le]
  have hsplit : w ^ ((m : ℝ) / 18) = w * w ^ ((m : ℝ) / 18 - 1) := by
    rw [← Real.rpow_one_add' hw.le (by linarith)]; ring_nf
  have hle : w ^ ((m : ℝ) / 18 - 1) ≤ W0 ^ ((m : ℝ) / 18 - 1) :=
    Real.rpow_le_rpow hw.le hwW (by linarith)
  have hW : W0 ^ ((m : ℝ) / 18 - 1) = q ^ m / W0 := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul W0_pos.le, Real.rpow_sub W0_pos,
      Real.rpow_one]; ring_nf
  rw [hsplit]
  have hWp := W0_pos
  have h3 : 10 * (m : ℝ) * W0 ^ ((m : ℝ) / 18 - 1) ≤ 1 := by
    rw [hW, mul_div_assoc', div_le_one hWp]; simp at hm1; linarith
  have h4 : 0 ≤ w ^ ((m : ℝ) / 18 - 1) := Real.rpow_nonneg hw.le _
  calc 10 * (m : ℝ) * (w * w ^ ((m : ℝ) / 18 - 1))
      = w * (10 * m * w ^ ((m : ℝ) / 18 - 1)) := by ring
    _ ≤ w * (10 * m * W0 ^ ((m : ℝ) / 18 - 1)) := by gcongr
    _ ≤ w * 1 := by gcongr
    _ = w := mul_one w

/-! ### Metric facts -/

/-- Cauchy–Schwarz against the `g`-gradient: `dψ(v)² ≤ |∇ψ|²_g |v|²_g`. -/
theorem sq_fderiv_le (g : MetricField n) (ψ : E n → ℝ) (x : E n) (hP : (g x).PosDef)
    (v : E n) :
    (fderiv ℝ ψ x v) ^ 2 ≤ gInner g x (gradVec g ψ x) (gradVec g ψ x) * gIn g x v v := by
  have hT : (g x).transpose = g x := hP.isHermitian
  have hS := D1.gInner_symm g x hT
  set A := g x with hA
  set w : Fin n → ℝ := gradVec g ψ x with hw
  set p : Fin n → ℝ := fun l => d1 ψ l x with hp
  have hwv : w = A⁻¹ *ᵥ p := by funext k; simp [hw, gradVec, Matrix.mulVec, dotProduct, p, hA]
  have hAw : A *ᵥ w = p := by
    rw [hwv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hP.isUnit),
      Matrix.one_mulVec]
  set V : Fin n → ℝ := fun i => v i with hV
  have ha : gInner g x w V = fderiv ℝ ψ x v := by
    rw [hS, D1.gInner_eq, ← hA, hAw, BG.apply_eq_sum_axis (fderiv ℝ ψ x) v]
    simp [dotProduct, p, d1, V]
  have ha' : gInner g x V w = fderiv ℝ ψ x v := by rw [hS]; exact ha
  set q := gInner g x V V with hqdef
  set a := fderiv ℝ ψ x v
  set Q := gInner g x w w
  have hnn : ∀ u : Fin n → ℝ, 0 ≤ gInner g x u u := by
    intro u; rw [D1.gInner_eq]; simpa using hP.posSemidef.dotProduct_mulVec_nonneg u
  have hq := hnn (q • w - a • V)
  simp only [D1.gInner_sub_left, D1.gInner_sub_right, D1.gInner_smul_left,
    D1.gInner_smul_right, ha, ha'] at hq
  have hgIn : gIn g x v v = q := rfl
  rw [hgIn]
  rcases (hnn V).lt_or_eq with hqpos | hq0
  · have : 0 ≤ q * (q * Q - a * a) := by nlinarith
    have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ q * (q * Q - a * a)) hqpos
    · nlinarith
  · have hV0 : V = 0 := by
      by_contra hne
      have := hP.dotProduct_mulVec_pos hne
      rw [D1.gInner_eq] at hq0
      simp at this; linarith
    have : v = 0 := by
      ext i; have := congrFun hV0 i; simpa [V] using this
    have ha0 : a = 0 := by simp [a, this]
    rw [ha0]; nlinarith [hnn w, hnn V]

/-- Conformal factor in a metric field. -/
theorem gIn_smul_field (c : E n → ℝ) (M : MetricField n) (x U V : E n) :
    gIn (fun z => c z • M z) x U V = c x * gIn M x U V := by
  simp only [gIn, gInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Collar_r_eq (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) (x : E n) :
    C.r m s x = wS s (C.t x) ^ m := by
  simp [Collar.r, rS, hs.ne']

theorem Collar_r_pos (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) (x : E n) : 0 < C.r m s x := by
  rw [Collar_r_eq C hs]; exact pow_pos (RadiusAux.wS_pos s _ hs) m

theorem gNorm_h (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) (x v : E n) :
    gNorm (C.h m s 0) x v = gNorm C.g x v / C.r m s x := by
  have hr := Collar_r_pos C (m := m) hs x
  have : C.h m s 0 = fun z => (C.r m s z ^ 2)⁻¹ • C.g z := rfl
  rw [this, gNorm, gIn_smul_field, gNorm,
    Real.sqrt_mul (inv_nonneg.2 (sq_nonneg _)), Real.sqrt_inv, Real.sqrt_sq hr.le, div_eq_inv_mul]

theorem g_entries_continuousOn (C : Collar n) :
    ∀ i k, ContinuousOn (fun x => C.g x i k) (C.Ω : Set (E n)) := by
  intro i k
  have h1 : Continuous (fun x : E n => Real.exp (-2 * (C.ε * x C.vert))) := by fun_prop
  refine (h1.continuousOn.mul (C.gm_smooth 0 i k).continuousOn).congr ?_
  intro x _
  simp [Collar.g, Collar.gam, Matrix.smul_apply]

theorem r_continuousOn (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) :
    ContinuousOn (C.r m s) (C.Ωc : Set (E n)) := by
  have h1 : ContinuousOn (fun x => wS s (C.t x) ^ m) (C.Ωc : Set (E n)) :=
    ((D1.contDiff_wS hs).continuous.comp_continuousOn
      (C.ψ_smooth.continuousOn.sub continuousOn_const)).pow m
  exact h1.congr fun x _ => Collar_r_eq C hs x

/-! ### Comparability of `β` -/

/-- `m / β = w_s (1 + e^{-t/s})`. -/
def invBeta (s t : ℝ) : ℝ := wS s t * (1 + Real.exp (-(t / s)))

theorem beta_mul_invBeta (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s) (x : E n) :
    C.β m s x * invBeta s (C.t x) = m := by
  have hw := RadiusAux.wS_pos s (C.t x) hs
  have he := Real.exp_pos (C.t x / s)
  simp only [Collar.β, invBeta, Real.exp_neg]
  field_simp
  ring

theorem le_invBeta {s : ℝ} (t : ℝ) (hs : 0 < s) : wS s t ≤ invBeta s t := by
  have hw := RadiusAux.wS_pos s t hs
  unfold invBeta
  nlinarith [Real.exp_pos (-(t / s))]

theorem hasDerivAt_invBeta {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (invBeta s) (1 - Real.log (1 + Real.exp (t / s)) * Real.exp (-(t / s))) t := by
  have h1 := RadiusAux.hasDerivAt_wS s t hs.ne'
  have h2 : HasDerivAt (fun u => 1 + Real.exp (-(u / s))) (Real.exp (-(t / s)) * (-(1 / s))) t := by
    have := ((hasDerivAt_id t).div_const s).neg.exp
    simpa using this.const_add 1
  have h3 := h1.mul h2
  refine HasDerivAt.congr_deriv (f := fun u => wS s u * (1 + Real.exp (-(u / s)))) h3 ?_
  have he := Real.exp_pos (t / s)
  rw [Real.exp_neg]
  unfold wS
  field_simp
  ring

theorem invBeta_deriv_mem {s : ℝ} (hs : 0 < s) (t : ℝ) :
    0 ≤ 1 - Real.log (1 + Real.exp (t / s)) * Real.exp (-(t / s)) ∧
      1 - Real.log (1 + Real.exp (t / s)) * Real.exp (-(t / s)) ≤ 1 := by
  have he := Real.exp_pos (t / s)
  have hl : Real.log (1 + Real.exp (t / s)) ≤ Real.exp (t / s) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (t / s) by positivity); linarith
  have hl0 : 0 ≤ Real.log (1 + Real.exp (t / s)) := Real.log_nonneg (by linarith)
  have hprod : Real.exp (t / s) * Real.exp (-(t / s)) = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · nlinarith [Real.exp_pos (-(t / s))]
  · nlinarith [Real.exp_pos (-(t / s))]

/-- `m/β` is monotone and `1`-Lipschitz in `t`. -/
theorem invBeta_lip {s : ℝ} (hs : 0 < s) {t t' : ℝ} (h : t ≤ t') :
    0 ≤ invBeta s t' - invBeta s t ∧ invBeta s t' - invBeta s t ≤ t' - t := by
  have hd := hasDerivAt_invBeta hs
  have hdiff : Differentiable ℝ (invBeta s) := fun u => (hd u).differentiableAt
  constructor
  · have hmono : Monotone (invBeta s) := monotone_of_deriv_nonneg hdiff
      (fun u => by rw [(hd u).deriv]; exact (invBeta_deriv_mem hs u).1)
    linarith [hmono h]
  · have := image_sub_le_mul_sub_of_deriv_le hdiff (C := 1)
      (fun u => by rw [(hd u).deriv]; exact (invBeta_deriv_mem hs u).2) h
    linarith

/-- `β` is comparable at points whose `t` differ by at most `(m/β)/2` (in particular by at most
`w_s(t)/2`, or by `1/β` when `m ≥ 2`). -/
theorem beta_comparable (C : Collar n) (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs : 0 < s) {x x' : E n}
    (h : |C.t x' - C.t x| ≤ invBeta s (C.t x) / 2) :
    2 / 3 * C.β m s x ≤ C.β m s x' ∧ C.β m s x' ≤ 2 * C.β m s x := by
  have hb := beta_mul_invBeta C m hs x
  have hb' := beta_mul_invBeta C m hs x'
  have hw := RadiusAux.wS_pos s (C.t x) hs
  have hle := le_invBeta (C.t x) hs
  have hlip : |invBeta s (C.t x') - invBeta s (C.t x)| ≤ invBeta s (C.t x) / 2 := by
    rcases le_total (C.t x) (C.t x') with h' | h'
    · have := invBeta_lip hs h'; rw [abs_of_nonneg this.1]; linarith [le_abs_self (C.t x' - C.t x)]
    · have := invBeta_lip hs h'
      rw [abs_sub_comm, abs_of_nonneg this.1]; linarith [neg_abs_le (C.t x' - C.t x)]
  rw [abs_le] at hlip
  have hI : 0 < invBeta s (C.t x) := lt_of_lt_of_le hw hle
  have hI' : 0 < invBeta s (C.t x') := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have eβ : C.β m s x = m / invBeta s (C.t x) := by field_simp; linarith
  have eβ' : C.β m s x' = m / invBeta s (C.t x') := by field_simp; linarith
  rw [eβ, eβ']
  constructor
  · rw [show 2 / 3 * (↑m / invBeta s (C.t x)) = (2 * m) / (3 * invBeta s (C.t x)) by ring,
      div_le_div_iff₀ (by positivity) hI']
    nlinarith
  · rw [show 2 * (↑m / invBeta s (C.t x)) = (2 * m) / invBeta s (C.t x) by ring,
      div_le_div_iff₀ hI' hI]
    nlinarith

/-- `(log r)' = β`: the one-variable profile. -/
theorem hasDerivAt_log_r {s : ℝ} (hs : 0 < s) (m : ℕ) (u : ℝ) :
    HasDerivAt (fun u => (m : ℝ) * Real.log (wS s u)) (m / invBeta s u) u := by
  have hw := RadiusAux.wS_pos s u hs
  have h1 := ((RadiusAux.hasDerivAt_wS s u hs.ne').log hw.ne').const_mul (m : ℝ)
  refine h1.congr_deriv ?_
  have he := Real.exp_pos (u / s)
  unfold invBeta
  rw [Real.exp_neg]
  field_simp
  ring

/-- `r` is comparable (within `e²`) at points whose `t` differ by at most `1/β`. -/
theorem r_comparable (C : Collar n) {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : 0 < s) {x x' : E n}
    (h : |C.t x' - C.t x| ≤ (C.β m s x)⁻¹) :
    C.r m s x' ≤ Real.exp 2 * C.r m s x ∧ C.r m s x ≤ Real.exp 2 * C.r m s x' := by
  set t := C.t x
  set t' := C.t x'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hb := beta_mul_invBeta C m hs x
  have hI : 0 < invBeta s t := lt_of_lt_of_le (RadiusAux.wS_pos s t hs) (le_invBeta t hs)
  have hβ : C.β m s x = m / invBeta s t := by field_simp; linarith
  have hβinv : (C.β m s x)⁻¹ = invBeta s t / m := by rw [hβ, inv_div]
  -- derivative bound on the segment
  have hder : ∀ u ∈ uIcc t t', ‖(m : ℝ) / invBeta s u‖ ≤ 2 * C.β m s x := by
    intro u hu
    have hut : |u - t| ≤ invBeta s t / 2 := by
      have : |u - t| ≤ |t' - t| := by
        rcases le_total t t' with h' | h'
        · rw [uIcc_of_le h'] at hu
          rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]; linarith [hu.2]
        · rw [uIcc_of_ge h'] at hu
          rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]; linarith [hu.1]
      refine this.trans (h.trans ?_)
      rw [hβinv, div_le_div_iff₀ hm0 (by norm_num)]; nlinarith
    have hlip : invBeta s t / 2 ≤ invBeta s u := by
      rcases le_total t u with h' | h'
      · linarith [(invBeta_lip hs h').1]
      · have := (invBeta_lip hs h').2; rw [abs_le] at hut; linarith
    have hIu : 0 < invBeta s u := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos hm0 hIu), hβ, div_le_iff₀ hIu]
    rw [show 2 * (↑m / invBeta s t) * invBeta s u = m * (2 * invBeta s u / invBeta s t) by ring]
    have : 1 ≤ 2 * invBeta s u / invBeta s t := by rw [le_div_iff₀ hI]; linarith
    nlinarith
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => (m : ℝ) * Real.log (wS s u)) (s := uIcc t t')
    (fun u _ => (hasDerivAt_log_r hs m u).hasDerivWithinAt) hder (convex_uIcc t t')
    left_mem_uIcc right_mem_uIcc
  have hdiff : |m * Real.log (wS s t') - m * Real.log (wS s t)| ≤ 2 := by
    rw [← Real.norm_eq_abs]
    refine hmvt.trans ?_
    rw [Real.norm_eq_abs]
    have hb0 : 0 < C.β m s x := by rw [hβ]; positivity
    calc 2 * C.β m s x * |t' - t| ≤ 2 * C.β m s x * (C.β m s x)⁻¹ := by gcongr
      _ = 2 := by field_simp
  have hr : ∀ u, 0 < wS s u ^ m := fun u => pow_pos (RadiusAux.wS_pos s u hs) m
  have hlog : ∀ u, Real.log (wS s u ^ m) = m * Real.log (wS s u) := fun u => Real.log_pow _ _
  rw [Collar_r_eq C hs, Collar_r_eq C hs]
  rw [abs_le] at hdiff
  constructor
  · rw [← Real.exp_log (hr t'), ← Real.exp_log (hr t), ← Real.exp_add, Real.exp_le_exp, hlog,
      hlog]; linarith
  · rw [← Real.exp_log (hr t'), ← Real.exp_log (hr t), ← Real.exp_add, Real.exp_le_exp, hlog,
      hlog]; linarith

end BG
open BG

/-- **D4 (short_radial), first-exit part** (TeX 1029–1031): a point at `g`-distance `> 10 z(y)`
from `y ∈ Y`, joined to `y` in the collar, has `ℓ > 1/2` (in fact `ℓ ≥ 1`).  Any curve from
`y` must first travel `g`-length `10 z`, along which `|t - t(y)| ≤ 10 z` by the eikonal, hence
`r ≤ 3 r(y)`; so its `h`-length is `≥ 10 z / (3 r(y)) ≥ 1`. -/
theorem short_radial_exit (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (10 * C.z m s y) < C.ed x y →
        cedist (C.h m s 0) C.Ωc x y < ⊤ → 1 / 2 < C.ell m s (x, y) := by
  obtain ⟨m₀, hm36, hm₀⟩ := scale_m0
  refine ⟨m₀, fun m hm s hs C _ y hy x hxy hfin => ?_⟩
  have hs0 := hs.1
  rw [C.Y_def] at hy
  obtain ⟨hyc, -, hψy⟩ := hy
  set w := wS s (C.t y) with hwdef
  have hw : 0 < w := RadiusAux.wS_pos s _ hs0
  have hty : C.t y ≤ 1 / 16 := by
    have := C.t₀_small; have := C.t₀_pos; simp only [Collar.t]; rw [abs_le] at hψy; linarith
  have hwW : w ≤ W0 := wS_le_W0 hs0 hs.2 hty
  have hry : C.r m s y = w ^ m := Collar_r_eq C hs0 y
  have hzdef : C.z m s y = (w ^ m) ^ (1 / 18 : ℝ) := by simp [Collar.z, hry]
  set z := C.z m s y with hz
  have hz10 : 10 * (m : ℝ) * z ≤ w := by rw [hzdef]; exact hm₀ m hm w hw hwW
  have hz0 : 0 ≤ z := by rw [hzdef]; positivity
  have hr0 : 0 < C.r m s y := Collar_r_pos C hs0 y
  have hr1 : C.r m s y ≤ 1 := by rw [hry]; exact pow_le_one₀ hw.le (hwW.trans W0_lt_one.le)
  have hrz : C.r m s y ≤ z := by
    rw [hzdef, ← hry]; exact Real.self_le_rpow_of_le_one hr0.le hr1 (by norm_num)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 36 ≤ m := hm36.trans hm
    exact_mod_cast (show 1 ≤ m by omega)
  -- `r` at points whose `t` is within `10 z` of `t(y)`
  have hrcomp : ∀ x', |C.t x' - C.t y| ≤ 10 * z → C.r m s x' ≤ 3 * C.r m s y := by
    intro x' hx'
    have h1 : wS s (C.t x') ≤ w + 10 * z := by
      rcases le_total (C.t x') (C.t y) with h | h
      · have := wS_mono hs0 h; linarith
      · have := wS_sub_le hs0 h; rw [abs_le] at hx'; linarith
    rw [Collar_r_eq C hs0, hry]
    have hpos : 0 ≤ wS s (C.t x') := (RadiusAux.wS_pos s _ hs0).le
    have hexp : (1 + 10 * z / w) ^ m ≤ Real.exp 1 := by
      calc (1 + 10 * z / w) ^ m ≤ Real.exp (10 * z / w) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (10 * z / w)]) m
        _ = Real.exp (m * (10 * z / w)) := (Real.exp_natCast_mul _ _).symm
        _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            rw [← mul_div_assoc, div_le_one hw]; linarith
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc wS s (C.t x') ^ m ≤ (w + 10 * z) ^ m := pow_le_pow_left₀ hpos h1 m
      _ = w ^ m * (1 + 10 * z / w) ^ m := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ w ^ m * 3 := by gcongr; exact hexp.trans he3
      _ = 3 * w ^ m := by ring
  have key : ∀ c ∈ Adm (C.Ωc : Set (E n)) x y, 1 ≤ curveLen (C.h m s 0) c := by
    rintro c ⟨hc, hc0, hc1, hmem⟩
    have hmemΩ : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ (C.Ω : Set (E n)) :=
      fun u hu => C.Ωc_sub (hmem u hu)
    set Fg : ℝ → ℝ := fun u => gNorm C.g (c u) (deriv c u) with hFgdef
    have hFg : ContinuousOn Fg (Icc 0 1) :=
      Construct.curve_gNorm_continuousOn (g_entries_continuousOn C) hc hmemΩ
    have hFg0 : ∀ u, 0 ≤ Fg u := fun u => Real.sqrt_nonneg _
    have hint : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        IntervalIntegrable Fg volume a b := by
      intro a b ha hb
      refine (hFg.intervalIntegrable_of_Icc zero_le_one).mono_set ?_
      rw [uIcc_of_le zero_le_one]
      exact uIcc_subset_Icc ha hb
    have hFgI : IntegrableOn Fg (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; exact hFg.integrableOn_compact isCompact_Icc
    have hlen : 10 * z < ∫ u in (0 : ℝ)..1, Fg u := by
      have h1 : C.ed x y ≤ ENNReal.ofReal (curveLen C.g c) :=
        iInf₂_le c ⟨hc, hc0, hc1, hmemΩ⟩
      exact (ENNReal.ofReal_lt_ofReal_iff'.1 (hxy.trans_le h1)).1
    set G : ℝ → ℝ := fun τ => ∫ u in τ..1, Fg u with hGdef
    have hG : ContinuousOn G (Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval_left hFgI
      rwa [uIcc_of_le zero_le_one] at this
    obtain ⟨τ, hτ, hGτ⟩ : ∃ τ ∈ Icc (0 : ℝ) 1, G τ = 10 * z := by
      have := intermediate_value_Icc' zero_le_one hG
      exact this ⟨by simp [G]; linarith, hlen.le⟩
    have hGle : ∀ u ∈ Icc τ 1, G u ≤ 10 * z := by
      intro u hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hu.1, hu.2⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint τ u hτ hu01) (hint u 1 hu01 ⟨zero_le_one, le_rfl⟩)
      have : 0 ≤ ∫ v in τ..u, Fg v := intervalIntegral.integral_nonneg hu.1 (fun v _ => hFg0 v)
      simp only [G] at hGτ ⊢; linarith
    -- `t` moves by at most the `g`-length (eikonal)
    have hDc : ContinuousOn (fun v => fderiv ℝ C.ψ (c v) (deriv c v)) (Icc 0 1) := by
      have h1 := C.ψ_smooth.continuousOn_fderiv_of_isOpen C.Ωc.isOpen (by simp)
      exact (h1.comp hc.continuous.continuousOn hmem).clm_apply
        (hc.continuous_deriv le_rfl).continuousOn
    have hDle : ∀ v ∈ Icc (0 : ℝ) 1, |fderiv ℝ C.ψ (c v) (deriv c v)| ≤ Fg v := by
      intro v hv
      have hP := D1.posDef_g C (hmem v hv)
      have he : gInner C.g (c v) (gradVec C.g C.ψ (c v)) (gradVec C.g C.ψ (c v)) = 1 :=
        C.eikonal _ (hmem v hv)
      have := sq_fderiv_le C.g C.ψ (c v) hP (deriv c v)
      rw [he, one_mul] at this
      exact Real.abs_le_sqrt this
    have hψc : ∀ u ∈ Icc τ 1, |C.t (c u) - C.t y| ≤ 10 * z := by
      intro u hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.trans hu.1, hu.2⟩
      have hder : ∀ v ∈ uIcc u 1,
          HasDerivAt (C.ψ ∘ c) (fderiv ℝ C.ψ (c v) (deriv c v)) v := by
        intro v hv
        rw [uIcc_of_le hu.2] at hv
        have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hu01.1.trans hv.1, hv.2⟩
        have hψd : DifferentiableAt ℝ C.ψ (c v) :=
          (D1.contDiffAt_ψ C (hmem v hv01)).differentiableAt (by simp)
        exact hψd.hasFDerivAt.comp_hasDerivAt v
          ((hc.differentiable one_ne_zero v).hasDerivAt)
      have hDI : IntervalIntegrable (fun v => fderiv ℝ C.ψ (c v) (deriv c v)) volume u 1 :=
        (hDc.mono (Icc_subset_Icc hu01.1 le_rfl)).intervalIntegrable_of_Icc hu.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hDI
      have habs : |∫ v in u..1, fderiv ℝ C.ψ (c v) (deriv c v)| ≤ ∫ v in u..1, Fg v :=
        (intervalIntegral.abs_integral_le_integral_abs hu.2).trans
          (intervalIntegral.integral_mono_on hu.2 hDI.abs (hint u 1 hu01 ⟨zero_le_one, le_rfl⟩)
            fun v hv => hDle v ⟨hu01.1.trans hv.1, hv.2⟩)
      rw [hftc] at habs
      simp only [Function.comp, hc1] at habs
      have : |C.t (c u) - C.t y| = |C.ψ y - C.ψ (c u)| := by
        simp only [Collar.t]; rw [abs_sub_comm]; ring_nf
      rw [this]
      exact habs.trans (hGle u hu)
    -- the `h`-length
    set Fh : ℝ → ℝ := fun u => gNorm (C.h m s 0) (c u) (deriv c u) with hFhdef
    have hFh_eq : ∀ u, Fh u = Fg u / C.r m s (c u) := fun u => gNorm_h C hs0 _ _
    have hrc : ContinuousOn (fun u => C.r m s (c u)) (Icc 0 1) :=
      (r_continuousOn C hs0).comp hc.continuous.continuousOn hmem
    have hFh : ContinuousOn Fh (Icc 0 1) :=
      (hFg.div hrc (fun u _ => (Collar_r_pos C hs0 _).ne')).congr fun u _ => hFh_eq u
    have hFh0 : ∀ u, 0 ≤ Fh u := fun u => Real.sqrt_nonneg _
    have hintH : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        IntervalIntegrable Fh volume a b := by
      intro a b ha hb
      refine (hFh.intervalIntegrable_of_Icc zero_le_one).mono_set ?_
      rw [uIcc_of_le zero_le_one]
      exact uIcc_subset_Icc ha hb
    have hlow : ∀ u ∈ Icc τ 1, Fg u / (3 * C.r m s y) ≤ Fh u := by
      intro u hu
      rw [hFh_eq u]
      exact div_le_div_of_nonneg_left (hFg0 u) (Collar_r_pos C hs0 _) (hrcomp _ (hψc u hu))
    have h1 : (1 : ℝ) ≤ 10 * z / (3 * C.r m s y) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hτ1 : 1 ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hintH 0 τ ⟨le_rfl, zero_le_one⟩ hτ) (hintH τ 1 hτ hτ1)
    have hnn0 : 0 ≤ ∫ u in (0 : ℝ)..τ, Fh u :=
      intervalIntegral.integral_nonneg hτ.1 fun u _ => hFh0 u
    calc (1 : ℝ) ≤ 10 * z / (3 * C.r m s y) := h1
      _ = (∫ u in τ..1, Fg u) / (3 * C.r m s y) := by rw [← hGτ]
      _ = ∫ u in τ..1, Fg u / (3 * C.r m s y) := (intervalIntegral.integral_div _ _).symm
      _ ≤ ∫ u in τ..1, Fh u :=
          intervalIntegral.integral_mono_on hτ.2 ((hint τ 1 hτ hτ1).div_const _)
            (hintH τ 1 hτ hτ1) hlow
      _ ≤ ∫ u in (0 : ℝ)..1, Fh u := by linarith
      _ = curveLen (C.h m s 0) c := rfl
  have hge : ENNReal.ofReal 1 ≤ cedist (C.h m s 0) C.Ωc x y :=
    le_iInf₂ fun c hc => ENNReal.ofReal_le_ofReal (key c hc)
  have := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 hge
  show 1 / 2 < (cedist (C.h m s 0) C.Ωc x y).toReal
  linarith

end LocalCalderon.Thm21.Geom
