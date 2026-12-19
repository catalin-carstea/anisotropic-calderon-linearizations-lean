module

public import Proof.LocalCalderon.InteriorH2Mollify
import Mathlib

/-! Energy estimate for smooth solutions of divergence-form equations with `L²` data, and the
uniform coercivity of a positive definite coefficient on a compact set. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ComplexConjugate

variable {n : ℕ}

/-- Quadratic form of the coefficient. -/
def qf (m : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (ξ : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ k, ξ i * m x i k * ξ k

theorem sq_sum_zero {ξ : Fin n → ℝ} (hξ : ∑ k, ξ k ^ 2 = 0) : ∀ k, ξ k = 0 := fun k => by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (ξ j))).1 hξ k (Finset.mem_univ k)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

theorem exists_unit {ξ : Fin n → ℝ} (hξ : ∑ k, ξ k ^ 2 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ^ 2 = ∑ k, ξ k ^ 2 ∧ ∑ k, (ξ k / r) ^ 2 = 1 := by
  have hr : 0 < ∑ k, ξ k ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hξ)
  refine ⟨Real.sqrt (∑ k, ξ k ^ 2), Real.sqrt_pos.2 hr, Real.sq_sqrt hr.le, ?_⟩
  have hrr : Real.sqrt (∑ k, ξ k ^ 2) ^ 2 = ∑ k, ξ k ^ 2 := Real.sq_sqrt hr.le
  simp_rw [div_pow]; rw [← Finset.sum_div, hrr]; field_simp

theorem exists_coerc {m : E n → Matrix (Fin n) (Fin n) ℝ} (hmc : ∀ i k, Continuous fun x => m x i k)
    {S : Set (E n)} (hS : IsCompact S) (hell : ∀ x ∈ S, (m x).PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ S, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ := by
  classical
  set T : Set (Fin n → ℝ) := {ξ | ∑ k, ξ k ^ 2 = 1} with hT
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact isClosed_eq (continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun ξ hξ => ?_
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      have : ξ k ^ 2 ≤ 1 := by
        rw [← show ∑ k, ξ k ^ 2 = 1 from hξ]
        exact Finset.single_le_sum (f := fun k => ξ k ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hcont : Continuous fun p : E n × (Fin n → ℝ) => qf m p.1 p.2 := by
    unfold qf
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
    exact (((continuous_apply i).comp continuous_snd).mul ((hmc i k).comp continuous_fst)).mul
      ((continuous_apply k).comp continuous_snd)
  have hzero : ∀ x (ξ : Fin n → ℝ), ∑ k, ξ k ^ 2 = 0 → qf m x ξ = 0 := fun x ξ hξ => by
    have h0 := sq_sum_zero hξ
    simp [qf, h0]
  by_cases hne : (S ×ˢ T).Nonempty
  · obtain ⟨p, hp, hmin⟩ := (hS.prod hTc).exists_isMinOn hne hcont.continuousOn
    have hpos : 0 < qf m p.1 p.2 := by
      have hξ : p.2 ≠ 0 := by
        intro h0
        have : ∑ k, p.2 k ^ 2 = 1 := hp.2
        simp [h0] at this
      have := (hell p.1 hp.1).dotProduct_mulVec_pos hξ
      simpa [qf, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] using this
    refine ⟨qf m p.1 p.2, hpos, fun x hx ξ => ?_⟩
    by_cases hξ : ∑ k, ξ k ^ 2 = 0
    · rw [hξ, hzero x ξ hξ]; simp
    · obtain ⟨r, hr0, hrr, hη⟩ := exists_unit hξ
      have h1 : qf m p.1 p.2 ≤ qf m x (fun k => ξ k / r) :=
        hmin (show (x, fun k => ξ k / r) ∈ S ×ˢ T from ⟨hx, hη⟩)
      have hscale : qf m x ξ = r ^ 2 * qf m x (fun k => ξ k / r) := by
        unfold qf
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        field_simp
      rw [hscale, ← hrr]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]
  · refine ⟨1, one_pos, fun x hx ξ => ?_⟩
    by_cases hξ : ∑ k, ξ k ^ 2 = 0
    · rw [hξ, hzero x ξ hξ]; simp
    · exfalso; apply hne
      obtain ⟨r, hr0, hrr, hη⟩ := exists_unit hξ
      exact ⟨(x, fun k => ξ k / r), hx, hη⟩

/-- Real part of the quadratic form of a complex vector. -/
theorem coerc_complex {M : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (h : ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ ∑ i, ∑ k, ξ i * M i k * ξ k) (a : Fin n → ℂ) :
    lam * ∑ k, ‖a k‖ ^ 2 ≤
      (∑ i, (∑ k, (M i k : ℂ) * a k) * conj (a i)).re := by
  have h1 := h (fun k => (a k).re)
  have h2 := h (fun k => (a k).im)
  have e : (∑ i, (∑ k, (M i k : ℂ) * a k) * conj (a i)).re =
      (∑ i, ∑ k, (a i).re * M i k * (a k).re) + ∑ i, ∑ k, (a i).im * M i k * (a k).im := by
    simp only [Complex.re_sum, Finset.sum_mul, Complex.re_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Complex.mul_re, Complex.mul_im]; ring
  have e2 : ∑ k, ‖a k‖ ^ 2 = ∑ k, (a k).re ^ 2 + ∑ k, (a k).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e, e2]; nlinarith

/-- Constant of the pointwise Young estimates. -/
def pwC (n : ℕ) (lam M Bz B1 : ℝ) : ℝ :=
  Bz ^ 2 / 2 + (n + 1) * (Bz * B1) + 2 * n * (2 * B1 * n * M) ^ 2 / lam + 2 * Bz ^ 2 / lam

theorem young_aux {lam a b : ℝ} (hlam : 0 < lam) : a * b ≤ lam / 8 * a ^ 2 + 2 / lam * b ^ 2 := by
  have h : 0 ≤ (lam / 8) * (a - 4 / lam * b) ^ 2 := by positivity
  have e : (lam / 8) * (a - 4 / lam * b) ^ 2 = lam / 8 * a ^ 2 - a * b + 2 / lam * b ^ 2 := by
    field_simp; ring
  nlinarith

theorem pw_real {lam M Bz B1 : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hBz : 0 ≤ Bz) (hB1 : 0 ≤ B1)
    {z : ℝ} (hz : |z| ≤ Bz) {dz : Fin n → ℝ} (hdz : ∀ i, |dz i| ≤ B1)
    {wn gn : ℝ} (hwn : 0 ≤ wn) (hgn : 0 ≤ gn) {hn an dn Pn : Fin n → ℝ}
    (hhn : ∀ i, 0 ≤ hn i) (han : ∀ i, 0 ≤ an i) (hdn : ∀ i, dn i ≤ 2 * |z| * |dz i| * wn + z ^ 2 * an i)
    (hPn : ∀ i, 0 ≤ Pn i) (hP : ∀ i, Pn i ≤ M * ∑ k, an k) :
    gn * z ^ 2 * wn + ∑ i, hn i * dn i + 2 * |z| * wn * ∑ i, Pn i * |dz i| ≤
      lam / 4 * (z ^ 2 * ∑ k, an k ^ 2) + pwC n lam M Bz B1 * (wn ^ 2 + gn ^ 2 + ∑ i, hn i ^ 2) := by
  have hz2 : z ^ 2 ≤ Bz ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg z) hz 2
    rwa [sq_abs] at this
  have hz0 : 0 ≤ |z| := abs_nonneg z
  -- piece 1
  have p1 : gn * z ^ 2 * wn ≤ Bz ^ 2 / 2 * (gn ^ 2 + wn ^ 2) := by
    nlinarith [sq_nonneg (gn - wn), mul_nonneg hgn hwn, sq_nonneg z]
  -- piece 2
  have p2 : ∑ i, hn i * dn i ≤ ∑ i, (Bz * B1 * (hn i ^ 2 + wn ^ 2) + (lam / 8 * (z ^ 2 * an i ^ 2) +
      2 / lam * Bz ^ 2 * hn i ^ 2)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : hn i * dn i ≤ hn i * (2 * |z| * |dz i| * wn + z ^ 2 * an i) :=
      mul_le_mul_of_nonneg_left (hdn i) (hhn i)
    have h2 : 2 * |z| * |dz i| ≤ 2 * Bz * B1 := by
      have := mul_le_mul hz (hdz i) (abs_nonneg _) hBz
      nlinarith
    have h3 : hn i * (2 * |z| * |dz i| * wn) ≤ Bz * B1 * (hn i ^ 2 + wn ^ 2) := by
      have : 0 ≤ hn i * wn := mul_nonneg (hhn i) hwn
      nlinarith [mul_le_mul_of_nonneg_right h2 this, sq_nonneg (hn i - wn), mul_nonneg hBz hB1]
    have h4 : hn i * (z ^ 2 * an i) ≤ lam / 8 * (z ^ 2 * an i ^ 2) + 2 / lam * Bz ^ 2 * hn i ^ 2 := by
      have := young_aux (a := an i) (b := hn i) hlam
      have hz2' : 0 ≤ z ^ 2 := sq_nonneg z
      calc hn i * (z ^ 2 * an i) = z ^ 2 * (an i * hn i) := by ring
        _ ≤ z ^ 2 * (lam / 8 * an i ^ 2 + 2 / lam * hn i ^ 2) := mul_le_mul_of_nonneg_left this hz2'
        _ = lam / 8 * (z ^ 2 * an i ^ 2) + 2 / lam * (z ^ 2 * hn i ^ 2) := by ring
        _ ≤ _ := by
          have : z ^ 2 * hn i ^ 2 ≤ Bz ^ 2 * hn i ^ 2 := mul_le_mul_of_nonneg_right hz2 (sq_nonneg _)
          have h2l : 0 ≤ 2 / lam := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this h2l]
    nlinarith
  -- piece 3
  have p3 : 2 * |z| * wn * ∑ i, Pn i * |dz i| ≤ ∑ k, (lam / 8 * (z ^ 2 * an k ^ 2) +
      2 / lam * (2 * B1 * n * M) ^ 2 * wn ^ 2) := by
    have s1 : ∑ i, Pn i * |dz i| ≤ ∑ _i : Fin n, B1 * (M * ∑ k, an k) := by
      refine Finset.sum_le_sum fun i _ => ?_
      calc Pn i * |dz i| ≤ (M * ∑ k, an k) * B1 :=
            mul_le_mul (hP i) (hdz i) (abs_nonneg _) (mul_nonneg hM (Finset.sum_nonneg fun k _ => han k))
        _ = _ := by ring
    have s2 : 2 * |z| * wn * ∑ i, Pn i * |dz i| ≤
        2 * |z| * wn * (n * (B1 * (M * ∑ k, an k))) := by
      refine mul_le_mul_of_nonneg_left (by simpa using s1) (by positivity)
    refine s2.trans ?_
    have hc : 2 * |z| * wn * (n * (B1 * (M * ∑ k, an k))) =
        ∑ k, (2 * B1 * n * M * (|z| * an k)) * wn := by
      have : ∀ k, (2 * B1 * n * M * (|z| * an k)) * wn = (2 * B1 * n * M * |z| * wn) * an k :=
        fun k => by ring
      simp_rw [this, ← Finset.mul_sum]; ring
    rw [hc]
    refine Finset.sum_le_sum fun k _ => ?_
    have hy := young_aux (a := |z| * an k) (b := wn) hlam
    have e1 : (2 * B1 * n * M * (|z| * an k)) * wn = (2 * B1 * n * M) * ((|z| * an k) * wn) := by ring
    have hP2 : 0 ≤ 2 * B1 * n * M := by positivity
    have hy2 : (|z| * an k) * wn ≤ (lam / 8 * (|z| * an k) ^ 2 + 2 / lam * wn ^ 2) := hy
    -- scale by P = 2 B1 n M and use Young with weight P
    have hy3 := young_aux (a := |z| * an k) (b := (2 * B1 * n * M) * wn) hlam
    have e2 : (|z| * an k) * ((2 * B1 * n * M) * wn) = (2 * B1 * n * M * (|z| * an k)) * wn := by ring
    rw [e2] at hy3
    refine hy3.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, sq_abs]; ring
  -- combine
  have hsum2 : ∑ i, (Bz * B1 * (hn i ^ 2 + wn ^ 2) + (lam / 8 * (z ^ 2 * an i ^ 2) +
      2 / lam * Bz ^ 2 * hn i ^ 2)) = Bz * B1 * ∑ i, hn i ^ 2 + n * (Bz * B1 * wn ^ 2) +
      lam / 8 * (z ^ 2 * ∑ i, an i ^ 2) + 2 / lam * Bz ^ 2 * ∑ i, hn i ^ 2 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hsum3 : ∑ k, (lam / 8 * (z ^ 2 * an k ^ 2) + 2 / lam * (2 * B1 * n * M) ^ 2 * wn ^ 2) =
      lam / 8 * (z ^ 2 * ∑ k, an k ^ 2) + n * (2 / lam * (2 * B1 * n * M) ^ 2 * wn ^ 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum2] at p2; rw [hsum3] at p3
  unfold pwC
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have s_h : 0 ≤ ∑ i, hn i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have key : 0 ≤ (Bz * B1 + 2 * Bz ^ 2 / lam) * wn ^ 2 +
      ((n + 1) * (Bz * B1) + 2 * n * (2 * B1 * n * M) ^ 2 / lam + 2 * Bz ^ 2 / lam) * gn ^ 2 +
      (Bz ^ 2 / 2 + n * (Bz * B1) + 2 * n * (2 * B1 * n * M) ^ 2 / lam) * ∑ i, hn i ^ 2 := by
    positivity
  have e : lam / 4 * (z ^ 2 * ∑ k, an k ^ 2) +
        (Bz ^ 2 / 2 + (n + 1) * (Bz * B1) + 2 * n * (2 * B1 * n * M) ^ 2 / lam + 2 * Bz ^ 2 / lam) *
          (wn ^ 2 + gn ^ 2 + ∑ i, hn i ^ 2) -
      (Bz ^ 2 / 2 * (gn ^ 2 + wn ^ 2) + (Bz * B1 * ∑ i, hn i ^ 2 + n * (Bz * B1 * wn ^ 2) +
        lam / 8 * (z ^ 2 * ∑ i, an i ^ 2) + 2 / lam * Bz ^ 2 * ∑ i, hn i ^ 2) +
        (lam / 8 * (z ^ 2 * ∑ k, an k ^ 2) + n * (2 / lam * (2 * B1 * n * M) ^ 2 * wn ^ 2))) =
      (Bz * B1 + 2 * Bz ^ 2 / lam) * wn ^ 2 +
      ((n + 1) * (Bz * B1) + 2 * n * (2 * B1 * n * M) ^ 2 / lam + 2 * Bz ^ 2 / lam) * gn ^ 2 +
      (Bz ^ 2 / 2 + n * (Bz * B1) + 2 * n * (2 * B1 * n * M) ^ 2 / lam) * ∑ i, hn i ^ 2 := by
    ring
  linarith [p1, p2, p3, key, e]

/-- The weighted conjugate test function `ζ² w̄`. -/
def tw (ζ : E n → ℝ) (w : E n → ℂ) : E n → ℂ := fun z => ((ζ z ^ 2 : ℝ) : ℂ) * conj (w z)

theorem contDiff_tw {ζ : E n → ℝ} {w : E n → ℂ} (hζ : ContDiff ℝ ∞ ζ) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (tw ζ w) :=
  (Complex.ofRealCLM.contDiff.comp (hζ.pow 2)).mul (Complex.conjCLE.contDiff.comp hw)

theorem hasCompactSupport_tw {ζ : E n → ℝ} {w : E n → ℂ} (hζc : HasCompactSupport ζ) :
    HasCompactSupport (tw ζ w) := by
  have : HasCompactSupport (fun z => ((ζ z ^ 2 : ℝ) : ℂ)) :=
    hζc.comp_left (g := fun t : ℝ => ((t ^ 2 : ℝ) : ℂ)) (by simp)
  exact this.mul_right

theorem contDiff_flux {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {w : E n → ℂ}
    (hw : ContDiff ℝ ∞ w) (i : Fin n) : ContDiff ℝ ∞ (flux m w i) := by
  unfold flux
  exact ContDiff.sum fun k _ =>
    (Complex.ofRealCLM.contDiff.comp (hm.smooth i k)).mul (contDiff_d1_top hw k)

theorem tw_eq_zero {ζ : E n → ℝ} {w : E n → ℂ} {x : E n} (hx : x ∉ tsupport ζ) : tw ζ w x = 0 := by
  have : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [tw, this]

theorem star_identity {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {w G' : E n → ℂ}
    {H' : Fin n → E n → ℂ} (hw : ContDiff ℝ ∞ w) (hG' : Continuous G')
    (hH' : ∀ i, ContDiff ℝ ∞ (H' i)) {ζ : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (heq : ∀ x ∈ tsupport ζ, -∑ i, d1 (flux m w i) i x = G' x + ∑ i, d1 (H' i) i x) :
    ∫ x, ∑ i, flux m w i x * d1 (tw ζ w) i x =
      (∫ x, G' x * tw ζ w x) - ∫ x, ∑ i, H' i x * d1 (tw ζ w) i x := by
  have hg := contDiff_tw hζ hw
  have hgc : HasCompactSupport (tw ζ w) := hasCompactSupport_tw hζc
  have hg1 : ContDiff ℝ 1 (tw ζ w) := hg.of_le (by exact_mod_cast le_top)
  have hg' : ∀ i, Continuous (d1 (tw ζ w) i) := fun i => (contDiff_d1_top hg i).continuous
  have hgc' : ∀ i, HasCompactSupport (d1 (tw ζ w) i) := fun i => hasCompactSupport_d1 hgc i
  have hΦ : ∀ i, ContDiff ℝ ∞ (flux m w i) := contDiff_flux hm hw
  have hΦ' : ∀ i, Continuous (d1 (flux m w i) i) := fun i => (contDiff_d1_top (hΦ i) i).continuous
  have hH'' : ∀ i, Continuous (d1 (H' i) i) := fun i => (contDiff_d1_top (hH' i) i).continuous
  have Ia : ∀ i, Integrable (fun x => flux m w i x * d1 (tw ζ w) i x) volume := fun i =>
    ((hΦ i).continuous.mul (hg' i)).integrable_of_hasCompactSupport (hgc' i).mul_left
  have Ib : ∀ i, Integrable (fun x => d1 (flux m w i) i x * tw ζ w x) volume := fun i =>
    ((hΦ' i).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have Ic : ∀ i, Integrable (fun x => d1 (H' i) i x * tw ζ w x) volume := fun i =>
    ((hH'' i).mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have Id : ∀ i, Integrable (fun x => H' i x * d1 (tw ζ w) i x) volume := fun i =>
    ((hH' i).continuous.mul (hg' i)).integrable_of_hasCompactSupport (hgc' i).mul_left
  have Ie : Integrable (fun x => G' x * tw ζ w x) volume :=
    (hG'.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  -- Step 1
  have s1 : ∫ x, ∑ i, flux m w i x * d1 (tw ζ w) i x =
      -∫ x, ∑ i, d1 (flux m w i) i x * tw ζ w x := by
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (f := fun i x => flux m w i x * d1 (tw ζ w) i x) (fun i _ => Ia i)]
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ)
      (f := fun i x => d1 (flux m w i) i x * tw ζ w x) (fun i _ => Ib i)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => ibp ((hΦ i).of_le (by exact_mod_cast le_top)) hg1 hgc i
  -- Step 2
  have s2 : ∀ x, -∑ i, d1 (flux m w i) i x * tw ζ w x =
      G' x * tw ζ w x + ∑ i, d1 (H' i) i x * tw ζ w x := by
    intro x
    by_cases hx : x ∈ tsupport ζ
    · have := heq x hx
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ← this]; ring
    · simp [tw_eq_zero hx]
  -- Step 3
  have s3 : ∫ x, (G' x * tw ζ w x + ∑ i, d1 (H' i) i x * tw ζ w x) =
      (∫ x, G' x * tw ζ w x) - ∫ x, ∑ i, H' i x * d1 (tw ζ w) i x := by
    rw [MeasureTheory.integral_add Ie (MeasureTheory.integrable_finsetSum _ fun i _ => Ic i),
      MeasureTheory.integral_finsetSum (s := Finset.univ)
        (f := fun i x => d1 (H' i) i x * tw ζ w x) (fun i _ => Ic i),
      MeasureTheory.integral_finsetSum (s := Finset.univ)
        (f := fun i x => H' i x * d1 (tw ζ w) i x) (fun i _ => Id i)]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have := ibp (hH' i |>.of_le (by exact_mod_cast le_top)) hg1 hgc i
    linear_combination this
  have s4 : -∫ x, ∑ i, d1 (flux m w i) i x * tw ζ w x =
      ∫ x, (G' x * tw ζ w x + ∑ i, d1 (H' i) i x * tw ζ w x) := by
    rw [← MeasureTheory.integral_neg]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall s2)
  rw [s1, s4, s3]

theorem d1_sq_real {ζ : E n → ℝ} {x : E n} (hζ : DifferentiableAt ℝ ζ x) (i : Fin n) :
    d1 (fun z => ζ z ^ 2) i x = 2 * ζ x * d1 ζ i x := by
  have : (fun z => ζ z ^ 2) = fun z => ζ z * ζ z := funext fun z => by ring
  rw [this, d1_mul hζ hζ i]; ring

theorem d1_tw {ζ : E n → ℝ} {w : E n → ℂ} {x : E n} (hζ : DifferentiableAt ℝ ζ x)
    (hw : DifferentiableAt ℝ w x) (i : Fin n) :
    d1 (tw ζ w) i x = ((2 * ζ x * d1 ζ i x : ℝ) : ℂ) * conj (w x) +
      ((ζ x ^ 2 : ℝ) : ℂ) * conj (d1 w i x) := by
  unfold tw
  have hr : DifferentiableAt ℝ (fun z => ζ z ^ 2) x := hζ.pow 2
  have hc : DifferentiableAt ℝ (fun z => conj (w z)) x :=
    Complex.conjCLE.differentiableAt.comp x hw
  rw [d1_real_mul (r := fun z => ζ z ^ 2) hr hc, d1_sq_real hζ, d1_conj hw]

/-- Pointwise algebra: lower bound of the weighted energy. -/
theorem pw_lower {M : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    (hc : ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ ∑ i, ∑ k, ξ i * M i k * ξ k)
    (a : Fin n → ℂ) (wv : ℂ) (z : ℝ) (dz : Fin n → ℝ) :
    lam * (z ^ 2 * ∑ k, ‖a k‖ ^ 2) ≤
      (∑ i, (∑ k, (M i k : ℂ) * a k) *
        (((2 * z * dz i : ℝ) : ℂ) * conj wv + ((z ^ 2 : ℝ) : ℂ) * conj (a i))).re +
      2 * |z| * ‖wv‖ * ∑ i, ‖∑ k, (M i k : ℂ) * a k‖ * |dz i| := by
  set Φ : Fin n → ℂ := fun i => ∑ k, (M i k : ℂ) * a k with hΦ
  have e : ∑ i, Φ i * (((2 * z * dz i : ℝ) : ℂ) * conj wv + ((z ^ 2 : ℝ) : ℂ) * conj (a i)) =
      ((z ^ 2 : ℝ) : ℂ) * ∑ i, Φ i * conj (a i) +
      ((2 * z : ℝ) : ℂ) * conj wv * ∑ i, Φ i * (dz i : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  have h1 := coerc_complex hc a
  rw [e, Complex.add_re]
  have r1 : (((z ^ 2 : ℝ) : ℂ) * ∑ i, Φ i * conj (a i)).re = z ^ 2 * (∑ i, Φ i * conj (a i)).re := by
    rw [Complex.re_ofReal_mul]
  have r2 : -(2 * |z| * ‖wv‖ * ∑ i, ‖Φ i‖ * |dz i|) ≤
      (((2 * z : ℝ) : ℂ) * conj wv * ∑ i, Φ i * (dz i : ℂ)).re := by
    have hb : ‖((2 * z : ℝ) : ℂ) * conj wv * ∑ i, Φ i * (dz i : ℂ)‖ ≤
        2 * |z| * ‖wv‖ * ∑ i, ‖Φ i‖ * |dz i| := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs, abs_mul,
        abs_two]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans hb)).1
    linarith
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  nlinarith [mul_le_mul_of_nonneg_left h1 hz2]

theorem norm_d_le {z : ℝ} {dzi : ℝ} {wv ai : ℂ} :
    ‖((2 * z * dzi : ℝ) : ℂ) * conj wv + ((z ^ 2 : ℝ) : ℂ) * conj ai‖ ≤
      2 * |z| * |dzi| * ‖wv‖ + z ^ 2 * ‖ai‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_conj, Complex.norm_conj,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_pow, sq_abs]

theorem norm_flux_le {M : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : ∀ i k, |M i k| ≤ B) (a : Fin n → ℂ)
    (i : Fin n) : ‖∑ k, (M i k : ℂ) * a k‖ ≤ B * ∑ k, ‖a k‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hB i k) (norm_nonneg _)

theorem hasCompactSupport_of_zero_off {f : E n → ℝ} {ζ : E n → ℝ} (hζc : HasCompactSupport ζ)
    (h : ∀ x, ζ x = 0 → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro hζc.isCompact fun x hx => h x (image_eq_zero_of_notMem_tsupport hx)

theorem energy_estimate {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x i k, |m x i k| ≤ M) {ζ : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    {Bz B1 : ℝ} (hBz : 0 ≤ Bz) (hB1 : 0 ≤ B1) (hz : ∀ x, |ζ x| ≤ Bz)
    (hdz : ∀ x i, |d1 ζ i x| ≤ B1) {lam : ℝ} (hlam : 0 < lam)
    (hc : ∀ x ∈ tsupport ζ, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ)
    {w G' : E n → ℂ} {H' : Fin n → E n → ℂ} (hw : ContDiff ℝ ∞ w) (hG' : Continuous G')
    (hH' : ∀ i, ContDiff ℝ ∞ (H' i))
    (heq : ∀ x ∈ tsupport ζ, -∑ i, d1 (flux m w i) i x = G' x + ∑ i, d1 (H' i) i x) :
    ∫ x, ζ x ^ 2 * ∑ k, ‖d1 w k x‖ ^ 2 ≤
      (4 * pwC n lam M Bz B1 / (3 * lam)) *
        ∫ x in tsupport ζ, (‖w x‖ ^ 2 + ‖G' x‖ ^ 2 + ∑ i, ‖H' i x‖ ^ 2) := by
  set S := tsupport ζ with hS
  set C := pwC n lam M Bz B1 with hC
  have hSc : IsCompact S := hζc.isCompact
  have hg := contDiff_tw hζ hw
  have hgc : HasCompactSupport (tw ζ w) := hasCompactSupport_tw hζc
  have hg' : ∀ i, Continuous (d1 (tw ζ w) i) := fun i => (contDiff_d1_top hg i).continuous
  have hgc' : ∀ i, HasCompactSupport (d1 (tw ζ w) i) := fun i => hasCompactSupport_d1 hgc i
  have hΦ : ∀ i, ContDiff ℝ ∞ (flux m w i) := contDiff_flux hm hw
  have hwd : ∀ k, Continuous (d1 w k) := fun k => (contDiff_d1_top hw k).continuous
  have hζd : ∀ i, Continuous (d1 ζ i) := fun i => (contDiff_d1_top hζ i).continuous
  have hdiffζ : ∀ x, DifferentiableAt ℝ ζ x := fun x => (hζ.differentiable (by simp)) x
  have hdiffw : ∀ x, DifferentiableAt ℝ w x := fun x => (hw.differentiable (by simp)) x
  -- the identity
  have hstar := star_identity hm hw hG' hH' hζ hζc heq
  set F1 : E n → ℂ := fun x => ∑ i, flux m w i x * d1 (tw ζ w) i x with hF1
  set F2 : E n → ℂ := fun x => G' x * tw ζ w x with hF2
  set F3 : E n → ℂ := fun x => ∑ i, H' i x * d1 (tw ζ w) i x with hF3
  have zoff : ∀ x, x ∉ S → ζ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have dgz : ∀ x, ζ x = 0 → ∀ i, d1 (tw ζ w) i x = 0 := fun x hx i => by
    rw [d1_tw (hdiffζ x) (hdiffw x) i, hx]; simp
  have twz : ∀ x, ζ x = 0 → tw ζ w x = 0 := fun x hx => by simp [tw, hx]
  have intz : ∀ {f : E n → ℝ}, Continuous f → (∀ x, ζ x = 0 → f x = 0) → Integrable f volume :=
    fun hf h => hf.integrable_of_hasCompactSupport (hasCompactSupport_of_zero_off hζc h)
  have intzc : ∀ {f : E n → ℂ}, Continuous f → (∀ x, ζ x = 0 → f x = 0) → Integrable f volume :=
    fun {f} hf h => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hSc fun x hx => h x (zoff x hx))
  have cF1 : Continuous F1 := continuous_finsetSum _ fun i _ => (hΦ i).continuous.mul (hg' i)
  have cF2 : Continuous F2 := hG'.mul hg.continuous
  have cF3 : Continuous F3 := continuous_finsetSum _ fun i _ => (hH' i).continuous.mul (hg' i)
  have iF1 : Integrable F1 volume := intzc cF1 fun x hx => by simp [hF1, dgz x hx]
  have iF2 : Integrable F2 volume := intzc cF2 fun x hx => by simp [hF2, twz x hx]
  have iF3 : Integrable F3 volume := intzc cF3 fun x hx => by simp [hF3, dgz x hx]
  have hre : ∫ x, (F1 x).re = (∫ x, (F2 x).re) - ∫ x, (F3 x).re := by
    have := congrArg Complex.re hstar
    rw [Complex.sub_re] at this
    have e1 := integral_re iF1
    have e2 := integral_re iF2
    have e3 := integral_re iF3
    simp only [RCLike.re_to_complex] at e1 e2 e3
    rw [e1, e2, e3]; exact this
  -- pointwise quantities
  set A : E n → ℝ := fun x => ζ x ^ 2 * ∑ k, ‖d1 w k x‖ ^ 2 with hA
  set T3 : E n → ℝ := fun x => 2 * |ζ x| * ‖w x‖ * ∑ i, ‖flux m w i x‖ * |d1 ζ i x| with hT3
  set R : E n → ℝ := fun x => ‖G' x‖ * ζ x ^ 2 * ‖w x‖ +
    ∑ i, ‖H' i x‖ * (2 * |ζ x| * |d1 ζ i x| * ‖w x‖ + ζ x ^ 2 * ‖d1 w i x‖) + T3 x with hR
  set Q : E n → ℝ := fun x => ‖w x‖ ^ 2 + ‖G' x‖ ^ 2 + ∑ i, ‖H' i x‖ ^ 2 with hQ
  have cA : Continuous A := by
    simp only [hA]; exact (hζ.continuous.pow 2).mul (continuous_finsetSum _ fun k _ => (hwd k).norm.pow 2)
  have cT3 : Continuous T3 := by
    simp only [hT3]
    exact ((continuous_const.mul hζ.continuous.abs).mul hw.continuous.norm).mul
      (continuous_finsetSum _ fun i _ => (hΦ i).continuous.norm.mul (hζd i).abs)
  have cR : Continuous R := by
    simp only [hR]
    refine ((hG'.norm.mul (hζ.continuous.pow 2)).mul hw.continuous.norm).add ?_ |>.add cT3
    exact continuous_finsetSum _ fun i _ => (hH' i).continuous.norm.mul
      ((((continuous_const.mul hζ.continuous.abs).mul (hζd i).abs).mul hw.continuous.norm).add
        ((hζ.continuous.pow 2).mul (hwd i).norm))
  have cQ : Continuous Q := by
    simp only [hQ]
    exact ((hw.continuous.norm.pow 2).add (hG'.norm.pow 2)).add
      (continuous_finsetSum _ fun i _ => (hH' i).continuous.norm.pow 2)
  have iA : Integrable A volume := intz cA fun x hx => by simp [hA, hx]
  have iT3 : Integrable T3 volume := intz cT3 fun x hx => by simp [hT3, hx]
  have iR : Integrable R volume := intz cR fun x hx => by simp [hR, hT3, hx]
  have iQS : Integrable (S.indicator Q) volume :=
    (cQ.continuousOn.integrableOn_compact hSc).integrable_indicator hSc.measurableSet
  -- (c) coercive lower bound
  have pc : ∀ x, lam * A x ≤ (F1 x).re + T3 x := by
    intro x
    by_cases hx : x ∈ S
    · have key := pw_lower (hc x hx) (fun k => d1 w k x) (w x) (ζ x) (fun i => d1 ζ i x)
      have e : F1 x = ∑ i, (∑ k, (m x i k : ℂ) * d1 w k x) *
          (((2 * ζ x * d1 ζ i x : ℝ) : ℂ) * conj (w x) + ((ζ x ^ 2 : ℝ) : ℂ) * conj (d1 w i x)) := by
        simp only [hF1, flux, d1_tw (hdiffζ x) (hdiffw x)]
      rw [e]
      simpa [hA, hT3, flux] using key
    · have hz0 := zoff x hx
      have : F1 x = 0 := by simp [hF1, dgz x hz0]
      have h3 : 0 ≤ T3 x := by simp [hT3, hz0]
      simp [hA, hz0, this, h3]
  -- (d) upper bounds for the right-hand side terms
  have pd2 : ∀ x, (F2 x).re ≤ ‖G' x‖ * ζ x ^ 2 * ‖w x‖ := by
    intro x
    refine (Complex.re_le_norm _).trans ?_
    simp only [hF2, tw, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _)]; ring_nf; rfl
  have pd3 : ∀ x, -(F3 x).re ≤ ∑ i, ‖H' i x‖ * (2 * |ζ x| * |d1 ζ i x| * ‖w x‖ + ζ x ^ 2 * ‖d1 w i x‖) := by
    intro x
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, d1_tw (hdiffζ x) (hdiffw x) i]
    exact mul_le_mul_of_nonneg_left norm_d_le (norm_nonneg _)
  -- (e) the Young bound
  have pe : ∀ x, R x ≤ lam / 4 * A x + C * S.indicator Q x := by
    intro x
    by_cases hx : x ∈ S
    · have := pw_real (n := n) (lam := lam) (M := M) (Bz := Bz) (B1 := B1) hlam hM0 hBz hB1 (z := ζ x)
        (hz x) (dz := fun i => d1 ζ i x) (fun i => hdz x i) (wn := ‖w x‖) (gn := ‖G' x‖)
        (norm_nonneg _) (norm_nonneg _) (hn := fun i => ‖H' i x‖) (an := fun k => ‖d1 w k x‖)
        (dn := fun i => 2 * |ζ x| * |d1 ζ i x| * ‖w x‖ + ζ x ^ 2 * ‖d1 w i x‖)
        (Pn := fun i => ‖flux m w i x‖) (fun i => norm_nonneg _) (fun i => norm_nonneg _)
        (fun i => le_rfl) (fun i => norm_nonneg _)
        (fun i => by simpa [flux] using norm_flux_le (hM x) (fun k => d1 w k x) i)
      rw [Set.indicator_of_mem hx]
      simpa [hR, hT3, hA, hQ] using this
    · have hz0 := zoff x hx
      simp [hR, hT3, hA, hz0, Set.indicator_of_notMem hx]
  -- (f) integrate
  have iF1r : Integrable (fun x => (F1 x).re) volume := Complex.reCLM.integrable_comp iF1
  have iF2r : Integrable (fun x => (F2 x).re) volume := Complex.reCLM.integrable_comp iF2
  have iF3r : Integrable (fun x => (F3 x).re) volume := Complex.reCLM.integrable_comp iF3
  have step1 : lam * (∫ x, A x) ≤ ∫ x, ((F1 x).re + T3 x) := by
    rw [← integral_const_mul]
    exact integral_mono (iA.const_mul lam) (iF1r.add iT3) pc
  have step2 : ∫ x, ((F1 x).re + T3 x) = ((∫ x, (F2 x).re) - ∫ x, (F3 x).re) + ∫ x, T3 x := by
    rw [integral_add iF1r iT3, hre]
  have step3 : ((∫ x, (F2 x).re) - ∫ x, (F3 x).re) + (∫ x, T3 x) ≤ ∫ x, R x := by
    have iD : Integrable (fun x => (F2 x).re - (F3 x).re) volume := iF2r.sub iF3r
    rw [← integral_sub iF2r iF3r, ← integral_add iD iT3]
    refine integral_mono (iD.add iT3) iR fun x => ?_
    simp only [hR]
    linarith [pd2 x, pd3 x]
  have step4 : ∫ x, R x ≤ lam / 4 * (∫ x, A x) + C * ∫ x in S, Q x := by
    have : ∫ x, R x ≤ ∫ x, (lam / 4 * A x + C * S.indicator Q x) :=
      integral_mono iR ((iA.const_mul _).add (iQS.const_mul _)) pe
    rw [integral_add (iA.const_mul _) (iQS.const_mul _), integral_const_mul, integral_const_mul,
      integral_indicator hSc.measurableSet] at this
    exact this
  have hCpos : 0 ≤ C := by
    simp only [hC, pwC]; positivity
  have hfinal : 3 * lam / 4 * (∫ x, A x) ≤ C * ∫ x in S, Q x := by linarith
  have : (∫ x, A x) ≤ (4 * C / (3 * lam)) * ∫ x in S, Q x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  exact this

end LocalCalderon.Thm21.IH
