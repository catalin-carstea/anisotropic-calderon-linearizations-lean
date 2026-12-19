module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE5R1
public import Proof.LocalCalderon.ENodeE5Pt
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.CutRegRadius
import Mathlib

/-! # E5: the `R₁` side, pointwise in `y` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Size constant of the first-moment bound. -/
def Msz (Bφ Cf : ℝ) : ℝ := Bφ + (Cf * (2 * Bφ)) * Cf

theorem r1_point {K : ℕ → ℝ} {Kc : ℝ} (S : Setting n) (hStd : S.Std K Kc) {θ₀ : ℝ → ℝ}
    {m : ℕ} {s Cc : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {H' R₁ R₂c : P n → ℂ}
    (hE : S.Errors θ₀ m s Cc H' R₁ R₂c)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K)
    {l : ℕ} (hl : l ≤ 1) {Cf : ℝ} (hCf : 0 ≤ Cf) {q : ℕ} {Vf : Fin q → E n → ℂ}
    (hJ : S.C.JetFamily l Cf Vf) {Sop : (E n → ℂ) → E n → ℂ} (hSop : LocOp l Sop)
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) {Bφ : ℝ} (hB0 : 0 ≤ Bφ)
    (hφ0 : ∀ x, ‖φ x‖ ≤ Bφ) (hφ1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ Bφ)
    (hφ2 : ∀ x, ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Bφ) {y : E n} (hy : y ∈ S.C.Y)
    (hmom : ∀ k, mom1 R₁ (Vf k) y + Sop (Vf k) y = 0) :
    ‖mom1 R₁ φ y + Sop φ y‖ₑ ≤ ENNReal.ofReal Cc *
      ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * (Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1) * S.C.r m s y ^ (1 + l)) +
        (S.C.r m s y)⁻¹ * (Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1) * S.C.r m s y ^ l)) *
      ((ENNReal.ofReal ((EC n K * S.C.r m s y) ^ n) * volume (ball (0 : E n) 1)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (S.C.r m s y ^ 2) * S.C.M2 m s H' y) ^ (1 / 2 : ℝ)) := by
  have hC := hStd.bounded
  have hΩopen := S.C.Ω.isOpen
  have hyΩ : y ∈ (S.C.Ω : Set (E n)) := S.C.Y_sub_Ω hy
  have hr := BG.Collar_r_pos S.C (m := m) hs.1 y
  have hrW : S.C.r m s y ≤ BG.W0 ^ m := LocalCalderon.Thm21.Geom.CutReg.r_le_W0pow S.C hs hy
  have hE0 := EC_pos (n := n) K
  obtain ⟨coef, hSc, hv, hd⟩ := hJ.2 y hyΩ (φ y) (fderiv ℝ φ y)
  have hS : ∑ k, ‖coef k‖ ≤ Cf * (2 * Bφ) := by
    refine hSc.trans (mul_le_mul_of_nonneg_left ?_ hCf)
    linarith [hφ0 y, hφ1 y]
  have hSnn : 0 ≤ ∑ k, ‖coef k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMnn : 0 ≤ Msz Bφ Cf := by unfold Msz; positivity
  have hM : Bφ + (∑ k, ‖coef k‖) * Cf ≤ Msz Bφ Cf := by
    unfold Msz; nlinarith
  have hMnn' : 0 ≤ Bφ + (∑ k, ‖coef k‖) * Cf := by positivity
  -- support and regularity of the slice
  have hsuppΩ : ∀ w, R₁ (w, y) ≠ 0 → w ∈ (S.C.Ω : Set (E n)) := by
    obtain ⟨hs1, -⟩ := hE
    intro w hw
    obtain ⟨-, -, -, hed2⟩ := hs1 (w, y) hw
    have hlt : S.C.ed w y < ENNReal.ofReal (4 * S.C.r m s y) :=
      lt_of_le_of_lt hed2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    exact (near_facts S.C hC hs hy h1 h2 hlt).2.2.1
  have hi1y : Integrable (fun w => R₁ (w, y)) := by
    obtain ⟨-, -, -, -, hi1, -⟩ := hE
    exact hi1 y
  have hV : ∀ k, ContDiffOn ℝ ((l + 1 : ℕ)) (Vf k) S.C.Ω := fun k => (hJ.1 k).1
  have hVb : ∀ k, ∀ x ∈ (S.C.Ω : Set (E n)), ‖Vf k x‖ ≤ Cf := fun k x hx => by
    simpa using (hJ.1 k).2 x hx 0 (Nat.zero_le _)
  have hVc : ∀ k, ContinuousOn (Vf k) S.C.Ω := fun k => (hV k).continuousOn
  have hφ1c : ContDiff ℝ 1 φ := by
    have hc : ∀ j : ℕ, ContDiff ℝ j φ := fun j => hφ.of_le (by exact_mod_cast le_top)
    simpa using hc 1
  have h1' : ∀ k, ContDiffOn ℝ 1 (Vf k) S.C.Ω := fun k =>
    (hV k).of_le (by exact_mod_cast Nat.le_add_left 1 l)
  have hgc1 : ContDiffOn ℝ 1 (jetErr Vf coef φ) S.C.Ω :=
    hφ1c.contDiffOn.sub (ContDiffOn.sum fun k _ => contDiffOn_const.mul (h1' k))
  have hgc : ContinuousOn (jetErr Vf coef φ) S.C.Ω := hgc1.continuousOn
  have hgb : ∀ x ∈ (S.C.Ω : Set (E n)), ‖jetErr Vf coef φ x‖ ≤ Bφ + (∑ k, ‖coef k‖) * Cf := by
    intro x hx
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add (hφ0 x) ((norm_sum_le _ _).trans ?_)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hVb k x hx) (norm_nonneg _)
  have hIg := integrable_mul_cont hi1y hΩopen hsuppΩ hgc hMnn' hgb
  have hIV : ∀ k, Integrable (fun w => R₁ (w, y) * Vf k w) := fun k =>
    integrable_mul_cont hi1y hΩopen hsuppΩ (hVc k) (le_trans (norm_nonneg _) (hVb k y hyΩ)) (hVb k)
  -- the identity
  have hdiff : ∀ k, DifferentiableAt ℝ (Vf k) y := fun k =>
    ((h1' k).differentiableOn one_ne_zero).differentiableAt (hΩopen.mem_nhds hyΩ)
  have hdd : l = 1 → fderiv ℝ (fun x => ∑ k, coef k * Vf k x) y = fderiv ℝ φ y := hd
  have hloc := locop_jet hl hSop hdiff hv hdd
  have hid : mom1 R₁ φ y + Sop φ y = ∫ w, R₁ (w, y) * jetErr Vf coef φ w := by
    have hpt : ∀ w, R₁ (w, y) * φ w =
        R₁ (w, y) * jetErr Vf coef φ w + ∑ k, coef k * (R₁ (w, y) * Vf k w) := by
      intro w
      have : R₁ (w, y) * ∑ i, coef i * Vf i w = ∑ i, coef i * (R₁ (w, y) * Vf i w) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      simp only [jetErr]
      rw [mul_sub, this]; ring
    have hm1 : mom1 R₁ φ y = (∫ w, R₁ (w, y) * jetErr Vf coef φ w) +
        ∑ k, coef k * mom1 R₁ (Vf k) y := by
      clear * - hIg hIV hpt
      unfold mom1
      simp_rw [hpt]
      rw [integral_add hIg (integrable_finsetSum _ fun k _ => (hIV k).const_mul (coef k)),
        integral_finsetSum _ fun k _ => (hIV k).const_mul (coef k)]
      simp_rw [integral_const_mul]
    have hsum : ∑ k, coef k * mom1 R₁ (Vf k) y = -(Sop φ y) := by
      rw [← hloc, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      clear * - hmom k
      rw [eq_neg_of_add_eq_zero_left (hmom k)]
      ring
    rw [hm1, hsum]; ring
  rw [hid]
  -- bounds on the annulus
  have hann : ∀ w ∈ S.C.ann m s y, ‖w - y‖ ≤ EC n K * S.C.r m s y ∧ w ∈ (S.C.Ω : Set (E n)) ∧
      segment ℝ y w ⊆ (S.C.Ω : Set (E n)) := by
    intro w hw
    obtain ⟨a, b, -⟩ := ann_facts S.C hC hs hy h1 h2 hw
    have hlt : ‖w - y‖ < RhoE n K :=
      lt_of_le_of_lt a (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrW hE0.le) h2)
    exact ⟨a, b, segment_sub_of fun t ht =>
      ball_in_Omega S.C hC hy (RhoE_pos K) le_rfl w (by simpa [dist_eq_norm] using hlt) t ht⟩
  have hQ : 1 ≤ EC n K ^ 2 + EC n K + 1 := by nlinarith
  have hbounds : ∀ w ∈ S.C.ann m s y,
      ‖jetErr Vf coef φ w‖ ≤ Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1) * S.C.r m s y ^ (1 + l) ∧
      ‖fderiv ℝ (jetErr Vf coef φ) w‖ ≤
        Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1) * S.C.r m s y ^ l := by
    intro w hw
    obtain ⟨hn, -, hsg⟩ := hann w hw
    have hn2 : ‖w - y‖ ^ 2 ≤ (EC n K * S.C.r m s y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hEr : 0 ≤ EC n K * S.C.r m s y := by positivity
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl with h | h
    · subst h
      obtain ⟨hb1, hb0⟩ := jetErr_zero S.C hJ hφ hsg hv (Bφ := Bφ) (fun z _ => hφ1 z)
      have hb0' : ‖jetErr Vf coef φ w‖ ≤ Msz Bφ Cf * (EC n K * S.C.r m s y) :=
        hb0.trans (mul_le_mul hM hn (norm_nonneg _) hMnn)
      refine ⟨?_, ?_⟩
      · simp only [add_zero, pow_one]
        refine hb0'.trans ?_
        have : EC n K ≤ EC n K ^ 2 + EC n K + 1 := by nlinarith
        calc Msz Bφ Cf * (EC n K * S.C.r m s y) = Msz Bφ Cf * EC n K * S.C.r m s y := by ring
          _ ≤ Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1) * S.C.r m s y := by gcongr
      · simp only [pow_zero, mul_one]
        refine hb1.trans ?_
        calc Bφ + (∑ k, ‖coef k‖) * Cf ≤ Msz Bφ Cf := hM
          _ = Msz Bφ Cf * 1 := (mul_one _).symm
          _ ≤ _ := by gcongr
    · subst h
      obtain ⟨hb1, hb0⟩ := jetErr_one S.C hJ hφ hsg hyΩ hv (hd rfl) (Bφ := Bφ) (fun z _ => hφ2 z)
      refine ⟨?_, ?_⟩
      · refine hb0.trans ?_
        calc (Bφ + (∑ k, ‖coef k‖) * Cf) * ‖w - y‖ ^ 2 ≤ Msz Bφ Cf * (EC n K * S.C.r m s y) ^ 2 :=
              mul_le_mul hM hn2 (sq_nonneg _) hMnn
          _ = Msz Bφ Cf * EC n K ^ 2 * S.C.r m s y ^ (1 + 1) := by ring
          _ ≤ Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1) * S.C.r m s y ^ (1 + 1) := by
              have : EC n K ^ 2 ≤ EC n K ^ 2 + EC n K + 1 := by nlinarith
              gcongr
      · refine hb1.trans ?_
        calc (Bφ + (∑ k, ‖coef k‖) * Cf) * ‖w - y‖ ≤ Msz Bφ Cf * (EC n K * S.C.r m s y) :=
              mul_le_mul hM hn (norm_nonneg _) hMnn
          _ = Msz Bφ Cf * EC n K * S.C.r m s y ^ 1 := by ring
          _ ≤ Msz Bφ Cf * (EC n K ^ 2 + EC n K + 1) * S.C.r m s y ^ 1 := by
              have : EC n K ≤ EC n K ^ 2 + EC n K + 1 := by nlinarith
              gcongr
  have hwide : ∀ w ∈ S.C.annWide m s y, w ∈ (S.C.Ω : Set (E n)) := by
    intro w hw
    exact (near_facts S.C hC hs hy h1 h2 hw.2).2.2.1
  exact pair1_bound S hStd hs hE hy h1 h2 (hgc1.mono hwide)
    (fun w hw => (hbounds w hw).1) (fun w hw => (hbounds w hw).2)

end LocalCalderon.Thm21.Geom.E5
