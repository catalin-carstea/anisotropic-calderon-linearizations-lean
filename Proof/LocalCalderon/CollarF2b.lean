module
public import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD4Elliptic
import Proof.LocalCalderon.CollarF2bGeom
import Proof.LocalCalderon.CollarF2bAux

/-! # F2b `intermediate_bound` (TeX 1666–1700)

Proof.  Ellipticity of `C.g` on `C.Ω` (from `Bounded K`) and the compact `Kc ⊆ Ω` give a
Euclidean ball around `y ∈ Y` inside `Ω` on which the Euclidean and intrinsic distances are
comparable (`CollarF2bGeom`).  For `m ≥ m₀`, `z = r^{1/18}` is below an explicit constant `zK`
depending on `K` only, so `x`, the annulus, and the segments from `y` to the annulus all lie in
that ball and the segment points are at Euclidean distance `≳ z` from `x`.  Greenbounds then give
`|G(x,y)| ≲ z^{-n}` and `|∂φ| ≲ z^{-n}` for `φ = G(x,·) - G(x,y) v / v(y)` on the segment, so
`|φ| ≲ r z^{-n}` on the annulus.  The pairing hypothesis and Cauchy–Schwarz, with the volume of the
annulus `≲ r^n` (Euclidean ball), finish. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace F2b

def lK (K : ℕ → ℝ) : ℝ := (K 0)⁻¹ * Real.exp (-2 * K 0 ^ 2)
def LK (K : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ 2 * K 0 * Real.exp (2 * K 0 ^ 2)
def aK (K : ℕ → ℝ) : ℝ := Real.sqrt (lK K)
def bK (K : ℕ → ℝ) (n : ℕ) : ℝ := Real.sqrt (LK K n)
def ρK (K : ℕ → ℝ) (n : ℕ) : ℝ := (K 0)⁻¹ / bK K n
def zK (K : ℕ → ℝ) (n : ℕ) : ℝ :=
  min (min (aK K * ρK K n / 8) (aK K / (16 * bK K n))) (1 / 2)
def pN (n : ℕ) : ℝ := (n : ℝ) - 2 * alphaN n

theorem lK_pos {K : ℕ → ℝ} (hK : 0 < K 0) : 0 < lK K := by
  unfold lK; positivity
theorem LK_pos {K : ℕ → ℝ} {n : ℕ} (hK : 0 < K 0) (hn : 1 ≤ n) : 0 < LK K n := by
  unfold LK
  have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity
theorem aK_pos {K : ℕ → ℝ} (hK : 0 < K 0) : 0 < aK K := Real.sqrt_pos.2 (lK_pos hK)
theorem bK_pos {K : ℕ → ℝ} {n : ℕ} (hK : 0 < K 0) (hn : 1 ≤ n) : 0 < bK K n :=
  Real.sqrt_pos.2 (LK_pos hK hn)
theorem ρK_pos {K : ℕ → ℝ} {n : ℕ} (hK : 0 < K 0) (hn : 1 ≤ n) : 0 < ρK K n := by
  have := bK_pos hK hn; unfold ρK; positivity
theorem zK_pos {K : ℕ → ℝ} {n : ℕ} (hK : 0 < K 0) (hn : 1 ≤ n) : 0 < zK K n := by
  have := aK_pos hK; have := bK_pos (n := n) hK hn; have := ρK_pos hK hn
  unfold zK; refine lt_min (lt_min ?_ ?_) (by norm_num) <;> positivity

theorem pN_facts (hn : 2 ≤ n) : 1 ≤ pN n ∧ pN n + 1 ≤ n := by
  unfold pN alphaN
  by_cases h : 3 ≤ n
  · have : (3 : ℝ) ≤ n := by exact_mod_cast h
    simp only [h, if_true]; constructor <;> linarith
  · have hn2 : n = 2 := by omega
    subst hn2; simp only [h, if_false]; constructor <;> norm_num

theorem ellip (K : ℕ → ℝ) (hK : 0 < K 0) (C : Collar n) (hC : C.Bounded K) :
    (∀ x ∈ C.Ω, ∀ v : E n, lK K * ‖v‖ ^ 2 ≤ gIn C.g x v v) ∧
    (∀ x ∈ C.Ω, ∀ v : E n, gIn C.g x v v ≤ LK K n * ‖v‖ ^ 2) :=
  ⟨fun x hx v => (D4Local.collar_metric_elliptic K hK C hC hx v).1,
   fun x hx v => (D4Local.collar_metric_elliptic K hK C hC hx v).2⟩

/-- Constants of the conclusion. -/
def CHval (K : ℕ → ℝ) (n : ℕ) (CG Cv Cc : ℝ) : ℝ :=
  let b := bK K n
  let a := aK K
  let p := pN n
  let c₁ := CG * (4 * b) ^ p
  let C₁ := CG * ((4 * b) ^ p * (4 * b)) + CG * (4 * b) ^ p * Cv * Cv
  let C₂ := C₁ * (3 / a + 1)
  let V₁ := (3 / a) ^ n * (volume (Metric.ball (0 : E n) 1)).toReal
  max 1 (max c₁ (max Cc 0 * C₂ * V₁ ^ (1 / 2 : ℝ)))


/-- Geometric part: everything about the Euclidean picture around `y`. -/
theorem geom_pack (hn : 2 ≤ n) (K : ℕ → ℝ) (hK : 0 < K 0) (C : Collar n) (hC : C.Bounded K)
    {y : E n} (hy : y ∈ C.Y) :
    (∀ u, ‖u - y‖ < ρK K n → u ∈ C.Ω) ∧
    (∀ u w, ‖u - y‖ < ρK K n → ‖w - y‖ < ρK K n →
      C.ed u w ≤ ENNReal.ofReal (bK K n * ‖u - w‖)) ∧
    (∀ w t, 0 < t → C.ed w y < ENNReal.ofReal t → aK K * ‖w - y‖ < t) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlow, hup⟩ := ellip K hK C hC
  have hΛ : 0 ≤ LK K n := (LK_pos hK hn1).le
  have hb := bK_pos (n := n) hK hn1
  have hR : (K 0)⁻¹ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
  have hsq : Real.sqrt (LK K n) * ρK K n < 2 * C.R := by
    have : bK K n * ρK K n = (K 0)⁻¹ := by unfold ρK; field_simp
    have h2 : Real.sqrt (LK K n) * ρK K n = (K 0)⁻¹ := this
    rw [h2]; linarith [C.R_pos]
  have hB1 : ∀ u, ‖u - y‖ < ρK K n → u ∈ C.Ω :=
    fun u hu => ball_subset_Omega C hΛ hup hy hsq hu
  refine ⟨hB1, ?_, ?_⟩
  · intro u w hu hw
    apply ed_le_euc_of_segment C hΛ hup
    intro t ht
    apply hB1
    have hu' : u ∈ Metric.ball y (ρK K n) := by rwa [Metric.mem_ball, dist_eq_norm]
    have hw' : w ∈ Metric.ball y (ρK K n) := by rwa [Metric.mem_ball, dist_eq_norm]
    have hmem := (convex_ball y (ρK K n)) hu' hw' (sub_nonneg.2 ht.2) ht.1 (by ring)
    have heq : u + t • (w - u) = (1 - t) • u + t • w := by module
    rw [heq]
    rwa [Metric.mem_ball, dist_eq_norm] at hmem
  · intro w t ht h
    have := lt_of_le_of_lt (ed_ge_euc C (lK_pos hK) hlow w y) h
    exact (ENNReal.ofReal_lt_ofReal_iff ht).1 this


/-- Pointwise estimate, for one `(m, s, C, y, x)` with `z = r^{1/18}` below `zK`. -/
theorem point_bound (hn : 2 ≤ n) (K : ℕ → ℝ) (hK : 0 < K 0) (CG Cv Cc : ℝ) (hCv : 0 < Cv)
    (m : ℕ) (s : ℝ) (C : Collar n) (hC : C.Bounded K)
    (H G R₁ : P n → ℂ) (v a : E n → ℂ)
    (hG1 : ∀ x ∈ C.Ω, ∀ w ∈ C.Ω, x ≠ w → DifferentiableAt ℝ (fun w' => G (x, w')) w ∧
        ‖G (x, w)‖ + ‖x - w‖ * ‖fderiv ℝ (fun w' => G (x, w')) w‖ ≤
          CG * ‖x - w‖ ^ (2 * alphaN n - n))
    (hG2 : ∀ x ∈ C.Ω, ContDiffOn ℝ 1 (fun w' => G (x, w')) ((C.Ω : Set (E n)) \ {x}))
    (hv : ContDiffOn ℝ 1 v C.Ω ∧ ∀ w ∈ C.Ω, Cv⁻¹ ≤ ‖v w‖ ∧ ‖v w‖ ≤ Cv ∧ ‖fderiv ℝ v w‖ ≤ Cv)
    (hpair : ∀ y ∈ C.Y, ∀ φ : E n → ℂ,
        ContDiffOn ℝ 1 φ {w | ENNReal.ofReal (C.r m s y) < C.ed w y ∧
          C.ed w y < ENNReal.ofReal (4 * C.r m s y)} →
        ‖∫ w, R₁ (w, y) * φ w‖ₑ ≤ ENNReal.ofReal Cc *
          ∫⁻ w in {w | ENNReal.ofReal (2 * C.r m s y) < C.ed w y ∧
              C.ed w y < ENNReal.ofReal (3 * C.r m s y)},
            ‖H (w, y)‖ₑ * ENNReal.ofReal ((C.r m s y ^ 2)⁻¹ * ‖φ w‖ +
              (C.r m s y)⁻¹ * ‖fderiv ℝ φ w‖))
    (hrep : ∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (C.z m s y / 2) < C.ed x y →
        C.ed x y < ENNReal.ofReal (3 * C.z m s y) →
        H (x, y) = a y * G (x, y) + ∫ w, R₁ (w, y) * (G (x, w) - G (x, y) * v w / v y))
    {y : E n} (hy : y ∈ C.Y) (hr0 : 0 < C.r m s y) (hzz : C.z m s y ≤ zK K n)
    {x : E n} (hx1 : ENNReal.ofReal (C.z m s y / 2) < C.ed x y)
    (hx2 : C.ed x y < ENNReal.ofReal (3 * C.z m s y)) :
    ‖H (x, y)‖ₑ ≤ ENNReal.ofReal (CHval K n CG Cv Cc * C.z m s y ^ (-(n : ℝ))) *
      (‖a y‖ₑ + ENNReal.ofReal (C.r m s y ^ ((n : ℝ) / 2)) * C.M2 m s H y ^ (1 / 2 : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hB1, hB2, hB3⟩ := geom_pack hn K hK C hC hy
  have ha := aK_pos hK
  have hb := bK_pos (n := n) hK hn1
  have hρ := ρK_pos (n := n) hK hn1
  obtain ⟨hp1, hpn⟩ := pN_facts hn
  have hyΩ : y ∈ (C.Ω : Set (E n)) := C.Ωc_sub (by rw [C.Y_def] at hy; exact hy.1)
  -- scales
  set r := C.r m s y with hrdef
  set z := C.z m s y with hzdef
  have hz0 : 0 < z := Real.rpow_pos_of_pos hr0 _
  have hr18 : r = z ^ 18 := by
    rw [hzdef, Collar.z, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hz1 : z ≤ 1 := hzz.trans ((min_le_right _ _).trans (by norm_num))
  have hz8 : z ≤ aK K * ρK K n / 8 := hzz.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hz16 : z ≤ aK K / (16 * bK K n) :=
    hzz.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrz : r ≤ z := by rw [hr18]; exact pow_le_of_le_one hz0.le hz1 (by norm_num)
  have hrz2 : r ≤ z * z := by
    rw [hr18]
    have : z ^ 17 ≤ z := pow_le_of_le_one hz0.le hz1 (by norm_num)
    calc z ^ 18 = z * z ^ 17 := by ring
      _ ≤ z * z := by gcongr
  have h16 : 16 * bK K n * r ≤ aK K * z := by
    have h1 : 16 * bK K n * z ≤ aK K := by
      have := (le_div_iff₀ (by positivity : 0 < 16 * bK K n)).1 hz16
      linarith
    calc 16 * bK K n * r ≤ 16 * bK K n * (z * z) := by gcongr
      _ = (16 * bK K n * z) * z := by ring
      _ ≤ aK K * z := by gcongr
  -- the point x
  have hxa : aK K * ‖x - y‖ < 3 * z := hB3 x (3 * z) (by positivity) hx2
  have hxρ : ‖x - y‖ < ρK K n := by
    have : aK K * ‖x - y‖ < aK K * ρK K n := by nlinarith [mul_pos ha hρ]
    exact lt_of_mul_lt_mul_left this ha.le
  have hxΩ : x ∈ (C.Ω : Set (E n)) := hB1 x hxρ
  have hyρ : ‖y - y‖ < ρK K n := by simpa using hρ
  have hxlow : z / 2 < bK K n * ‖x - y‖ := by
    have h := lt_of_lt_of_le hx1 (hB2 x y hxρ (by simpa using hρ))
    exact ((ENNReal.ofReal_lt_ofReal_iff').1 h).1
  have hσ : 0 < z / (4 * bK K n) := by positivity
  have hxy_low : z / (2 * bK K n) < ‖x - y‖ := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [hxlow]
  -- points near y
  have hu : ∀ u, ‖u - y‖ ≤ 4 * r / aK K →
      u ∈ (C.Ω : Set (E n)) ∧ z / (4 * bK K n) ≤ ‖x - u‖ := by
    intro u huy
    have h4 : 4 * r / aK K ≤ z / (4 * bK K n) := by
      rw [div_le_div_iff₀ ha (by positivity)]; nlinarith [h16]
    have h5 : 4 * r / aK K ≤ ρK K n / 2 := by
      rw [div_le_iff₀ ha]; nlinarith [hz8, hrz]
    refine ⟨hB1 u (by linarith), ?_⟩
    have hxu : ‖x - y‖ ≤ ‖x - u‖ + ‖u - y‖ := by
      calc ‖x - y‖ = ‖(x - u) + (u - y)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have : z / (2 * bK K n) = z / (4 * bK K n) + z / (4 * bK K n) := by field_simp; ring
    linarith
  have hy4 : ‖y - y‖ ≤ 4 * r / aK K := by simp only [sub_self, norm_zero]; positivity
  have hne_of : ∀ u, ‖u - y‖ ≤ 4 * r / aK K → x ≠ u := by
    intro u huy h
    have := (hu u huy).2
    rw [h, sub_self, norm_zero] at this
    linarith
  have hCG : 0 ≤ CG := by
    obtain ⟨-, hbd⟩ := hG1 x hxΩ y hyΩ (hne_of y hy4)
    have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne_of y hy4))
    have h0 : 0 ≤ CG * ‖x - y‖ ^ (2 * alphaN n - n) :=
      (by positivity : 0 ≤ ‖G (x, y)‖ + ‖x - y‖ * ‖fderiv ℝ (fun w' => G (x, w')) y‖).trans hbd
    exact (mul_nonneg_iff_of_pos_right (Real.rpow_pos_of_pos hpos _)).1 h0
  have hgreen : ∀ u, ‖u - y‖ ≤ 4 * r / aK K →
      DifferentiableAt ℝ (fun w' => G (x, w')) u ∧
      ‖G (x, u)‖ ≤ CG * (4 * bK K n) ^ pN n * z ^ (-(n : ℝ)) ∧
      ‖fderiv ℝ (fun w' => G (x, w')) u‖ ≤
        CG * ((4 * bK K n) ^ pN n * (4 * bK K n)) * z ^ (-(n : ℝ)) := by
    intro u huy
    obtain ⟨huΩ, hxu⟩ := hu u huy
    obtain ⟨hd, hbd⟩ := hG1 x hxΩ u huΩ (hne_of u huy)
    have he : 2 * alphaN n - (n : ℝ) = -pN n := by unfold pN; ring
    rw [he] at hbd
    obtain ⟨h1, h2⟩ := green_scalar (z := z) (b := bK K n) (p := pN n) (nn := (n : ℝ)) (CG := CG)
      hz0 hz1 hb hp1 hpn hCG hxu (norm_nonneg _) (norm_nonneg _) hbd
    exact ⟨hd, h1, h2⟩
  -- the test function
  set φ : E n → ℂ := fun w => G (x, w) - G (x, y) * v w / v y with hφ
  have hvy : v y ≠ 0 := by
    have h := (hv.2 y hyΩ).1
    have : 0 < ‖v y‖ := lt_of_lt_of_le (inv_pos.2 hCv) h
    exact norm_pos_iff.1 this
  have hvdiff : ∀ u ∈ (C.Ω : Set (E n)), DifferentiableAt ℝ v u := fun u hu =>
    (hv.1.differentiableOn one_ne_zero).differentiableAt (C.Ω.isOpen.mem_nhds hu)
  set C₁ : ℝ := CG * ((4 * bK K n) ^ pN n * (4 * bK K n)) +
    CG * (4 * bK K n) ^ pN n * Cv * Cv with hC₁
  have hC₁0 : 0 ≤ C₁ := by
    have : 0 ≤ (4 * bK K n) ^ pN n := Real.rpow_nonneg (by positivity) _
    rw [hC₁]; positivity
  have hzn : 0 ≤ z ^ (-(n : ℝ)) := Real.rpow_nonneg hz0.le _
  have hφd : ∀ u, ‖u - y‖ ≤ 4 * r / aK K →
      DifferentiableAt ℝ φ u ∧ ‖fderiv ℝ φ u‖ ≤ C₁ * z ^ (-(n : ℝ)) := by
    intro u huy
    obtain ⟨huΩ, -⟩ := hu u huy
    obtain ⟨hGd, -, hdg⟩ := hgreen u huy
    obtain ⟨-, hgy, -⟩ := hgreen y hy4
    have hvd := hvdiff u huΩ
    have hφ' : φ = fun w => G (x, w) - (G (x, y) * (v y)⁻¹) * v w := by
      funext w; simp only [hφ]; rw [div_eq_mul_inv]; ring
    have hD : HasFDerivAt φ (fderiv ℝ (fun w' => G (x, w')) u -
        (G (x, y) * (v y)⁻¹) • fderiv ℝ v u) u := by
      rw [hφ']
      exact hGd.hasFDerivAt.sub (hvd.hasFDerivAt.const_mul (G (x, y) * (v y)⁻¹))
    refine ⟨hD.differentiableAt, ?_⟩
    rw [hD.fderiv]
    have hvinv : ‖(v y)⁻¹‖ ≤ Cv := by
      rw [norm_inv]
      have hpos : 0 < ‖v y‖ := lt_of_lt_of_le (inv_pos.2 hCv) (hv.2 y hyΩ).1
      exact (inv_le_comm₀ hpos hCv).2 (hv.2 y hyΩ).1
    have hL : ‖fderiv ℝ v u‖ ≤ Cv := (hv.2 u huΩ).2.2
    calc _ ≤ ‖fderiv ℝ (fun w' => G (x, w')) u‖ + ‖(G (x, y) * (v y)⁻¹) • fderiv ℝ v u‖ :=
          norm_sub_le _ _
      _ ≤ ‖fderiv ℝ (fun w' => G (x, w')) u‖ + (‖G (x, y)‖ * ‖(v y)⁻¹‖) * ‖fderiv ℝ v u‖ := by
          gcongr
          have h := norm_smul_le (G (x, y) * (v y)⁻¹) (fderiv ℝ v u)
          rwa [norm_mul] at h
      _ ≤ CG * ((4 * bK K n) ^ pN n * (4 * bK K n)) * z ^ (-(n : ℝ)) +
            (CG * (4 * bK K n) ^ pN n * z ^ (-(n : ℝ))) * Cv * Cv := by gcongr
      _ = C₁ * z ^ (-(n : ℝ)) := by rw [hC₁]; ring
  have hφy : φ y = 0 := by simp [hφ, mul_div_cancel_right₀ _ hvy]
  have hmvt : ∀ w, ‖w - y‖ ≤ 3 * r / aK K → ‖φ w‖ ≤ C₁ * z ^ (-(n : ℝ)) * (3 * r / aK K) := by
    intro w hw
    have hw4 : ‖w - y‖ ≤ 4 * r / aK K := hw.trans (by gcongr; norm_num)
    have hmem : ∀ u, u ∈ Metric.closedBall y (4 * r / aK K) → ‖u - y‖ ≤ 4 * r / aK K := by
      intro u hu'; rwa [Metric.mem_closedBall, dist_eq_norm] at hu'
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := φ)
      (s := Metric.closedBall y (4 * r / aK K)) (C := C₁ * z ^ (-(n : ℝ))) (x := y) (y := w)
      (fun u hu' => (hφd u (hmem u hu')).1) (fun u hu' => (hφd u (hmem u hu')).2)
      (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity))
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hw4)
    rw [hφy, sub_zero] at h
    refine h.trans ?_
    gcongr
  -- the annulus
  set S : Set (E n) :=
    {w | ENNReal.ofReal (2 * r) < C.ed w y ∧ C.ed w y < ENNReal.ofReal (3 * r)} with hS
  have hSm : MeasurableSet S := by
    have hm : Measurable fun w : E n => C.ed w y :=
      (Collar.enode_ed_measurable C).comp (measurable_id.prodMk measurable_const)
    exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hSw : ∀ w ∈ S, ‖w - y‖ ≤ 3 * r / aK K := by
    intro w hw
    have := hB3 w (3 * r) (by positivity) hw.2
    rw [le_div_iff₀ ha]; nlinarith
  set ν : ℝ := (volume (Metric.ball (0 : E n) 1)).toReal with hν
  have hνeq : volume (Metric.ball (0 : E n) 1) = ENNReal.ofReal ν :=
    (ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)).ne).symm
  have hν0 : 0 ≤ ν := ENNReal.toReal_nonneg
  set V₁ : ℝ := (3 / aK K) ^ n * ν with hV₁
  have hV₁0 : 0 ≤ V₁ := by rw [hV₁]; positivity
  have hvol : volume S ≤ ENNReal.ofReal (V₁ * r ^ n) := by
    have hsub : S ⊆ Metric.ball y (3 * r / aK K) := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ ha]
      have := hB3 w (3 * r) (by positivity) hw.2
      linarith
    calc volume S ≤ volume (Metric.ball y (3 * r / aK K)) := measure_mono hsub
      _ = ENNReal.ofReal ((3 * r / aK K) ^ n) * volume (Metric.ball (0 : E n) 1) := by
          rw [Measure.addHaar_ball_of_pos volume y (by positivity), finrank_euclideanSpace_fin]
      _ = ENNReal.ofReal (V₁ * r ^ n) := by
          rw [hνeq, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hV₁, show 3 * r / aK K = (3 / aK K) * r by ring, mul_pow]; ring
  have hcs := lintegral_le_sqrt_mul (volume.restrict S) (fun w => ‖H (w, y)‖ₑ)
  rw [Measure.restrict_apply_univ] at hcs
  have hM2 : ∫⁻ w in S, ‖H (w, y)‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) * C.M2 m s H y := by
    unfold Collar.M2
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_mul]
  have hA : (volume S) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (V₁ ^ (1 / 2 : ℝ) * r ^ ((n : ℝ) / 2)) := by
    calc (volume S) ^ (1 / 2 : ℝ) ≤ (ENNReal.ofReal (V₁ * r ^ n)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hvol (by norm_num)
      _ = ENNReal.ofReal ((V₁ * r ^ n) ^ (1 / 2 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)
      _ = _ := by
          congr 1
          rw [Real.mul_rpow hV₁0 (by positivity), ← Real.rpow_natCast r n,
            ← Real.rpow_mul hr0.le]
          ring_nf
  have hBr : (∫⁻ w in S, ‖H (w, y)‖ₑ ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal r * C.M2 m s H y ^ (1 / 2 : ℝ) := by
    rw [hM2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 2
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr0.le]
  have hT0 : ∫⁻ w in S, ‖H (w, y)‖ₑ ≤
      ENNReal.ofReal (V₁ ^ (1 / 2 : ℝ) * r ^ ((n : ℝ) / 2)) *
        (ENNReal.ofReal r * C.M2 m s H y ^ (1 / 2 : ℝ)) := by
    refine hcs.trans ?_
    rw [← hBr]
    gcongr
  -- the pairing
  have hcont : ContDiffOn ℝ 1 φ {w | ENNReal.ofReal r < C.ed w y ∧
      C.ed w y < ENNReal.ofReal (4 * r)} := by
    have hsub : {w | ENNReal.ofReal r < C.ed w y ∧ C.ed w y < ENNReal.ofReal (4 * r)} ⊆
        (C.Ω : Set (E n)) \ {x} := by
      intro w hw
      have h4 : ‖w - y‖ ≤ 4 * r / aK K := by
        have := hB3 w (4 * r) (by positivity) hw.2
        rw [le_div_iff₀ ha]; nlinarith
      exact ⟨(hu w h4).1, fun h => hne_of w h4 (by rw [Set.mem_singleton_iff] at h; exact h.symm)⟩
    have hsubΩ : {w | ENNReal.ofReal r < C.ed w y ∧ C.ed w y < ENNReal.ofReal (4 * r)} ⊆
        (C.Ω : Set (E n)) := hsub.trans Set.diff_subset
    exact ((hG2 x hxΩ).mono hsub).sub
      ((contDiffOn_const.mul (hv.1.mono hsubΩ)).div_const (v y))
  have hP : ‖∫ w, R₁ (w, y) * φ w‖ₑ ≤ ENNReal.ofReal Cc *
      ∫⁻ w in S, ‖H (w, y)‖ₑ * ENNReal.ofReal ((r ^ 2)⁻¹ * ‖φ w‖ + r⁻¹ * ‖fderiv ℝ φ w‖) :=
    hpair y hy φ hcont
  set C₂ : ℝ := C₁ * (3 / aK K + 1) with hC₂
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hpt : ∀ w ∈ S, ‖H (w, y)‖ₑ * ENNReal.ofReal ((r ^ 2)⁻¹ * ‖φ w‖ + r⁻¹ * ‖fderiv ℝ φ w‖) ≤
      ‖H (w, y)‖ₑ * ENNReal.ofReal (C₂ * r⁻¹ * z ^ (-(n : ℝ))) := by
    intro w hw
    gcongr
    have h1 := hmvt w (hSw w hw)
    have h2 := (hφd w ((hSw w hw).trans (by gcongr; norm_num))).2
    calc (r ^ 2)⁻¹ * ‖φ w‖ + r⁻¹ * ‖fderiv ℝ φ w‖ ≤
          (r ^ 2)⁻¹ * (C₁ * z ^ (-(n : ℝ)) * (3 * r / aK K)) + r⁻¹ * (C₁ * z ^ (-(n : ℝ))) := by
          gcongr
      _ = C₂ * r⁻¹ * z ^ (-(n : ℝ)) := by rw [hC₂]; field_simp
  have hI : ∫⁻ w in S, ‖H (w, y)‖ₑ *
      ENNReal.ofReal ((r ^ 2)⁻¹ * ‖φ w‖ + r⁻¹ * ‖fderiv ℝ φ w‖) ≤
      (∫⁻ w in S, ‖H (w, y)‖ₑ) * ENNReal.ofReal (C₂ * r⁻¹ * z ^ (-(n : ℝ))) := by
    refine (setLIntegral_mono' hSm hpt).trans (le_of_eq ?_)
    exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  -- assembly
  set M' : ℝ≥0∞ := C.M2 m s H y ^ (1 / 2 : ℝ) with hM'
  set Cc' : ℝ := max Cc 0 with hCc'
  have hCc'0 : 0 ≤ Cc' := le_max_right _ _
  set C₃ : ℝ := Cc' * C₂ * V₁ ^ (1 / 2 : ℝ) with hC₃
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  have hIbound : ‖∫ w, R₁ (w, y) * φ w‖ₑ ≤
      ENNReal.ofReal (C₃ * z ^ (-(n : ℝ))) * (ENNReal.ofReal (r ^ ((n : ℝ) / 2)) * M') := by
    have h1 : ‖∫ w, R₁ (w, y) * φ w‖ₑ ≤ ENNReal.ofReal Cc' *
        ((ENNReal.ofReal (V₁ ^ (1 / 2 : ℝ) * r ^ ((n : ℝ) / 2)) *
          (ENNReal.ofReal r * M')) * ENNReal.ofReal (C₂ * r⁻¹ * z ^ (-(n : ℝ)))) := by
      refine hP.trans ?_
      gcongr
      · exact le_max_left _ _
      · exact hI.trans (by gcongr)
    refine h1.trans (le_of_eq ?_)
    have hV' : 0 ≤ V₁ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hV₁0 _
    have hR : 0 ≤ r ^ ((n : ℝ) / 2) := Real.rpow_nonneg hr0.le _
    have e1 : ENNReal.ofReal (V₁ ^ (1 / 2 : ℝ) * r ^ ((n : ℝ) / 2)) =
        ENNReal.ofReal (V₁ ^ (1 / 2 : ℝ)) * ENNReal.ofReal (r ^ ((n : ℝ) / 2)) :=
      ENNReal.ofReal_mul hV'
    have e2 : ENNReal.ofReal Cc' * ENNReal.ofReal (V₁ ^ (1 / 2 : ℝ)) * ENNReal.ofReal r *
        ENNReal.ofReal (C₂ * r⁻¹ * z ^ (-(n : ℝ))) =
        ENNReal.ofReal (C₃ * z ^ (-(n : ℝ))) := by
      rw [← ENNReal.ofReal_mul hCc'0, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [hC₃]; field_simp
    calc ENNReal.ofReal Cc' * ((ENNReal.ofReal (V₁ ^ (1 / 2 : ℝ) * r ^ ((n : ℝ) / 2)) *
          (ENNReal.ofReal r * M')) * ENNReal.ofReal (C₂ * r⁻¹ * z ^ (-(n : ℝ))))
        = (ENNReal.ofReal Cc' * ENNReal.ofReal (V₁ ^ (1 / 2 : ℝ)) * ENNReal.ofReal r *
            ENNReal.ofReal (C₂ * r⁻¹ * z ^ (-(n : ℝ)))) *
          (ENNReal.ofReal (r ^ ((n : ℝ) / 2)) * M') := by rw [e1]; ring
      _ = _ := by rw [e2]
  have hGbound : ‖a y * G (x, y)‖ₑ ≤
      ‖a y‖ₑ * ENNReal.ofReal (CG * (4 * bK K n) ^ pN n * z ^ (-(n : ℝ))) := by
    rw [enorm_mul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hgreen y hy4).2.1
  have hCH1 : CG * (4 * bK K n) ^ pN n ≤ CHval K n CG Cv Cc := by
    dsimp only [CHval]
    exact le_max_of_le_right (le_max_left _ _)
  have hCH2 : C₃ ≤ CHval K n CG Cv Cc := by
    dsimp only [CHval]
    exact le_max_of_le_right (le_max_right _ _)
  rw [hrep y hy x hx1 hx2]
  calc ‖a y * G (x, y) + ∫ w, R₁ (w, y) * (G (x, w) - G (x, y) * v w / v y)‖ₑ
      ≤ ‖a y * G (x, y)‖ₑ + ‖∫ w, R₁ (w, y) * φ w‖ₑ := eNorm_add_le _ _
    _ ≤ ‖a y‖ₑ * ENNReal.ofReal (CG * (4 * bK K n) ^ pN n * z ^ (-(n : ℝ))) +
        ENNReal.ofReal (C₃ * z ^ (-(n : ℝ))) * (ENNReal.ofReal (r ^ ((n : ℝ) / 2)) * M') :=
        add_le_add hGbound hIbound
    _ ≤ ENNReal.ofReal (CHval K n CG Cv Cc * z ^ (-(n : ℝ))) * ‖a y‖ₑ +
        ENNReal.ofReal (CHval K n CG Cv Cc * z ^ (-(n : ℝ))) *
          (ENNReal.ofReal (r ^ ((n : ℝ) / 2)) * M') := by
        refine add_le_add ?_ ?_
        · rw [mul_comm]
          gcongr
        · gcongr
    _ = _ := by rw [← mul_add, add_comm]

end F2b


/-- **F2b** (intermediate annulus, TeX 1666–1700; reader correction 7): the bound (c) of
`TraceHyp`.  Inputs, all with constants uniform in `s` and the dilation:
* (one_value) `H(x,y) = a(y)G(x,y) + ∫ R₁(w,y)(G(x,w) - G(x,y)v(w)/v(y)) dw` for `z/2 < d < 3z`
  (Lemma `inner`, `K = G R₁`, and the moment `R₁ᵀv = a v`: E-nodes);
* `R₁(·,y)` is supported in `2r ≤ d(·,y) ≤ 3r` and is a first-order commutator: its pairing
  with a `C¹` function is bounded by `|H|` against `r^{-2}|φ| + r^{-1}|∂φ|` on the annulus
  (moving `[A₁, θ]` onto the test, TeX 1689–1691; E1);
* (Greenbounds) `|G| + |x-w||∂_w G| ≤ C_G |x-w|^{2α-n}` (B1);
* `v` is `C¹`, bounded with its derivative and bounded away from zero.
Conclusion `|H(x,y)| ≤ C_H z^{-n}(|a(y)| + r^{n/2} M(y))` on `z/2 < d < 3z`, `C_H` depending only
on `K, C_G, C_v, C_c`. -/
-- revised (enodes reading): `m₀` now precedes `CG Cv Cc` (it is geometric, `3r ≤ z/2`,
-- `3z < R`; for `n = 2` in case (iii) `CG` depends on the dilation, chosen after `m`), and
-- the hypothesis `0 < Cv` is added (for `Cv = 0` the statement is false: `v = 0` is allowed).
theorem intermediate_bound (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ (CG Cv Cc : ℝ), 0 < Cv → ∃ CH : ℝ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K →
      ∀ (H G R₁ : P n → ℂ) (v a : E n → ℂ),
      (∀ x ∈ C.Ω, ∀ w ∈ C.Ω, x ≠ w → DifferentiableAt ℝ (fun w' => G (x, w')) w ∧
        ‖G (x, w)‖ + ‖x - w‖ * ‖fderiv ℝ (fun w' => G (x, w')) w‖ ≤
          CG * ‖x - w‖ ^ (2 * alphaN n - n)) →
      (∀ x ∈ C.Ω, ContDiffOn ℝ 1 (fun w' => G (x, w')) ((C.Ω : Set (E n)) \ {x})) →
      (ContDiffOn ℝ 1 v C.Ω ∧ ∀ w ∈ C.Ω, Cv⁻¹ ≤ ‖v w‖ ∧ ‖v w‖ ≤ Cv ∧ ‖fderiv ℝ v w‖ ≤ Cv) →
      (∀ y ∈ C.Y, ∀ w, R₁ (w, y) ≠ 0 →
        ENNReal.ofReal (2 * C.r m s y) ≤ C.ed w y ∧ C.ed w y ≤ ENNReal.ofReal (3 * C.r m s y)) →
      (∀ y ∈ C.Y, ∀ φ : E n → ℂ,
        ContDiffOn ℝ 1 φ {w | ENNReal.ofReal (C.r m s y) < C.ed w y ∧
          C.ed w y < ENNReal.ofReal (4 * C.r m s y)} →
        ‖∫ w, R₁ (w, y) * φ w‖ₑ ≤ ENNReal.ofReal Cc *
          ∫⁻ w in {w | ENNReal.ofReal (2 * C.r m s y) < C.ed w y ∧
              C.ed w y < ENNReal.ofReal (3 * C.r m s y)},
            ‖H (w, y)‖ₑ * ENNReal.ofReal ((C.r m s y ^ 2)⁻¹ * ‖φ w‖ +
              (C.r m s y)⁻¹ * ‖fderiv ℝ φ w‖)) →
      (∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (C.z m s y / 2) < C.ed x y →
        C.ed x y < ENNReal.ofReal (3 * C.z m s y) →
        H (x, y) = a y * G (x, y) + ∫ w, R₁ (w, y) * (G (x, w) - G (x, y) * v w / v y)) →
      ∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (C.z m s y / 2) < C.ed x y →
        C.ed x y < ENNReal.ofReal (3 * C.z m s y) →
        ‖H (x, y)‖ₑ ≤ ENNReal.ofReal (CH * C.z m s y ^ (-(n : ℝ))) *
          (‖a y‖ₑ + ENNReal.ofReal (C.r m s y ^ ((n : ℝ) / 2)) * C.M2 m s H y ^ (1 / 2 : ℝ)) := by
  by_cases hK : 0 < K 0
  swap
  · refine ⟨0, fun CG Cv Cc hCv => ⟨1, fun m hm s hs C hC H G R₁ v a _ _ _ _ _ _ y hy => ?_⟩⟩
    exact absurd (Metric.pos_of_mem_ball (hC.2.2.2.2.2.1
      (C.Ωc_sub (by rw [C.Y_def] at hy; exact hy.1)))) hK
  obtain ⟨m₁, -, hscale⟩ := BG.scale_m0
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / (10 * F2b.zK K n))
  have hzK := F2b.zK_pos (n := n) hK (by omega)
  refine ⟨max m₁ j, fun CG Cv Cc hCv => ⟨F2b.CHval K n CG Cv Cc, fun m hm s hs C hC H G R₁ v a
    hG1 hG2 hv hsupp hpair hrep y hy x hx1 hx2 => ?_⟩⟩
  have hs0 := hs.1
  have hr0 : 0 < C.r m s y := BG.Collar_r_pos C hs0 y
  have hyψ : |C.ψ y| ≤ 3 * C.t₀ := by rw [C.Y_def] at hy; exact hy.2.2
  have ht : C.t y ≤ 1 / 16 := by
    unfold Collar.t
    linarith [(abs_le.mp hyψ).2, C.t₀_small]
  have hw := RadiusAux.wS_pos s (C.t y) hs0
  have hwW := BG.wS_le_W0 hs0 hs.2 ht
  have h := hscale m (le_trans (le_max_left _ _) hm) _ hw hwW
  rw [← BG.Collar_r_eq C hs0 y] at h
  change 10 * (m : ℝ) * C.z m s y ≤ _ at h
  have hjm : (j : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (lt_trans (by positivity) hj) hjm
  have hz0 : 0 ≤ C.z m s y := Real.rpow_nonneg hr0.le _
  have hzz : C.z m s y ≤ F2b.zK K n := by
    have h1 : 1 < 10 * F2b.zK K n * m := by
      have := (div_lt_iff₀ (by positivity : 0 < 10 * F2b.zK K n)).1 (hj.trans_le hjm)
      linarith
    have h2 : 10 * (m : ℝ) * C.z m s y ≤ 1 := h.trans (hwW.trans BG.W0_lt_one.le)
    nlinarith
  exact F2b.point_bound hn K hK CG Cv Cc hCv m s C hC H G R₁ v a hG1 hG2 hv hpair hrep hy hr0 hzz
    hx1 hx2

end LocalCalderon.Thm21.Geom
