module

public import Proof.LocalCalderon.LemCubicCoefficients
public import Proof.LocalCalderon.LemCubicTensors
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open scoped ContDiff

variable {n : ℕ}

private theorem cubic_cast_jet (f : E n → ℝ) (x : E n) {m : ℕ∞ω}
    (hf : ContDiffAt ℝ m f x) {q : ℕ} (hq : (q : ℕ∞ω) ≤ m) :
    cubicJetNorm x (fun y => (f y : ℂ)) q = cubicJetNorm x f q :=
  Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf hq

private theorem cubic_cast_jet_bound {f : E n → ℝ} {x : E n} {C : ℝ}
    (hf : CubicJetBound x f C) :
    CubicJetBound x (fun y => (f y : ℂ)) C := by
  refine ⟨Complex.ofRealLI.contDiff.contDiffAt.comp x hf.1, fun q hq => ?_⟩
  rw [cubic_cast_jet f x hf.1 (by exact_mod_cast hq)]
  exact hf.2 q hq

/-- A coefficient of the undifferentiated vector field in the conformal Killing operator. -/
def cubicLowerCoeff (g : E n → Matrix (Fin n) (Fin n) ℝ) (i j k : Fin n) (y : E n) : ℂ :=
  d1 (fun z => (g z i j : ℂ)) k y -
    (2 / n : ℂ) * ((1 / 2 : ℂ) * ∑ a, ∑ b,
      (((g y)⁻¹ a b : ℝ) : ℂ) * d1 (fun z => (g z b a : ℂ)) k y) * (g y i j : ℂ)

/-- The coefficients of the lower-order terms have uniformly bounded second jets. -/
theorem cubic_lower_jet_bound (K : ℕ → ℝ) (hK : 0 < K 0) :
    ∃ D B : ℝ, 0 ≤ D ∧ 0 ≤ B ∧
      ∀ (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n),
        g x ∈ cubicMetricFamily (K 0) (K 0)⁻¹ →
        (∀ i j, ContDiffAt ℝ 3 (fun y => g y i j) x) →
        (∀ i j, ∀ q ≤ 3, ‖iteratedFDeriv ℝ q (fun y => g y i j) x‖ ≤ K q) →
        (∀ i j, CubicJetBound x (fun y => (g y i j : ℂ)) D) ∧
        (∀ i j k, CubicJetBound x (cubicLowerCoeff g i j k) B) := by
  let D := max 1 (max (K 0) (max (K 1) (max (K 2) (K 3))))
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 ≤ D := by linarith
  have hDK (q : ℕ) (hq : q ≤ 3) : K q ≤ D := by
    interval_cases q <;> dsimp [D] <;> grind [le_max_left, le_max_right]
  obtain ⟨I, hI, hInv⟩ := cubic_inverse_jet_bound (n := n) (K 0) (K 0)⁻¹ D (inv_pos.mpr hK) hD
  let W := (n : ℝ) * ((n : ℝ) * (4 * I * D))
  let B := D + 4 * (4 * ‖-(2 / n : ℂ)‖ * (4 * ‖(1 / 2 : ℂ)‖ * W)) * D
  refine ⟨D, B, hD0, by positivity, ?_⟩
  intro g x hx hg hgb
  have hReal (i j : Fin n) : CubicJetBound x (fun y => g y i j) D := by
    refine ⟨(hg i j).of_le (by norm_num), fun q hq => ?_⟩
    exact (hgb i j q (by omega)).trans (hDK q (by omega))
  have hG i j := cubic_cast_jet_bound (hReal i j)
  have hGI (i j : Fin n) := cubic_cast_jet_bound (hInv g x hx hReal i j)
  have hGc (i j : Fin n) : ContDiffAt ℝ 3 (fun y => (g y i j : ℂ)) x :=
    Complex.ofRealLI.contDiff.contDiffAt.comp x (hg i j)
  have hDG (i j k : Fin n) : CubicJetBound x (d1 (fun y => (g y i j : ℂ)) k) D := by
    refine ⟨cubic_d1_contDiffAt (q := 2) (hGc i j) k, fun q hq => ?_⟩
    have hn : ((q + 1 : ℕ) : ℕ∞ω) ≤ 3 := by exact_mod_cast (show q + 1 ≤ 3 by omega)
    refine (cubic_d1_jet_le ((hGc i j).of_le (by simpa using hn)) k).trans ?_
    rw [cubic_cast_jet _ _ (hg i j) hn]
    exact (hgb i j (q + 1) (by omega)).trans (hDK (q + 1) (by omega))
  refine ⟨hG, fun i j k => ?_⟩
  have hsum : CubicJetBound x (fun y => ∑ a, ∑ b,
      (((g y)⁻¹ a b : ℝ) : ℂ) * d1 (fun z => (g z b a : ℂ)) k y) W := by
    simpa [W, nsmul_eq_mul] using
      CubicJetBound.sum Finset.univ _ (fun _ : Fin n => ∑ _ : Fin n, 4 * I * D)
        (fun a _ => CubicJetBound.sum Finset.univ _ (fun _ : Fin n => 4 * I * D)
          (fun b _ => (hGI a b).mul (hDG b a k)))
  have hb := (hDG i j k).add
    (((CubicJetBound.const (x := x) (-(2 / n : ℂ))).mul
      ((CubicJetBound.const (x := x) (1 / 2 : ℂ)).mul hsum)).mul (hG i j))
  convert hb using 1
  funext y
  simp [cubicLowerCoeff, sub_eq_add_neg]

private theorem cubic_jet_add {f g : E n → ℂ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    cubicJetNorm x (fun y => f y + g y) 2 ≤ cubicJetNorm x f 2 + cubicJetNorm x g 2 := by
  unfold cubicJetNorm
  rw [fun_iteratedFDeriv_add_apply hf hg]
  exact norm_add_le _ _

private theorem cubic_jet_sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℂ} {x : E n}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x) :
    cubicJetNorm x (fun y => ∑ j ∈ s, f j y) 2 ≤ ∑ j ∈ s, cubicJetNorm x (f j) 2 := by
  unfold cubicJetNorm
  rw [iteratedFDeriv_fun_sum_apply hf]
  exact norm_sum_le _ _

private theorem cubic_jet_eval {q : ℕ} (F : E n [×q]→L[ℝ] ℂ) (a : Fin q → Fin n) :
    ‖F (axis ∘ a)‖ ≤ ‖F‖ := by
  simpa [Function.comp_def, cubic_norm_axis] using F.le_opNorm (axis ∘ a)

private theorem cubic_jet_eval₂ (F : E n [×2]→L[ℝ] ℂ) (a b : Fin n) :
    ‖F ![axis a, axis b]‖ ≤ ‖F‖ := by
  have he : (axis ∘ ![a,b]) = (![axis a, axis b] : Fin 2 → E n) := by
    funext j
    fin_cases j <;> rfl
  simpa only [he] using cubic_jet_eval F ![a,b]

private theorem cubic_frozen_product {f u : E n → ℂ} {x : E n} (i : Fin n) (D J : ℝ)
    (hf : CubicJetBound x f D) (hu : ContDiffAt ℝ 3 u x)
    (hJ : ∀ q ≤ 2, cubicJetNorm x u q ≤ J) :
    cubicJetNorm x (fun y => (f y - f x) * d1 u i y) 2 ≤ 3 * D * J := by
  have hsub := hf.1.sub (contDiffAt_const (c := f x))
  have hd := cubic_d1_contDiffAt (q := 2) hu i
  have hp := CubicJetBound.productNorm hsub hd (q := 2) le_rfl
  have hsubJet (q : ℕ) (hq : 1 ≤ q) :
      cubicJetNorm x (fun y => f y - f x) q = cubicJetNorm x f q := by
    unfold cubicJetNorm
    rw [iteratedFDeriv_sub_const_apply hq (f x)]
  have hz : cubicJetNorm x (fun y => f y - f x) 0 = 0 := by simp [cubicJetNorm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hz, mul_zero, zero_mul, zero_add] at hp
  norm_num [Nat.choose] at hp
  change cubicJetNorm x (fun y => (f y - f x) * d1 u i y) 2 ≤
    2 * cubicJetNorm x (fun y => f y - f x) 1 * cubicJetNorm x (d1 u i) 1 +
      cubicJetNorm x (fun y => f y - f x) 2 * cubicJetNorm x (d1 u i) 0 at hp
  rw [hsubJet 1 le_rfl, hsubJet 2 (by omega)] at hp
  have hd₀ := (cubic_d1_jet_le (q := 0) (hu.of_le (by norm_num)) i).trans (hJ 1 (by omega))
  have hd₁ := (cubic_d1_jet_le (q := 1) (hu.of_le (by norm_num)) i).trans (hJ 2 (by omega))
  refine hp.trans ?_
  have ha : 2 * cubicJetNorm x f 1 * cubicJetNorm x (d1 u i) 1 ≤ 2 * D * J := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 1 (by omega)) (by norm_num))
      hd₁ (norm_nonneg _) (by have := hf.nonneg; positivity)
  have hb : cubicJetNorm x f 2 * cubicJetNorm x (d1 u i) 0 ≤ D * J :=
    mul_le_mul (hf.2 2 le_rfl) hd₀ (norm_nonneg _) hf.nonneg
  linarith

/-- The unfrozen second jet differs from the frozen principal symbol by a uniform
multiple of the norm of the second jet of the vector field. -/
theorem cubic_remainder_estimate
    (D B : ℝ) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (Z : Fin n → E n → ℂ) (x : E n)
    (hZ : ∀ k, ContDiffAt ℝ 3 (Z k) x)
    (hG : ∀ i j, CubicJetBound x (fun y => (g y i j : ℂ)) D)
    (hL : ∀ i j k, CubicJetBound x (cubicLowerCoeff g i j k) B) :
    ‖cubicPrincipal (fun i j => (g x i j : ℂ)) (cubicJetTensor Z x hZ)‖ ≤
      (∑ i, ∑ j, cubicJetNorm x (confKilling g Z i j) 2) +
      ((n : ℝ) * (6 * D + 3 * (4 * ‖-(2 / n : ℂ)‖ * D) + 4 * B)) *
        (∑ k, ∑ q ∈ Finset.range 3, cubicJetNorm x (Z k) q) := by
  let J := ∑ k, ∑ q ∈ Finset.range 3, cubicJetNorm x (Z k) q
  let H := 6 * D + 3 * (4 * ‖-(2 / n : ℂ)‖ * D) + 4 * B
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hZj (k : Fin n) (q : ℕ) (hq : q ≤ 2) : cubicJetNorm x (Z k) q ≤ J := by
    exact (Finset.single_le_sum (f := fun r => cubicJetNorm x (Z k) r) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega : q < 3))).trans
      (Finset.single_le_sum (f := fun k => ∑ q ∈ Finset.range 3, cubicJetNorm x (Z k) q)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ k))
  have hP (i j : Fin n) : CubicJetBound x (fun y => -(2 / n : ℂ) * (g y i j : ℂ))
      (4 * ‖-(2 / n : ℂ)‖ * D) :=
    (CubicJetBound.const (-(2 / n : ℂ))).mul (hG i j)
  have hdz (k i : Fin n) := cubic_d1_contDiffAt (q := 2) (hZ k) i
  let Zb (k : Fin n) : CubicJetBound x (Z k) J := ⟨(hZ k).of_le (by norm_num), hZj k⟩
  let T := cubicJetTensor Z x hZ
  let P := cubicPrincipal (fun i j => (g x i j : ℂ)) T
  change ‖P‖ ≤ _ + ((n : ℝ) * H) * J
  have hRhs : 0 ≤ (∑ i, ∑ j, cubicJetNorm x (confKilling g Z i j) 2) +
      ((n : ℝ) * H) * J := by unfold H cubicJetNorm; positivity
  apply (pi_norm_le_iff_of_nonneg hRhs).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg hRhs).mpr
  intro b
  apply (pi_norm_le_iff_of_nonneg hRhs).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hRhs).mpr
  intro j
  let F (k : Fin n) (y : E n) :=
    (g x k j : ℂ) * d1 (Z k) i y + (g x i k : ℂ) * d1 (Z k) j y +
      (-(2 / n : ℂ) * (g x i j : ℂ)) * d1 (Z k) k y
  let R₁ (k : Fin n) (y : E n) := ((g y k j : ℂ) - (g x k j : ℂ)) * d1 (Z k) i y
  let R₂ (k : Fin n) (y : E n) := ((g y i k : ℂ) - (g x i k : ℂ)) * d1 (Z k) j y
  let R₃ (k : Fin n) (y : E n) :=
    (-(2 / n : ℂ) * (g y i j : ℂ) - (-(2 / n : ℂ) * (g x i j : ℂ))) * d1 (Z k) k y
  let R₄ (k : Fin n) (y : E n) := cubicLowerCoeff g i j k y * Z k y
  let R (k : Fin n) (y : E n) := R₁ k y + R₂ k y + R₃ k y + R₄ k y
  have hF (k : Fin n) : ContDiffAt ℝ 2 (F k) x :=
    ((contDiffAt_const.mul (hdz k i)).add (contDiffAt_const.mul (hdz k j))).add
      (contDiffAt_const.mul (hdz k k))
  have hr₁ (k : Fin n) : ContDiffAt ℝ 2 (R₁ k) x :=
    ((hG k j).1.sub contDiffAt_const).mul (hdz k i)
  have hr₂ (k : Fin n) : ContDiffAt ℝ 2 (R₂ k) x :=
    ((hG i k).1.sub contDiffAt_const).mul (hdz k j)
  have hr₃ (k : Fin n) : ContDiffAt ℝ 2 (R₃ k) x :=
    ((hP i j).1.sub contDiffAt_const).mul (hdz k k)
  have hr₄ (k : Fin n) := (hL i j k).mul (Zb k)
  have hR (k : Fin n) : ContDiffAt ℝ 2 (R k) x :=
    (((hr₁ k).add (hr₂ k)).add (hr₃ k)).add (hr₄ k).1
  have hbR (k : Fin n) : cubicJetNorm x (R k) 2 ≤ H * J := by
    have e₁ := cubic_frozen_product i D J (hG k j) (hZ k) (hZj k)
    have e₂ := cubic_frozen_product j D J (hG i k) (hZ k) (hZj k)
    have e₃ := cubic_frozen_product k _ J (hP i j) (hZ k) (hZj k)
    have e₄ := (hr₄ k).2 2 le_rfl
    have e := cubic_jet_add (((hr₁ k).add (hr₂ k)).add (hr₃ k)) (hr₄ k).1
    have e' := cubic_jet_add ((hr₁ k).add (hr₂ k)) (hr₃ k)
    have e'' := cubic_jet_add (hr₁ k) (hr₂ k)
    change cubicJetNorm x (R₁ k) 2 ≤ _ at e₁
    change cubicJetNorm x (R₂ k) 2 ≤ _ at e₂
    change cubicJetNorm x (R₃ k) 2 ≤ _ at e₃
    change cubicJetNorm x (R₄ k) 2 ≤ _ at e₄
    change cubicJetNorm x (R k) 2 ≤ _ at e
    unfold H
    linarith
  have hconf : confKilling g Z i j = fun y => (∑ k, F k y) + ∑ k, R k y := by
    funext y
    let t (k : Fin n) := ∑ a, ∑ b, (((g y)⁻¹ a b : ℝ) : ℂ) *
      d1 (fun z => (g z b a : ℂ)) k y
    simp only [F, R, R₁, R₂, R₃, R₄, cubicLowerCoeff, confKilling]
    change (∑ k, Z k y * d1 (fun z => (g z i j : ℂ)) k y) + _ + _ -
      (2 / n : ℂ) * ((∑ k, d1 (Z k) k y) + (1 / 2 : ℂ) * ∑ k, Z k y * t k) *
        (g y i j : ℂ) = (∑ k, F k y) +
          ∑ k, (R₁ k y + R₂ k y + R₃ k y +
            (d1 (fun z => (g z i j : ℂ)) k y -
              (2 / n : ℂ) * ((1 / 2 : ℂ) * t k) * (g y i j : ℂ)) * Z k y)
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only [F, R₁, R₂, R₃]
    ring
  let v : Fin 2 → E n := ![axis a, axis b]
  have constMul (c : ℂ) (f : E n → ℂ) (hf : ContDiffAt ℝ 2 f x) :
      iteratedFDeriv ℝ 2 (fun y => c * f y) x v = c * iteratedFDeriv ℝ 2 f x v := by
    let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
    exact congrArg (fun M : E n [×2]→L[ℝ] ℂ => M v)
      (L.iteratedFDeriv_comp_left hf le_rfl)
  have hsymb : iteratedFDeriv ℝ 2 (fun y => ∑ k, F k y) x v = P a b i j := by
    rw [iteratedFDeriv_fun_sum_apply (fun k _ => hF k)]
    simp only [sum_apply, F, fun_iteratedFDeriv_add_apply
      ((contDiffAt_const.mul (hdz _ i)).add (contDiffAt_const.mul (hdz _ j)))
      (contDiffAt_const.mul (hdz _ _)),
      fun_iteratedFDeriv_add_apply (contDiffAt_const.mul (hdz _ i)) (contDiffAt_const.mul (hdz _ j)),
      add_apply, constMul _ _ (hdz _ _)]
    dsimp only [v]
    simp only [cubic_jet_apply_d1 _ _ (hZ _), Finset.sum_add_distrib]
    change _ = (∑ k, (g x k j : ℂ) * (T.val k i a b)) +
      (∑ k, (g x i k : ℂ) * T.val k j a b) -
      (2 / n : ℂ) * (∑ k, T.val k k a b) * (g x i j : ℂ)
    simp only [T, cubicJetTensor, ← Finset.mul_sum]
    ring
  have hFsum : ContDiffAt ℝ 2 (fun y => ∑ k, F k y) x := ContDiffAt.sum fun k _ => hF k
  have hRsum : ContDiffAt ℝ 2 (fun y => ∑ k, R k y) x := ContDiffAt.sum fun k _ => hR k
  have he : P a b i j = iteratedFDeriv ℝ 2 (confKilling g Z i j) x v -
      iteratedFDeriv ℝ 2 (fun y => ∑ k, R k y) x v := by
    rw [hconf, fun_iteratedFDeriv_add_apply hFsum hRsum,
      add_apply, hsymb, add_sub_cancel_right]
  have hboundR : cubicJetNorm x (fun y => ∑ k, R k y) 2 ≤ (n : ℝ) * H * J := by
    refine (cubic_jet_sum Finset.univ (fun k _ => hR k)).trans
      ((Finset.sum_le_sum fun k _ => hbR k).trans ?_)
    simp [nsmul_eq_mul, mul_assoc]
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (cubic_jet_eval₂ _ a b).trans ?_
    exact (Finset.single_le_sum (f := fun j => cubicJetNorm x (confKilling g Z i j) 2)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, cubicJetNorm x (confKilling g Z i j) 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  · exact (cubic_jet_eval₂ _ a b).trans hboundR

end LocalCalderon.Thm21.Geom
