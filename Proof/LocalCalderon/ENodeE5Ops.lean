module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE3Beta
import Mathlib

/-! # E5: pointwise bounds for `app`, `appT`, `B` and linearity of `B` on smooth inputs -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem e5_norm_axis' (i : Fin n) : ‖(axis i : E n)‖ = 1 := by
  simp [axis]

/-- Leibniz bound for a product of two functions that are `C^N` on an open set. -/
theorem e5_leib {U : Set (E n)} (hU : IsOpen U) {f g : E n → ℂ} {N : ℕ}
    (hf : ContDiffOn ℝ N f U) (hg : ContDiffOn ℝ N g U) {x : E n} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ N (fun y => f y * g y) x‖ ≤ ∑ i ∈ Finset.range (N + 1),
      (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (N - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hU.uniqueDiffOn hx (n := N) le_rfl
  rw [iteratedFDerivWithin_of_isOpen N hU hx] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen (N - i) hU hx]

/-- Second-order Leibniz bound, written out. -/
theorem e5_leib2 {U : Set (E n)} (hU : IsOpen U) {f g : E n → ℂ}
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) {x : E n} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ 2 (fun y => f y * g y) x‖ ≤
      ‖f x‖ * ‖iteratedFDeriv ℝ 2 g x‖ + 2 * (‖fderiv ℝ f x‖ * ‖fderiv ℝ g x‖) +
        ‖iteratedFDeriv ℝ 2 f x‖ * ‖g x‖ := by
  have h := e5_leib hU (N := 2) (by exact_mod_cast hf) (by exact_mod_cast hg) hx
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, one_mul, Nat.reduceSub, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
    Nat.sub_zero] at h
  linarith

theorem e5_leib1 {U : Set (E n)} (hU : IsOpen U) {f g : E n → ℂ}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiffOn ℝ 1 g U) {x : E n} (hx : x ∈ U) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤ ‖f x‖ * ‖fderiv ℝ g x‖ + ‖fderiv ℝ f x‖ * ‖g x‖ := by
  have h := e5_leib hU (N := 1) (by exact_mod_cast hf) (by exact_mod_cast hg) hx
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.reduceSub,
    norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, Nat.sub_zero] at h
  exact h

theorem e5_norm_fderiv2 (u : E n → ℂ) (x : E n) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ = ‖iteratedFDeriv ℝ 2 u x‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

theorem e5_d1_le (u : E n → ℂ) (i : Fin n) (x : E n) : ‖d1 u i x‖ ≤ ‖fderiv ℝ u x‖ := by
  unfold d1
  have := (fderiv ℝ u x).le_opNorm (axis i)
  rwa [e5_norm_axis', mul_one] at this

theorem e5_d2_eq {u : E n → ℂ} {x : E n} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (i k : Fin n) :
    d2 u i k x = fderiv ℝ (fderiv ℝ u) x (axis i) (axis k) := by
  unfold d2
  rw [fderiv_clm_apply hu (differentiableAt_const _)]
  simp

theorem e5_d2_le {u : E n → ℂ} {x : E n} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (i k : Fin n) :
    ‖d2 u i k x‖ ≤ ‖iteratedFDeriv ℝ 2 u x‖ := by
  rw [e5_d2_eq hu, ← e5_norm_fderiv2]
  have h1 := (fderiv ℝ (fderiv ℝ u) x (axis i)).le_opNorm (axis k)
  have h2 := (fderiv ℝ (fderiv ℝ u) x).le_opNorm (axis i)
  rw [e5_norm_axis', mul_one] at h1 h2
  exact h1.trans h2

theorem e5_diff_fderiv {u : E n → ℂ} {x : E n} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (fderiv ℝ u) x :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- Size of `S·u` for an operator with coefficients bounded by `K` at `x`. -/
theorem e5_app_le (L : Op n) (u : E n → ℂ) {x : E n} {K : ℝ}
    (ha : ∀ i k, ‖L.a x i k‖ ≤ K) (hb : ∀ i, ‖L.b x i‖ ≤ K) (hc : ‖L.c x‖ ≤ K) :
    ‖L.app u x‖ ≤ ((n : ℝ) ^ 2 + n + 1) * K *
      (‖u x‖ + ‖fderiv ℝ u x‖ + ‖iteratedFDeriv ℝ 2 u x‖) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hc
  set S := ‖u x‖ + ‖fderiv ℝ u x‖ + ‖iteratedFDeriv ℝ 2 u x‖
  have hS0 : 0 ≤ ‖u x‖ := norm_nonneg _
  have hS1 : 0 ≤ ‖fderiv ℝ u x‖ := norm_nonneg _
  have hS2 : 0 ≤ ‖iteratedFDeriv ℝ 2 u x‖ := norm_nonneg _
  have e2 : ∀ i k, ‖fderiv ℝ (fderiv ℝ u) x (axis i) (axis k)‖ ≤ S := by
    intro i k
    have h1 := (fderiv ℝ (fderiv ℝ u) x (axis i)).le_opNorm (axis k)
    have h2 := (fderiv ℝ (fderiv ℝ u) x).le_opNorm (axis i)
    rw [e5_norm_axis', mul_one] at h1 h2
    rw [e5_norm_fderiv2] at h2
    linarith
  have e1 : ∀ i, ‖fderiv ℝ u x (axis i)‖ ≤ S := by
    intro i
    have h1 := (fderiv ℝ u x).le_opNorm (axis i)
    rw [e5_norm_axis', mul_one] at h1
    linarith
  unfold Op.app Op.jet
  calc ‖-(∑ i, ∑ k, L.a x i k * fderiv ℝ (fderiv ℝ u) x (axis i) (axis k)) +
        ∑ i, L.b x i * fderiv ℝ u x (axis i) + L.c x * u x‖
      ≤ ∑ i, ∑ k, ‖L.a x i k * fderiv ℝ (fderiv ℝ u) x (axis i) (axis k)‖ +
        ∑ i, ‖L.b x i * fderiv ℝ u x (axis i)‖ + ‖L.c x * u x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ (norm_sum_le _ _))) le_rfl)
        rw [norm_neg]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin n, ∑ _k : Fin n, K * S + ∑ _i : Fin n, K * S + K * S := by
        gcongr with i _ k
        · rw [norm_mul]; exact mul_le_mul (ha i k) (e2 i k) (norm_nonneg _) hK
        · rw [norm_mul]; exact mul_le_mul (hb i) (e1 i) (norm_nonneg _) hK
        · rw [norm_mul]; exact mul_le_mul hc (by linarith) (norm_nonneg _) hK
    _ = ((n : ℝ) ^ 2 + n + 1) * K * S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Size of `Aᵀφ` at a point where the coefficients and their derivatives are bounded. -/
theorem e5_appT_le (L : Op n) {U : Set (E n)} (hU : IsOpen U)
    (haS : ∀ i k, ContDiffOn ℝ 2 (fun z => L.a z i k) U)
    (hbS : ∀ i, ContDiffOn ℝ 1 (fun z => L.b z i) U) {v : E n → ℂ} (hv : ContDiff ℝ 2 v)
    {x : E n} (hx : x ∈ U) {K : ℝ}
    (ha : ∀ i k, ‖L.a x i k‖ ≤ K ∧ ‖fderiv ℝ (fun z => L.a z i k) x‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 2 (fun z => L.a z i k) x‖ ≤ K)
    (hb : ∀ i, ‖L.b x i‖ ≤ K ∧ ‖fderiv ℝ (fun z => L.b z i) x‖ ≤ K) (hc : ‖L.c x‖ ≤ K) :
    ‖L.appT v x‖ ≤ (2 * (n : ℝ) ^ 2 + n + 1) * K *
      (‖v x‖ + ‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hc
  set S := ‖v x‖ + ‖fderiv ℝ v x‖ + ‖iteratedFDeriv ℝ 2 v x‖
  have hS0 : 0 ≤ ‖v x‖ := norm_nonneg _
  have hS1 : 0 ≤ ‖fderiv ℝ v x‖ := norm_nonneg _
  have hS2 : 0 ≤ ‖iteratedFDeriv ℝ 2 v x‖ := norm_nonneg _
  have hUn : U ∈ 𝓝 x := hU.mem_nhds hx
  have e2 : ∀ i k, ‖d2 (fun z => L.a z i k * v z) i k x‖ ≤ K * (2 * S) := by
    intro i k
    have hca : ContDiffAt ℝ 2 (fun z => L.a z i k * v z) x :=
      ((haS i k).contDiffAt hUn).mul hv.contDiffAt
    refine (e5_d2_le (e5_diff_fderiv hca) i k).trans ?_
    refine (e5_leib2 hU (haS i k) hv.contDiffOn hx).trans ?_
    obtain ⟨h0, h1, h2⟩ := ha i k
    calc ‖L.a x i k‖ * ‖iteratedFDeriv ℝ 2 v x‖ +
          2 * (‖fderiv ℝ (fun z => L.a z i k) x‖ * ‖fderiv ℝ v x‖) +
          ‖iteratedFDeriv ℝ 2 (fun z => L.a z i k) x‖ * ‖v x‖
        ≤ K * ‖iteratedFDeriv ℝ 2 v x‖ + 2 * (K * ‖fderiv ℝ v x‖) + K * ‖v x‖ := by gcongr
      _ ≤ K * (2 * S) := by nlinarith
  have e1 : ∀ i, ‖d1 (fun z => L.b z i * v z) i x‖ ≤ K * S := by
    intro i
    refine (e5_d1_le _ i x).trans ?_
    refine (e5_leib1 hU (hbS i) (hv.of_le (by norm_num)).contDiffOn hx).trans ?_
    obtain ⟨h0, h1⟩ := hb i
    calc ‖L.b x i‖ * ‖fderiv ℝ v x‖ + ‖fderiv ℝ (fun z => L.b z i) x‖ * ‖v x‖
        ≤ K * ‖fderiv ℝ v x‖ + K * ‖v x‖ := by gcongr
      _ ≤ K * S := by nlinarith
  unfold Op.appT
  calc ‖-(∑ i, ∑ k, d2 (fun z => L.a z i k * v z) i k x) -
        ∑ i, d1 (fun z => L.b z i * v z) i x + L.c x * v x‖
      ≤ ∑ i, ∑ k, ‖d2 (fun z => L.a z i k * v z) i k x‖ +
        ∑ i, ‖d1 (fun z => L.b z i * v z) i x‖ + ‖L.c x * v x‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add ?_ (norm_sum_le _ _))) le_rfl)
        rw [norm_neg]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin n, ∑ _k : Fin n, K * (2 * S) + ∑ _i : Fin n, K * S + K * S := by
        gcongr with i _ k
        · exact e2 i k
        · exact e1 i
        · rw [norm_mul]; exact mul_le_mul hc (by linarith) (norm_nonneg _) hK
    _ = (2 * (n : ℝ) ^ 2 + n + 1) * K * S := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Size of `B f` for smooth `f`. -/
theorem e5_B_le (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ}
    {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) (y : E n) :
    ‖S.B f y‖ ≤ e3cn c2 c1 c0 y * (‖f y‖ + ‖fderiv ℝ f y‖ + ‖iteratedFDeriv ℝ 2 f y‖) := by
  rw [hB.1 f hf y]
  set T := ‖f y‖ + ‖fderiv ℝ f y‖ + ‖iteratedFDeriv ℝ 2 f y‖
  have hT0 : 0 ≤ ‖f y‖ := norm_nonneg _
  have hT1 : 0 ≤ ‖fderiv ℝ f y‖ := norm_nonneg _
  have hT2 : 0 ≤ ‖iteratedFDeriv ℝ 2 f y‖ := norm_nonneg _
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    e5_diff_fderiv (hf.contDiffAt.of_le (by norm_num))
  have e2 : ∀ i k, ‖d2 f i k y‖ ≤ T := fun i k => (e5_d2_le hd i k).trans (by linarith)
  have e1 : ∀ i, ‖d1 f i y‖ ≤ T := fun i => (e5_d1_le f i y).trans (by linarith)
  unfold e3cn
  calc ‖-(∑ i, ∑ k, c2 y i k * d2 f i k y) + ∑ i, c1 y i * d1 f i y + c0 y * f y‖
      ≤ ∑ i, ∑ k, ‖c2 y i k * d2 f i k y‖ + ∑ i, ‖c1 y i * d1 f i y‖ + ‖c0 y * f y‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ?_ (norm_sum_le _ _))) le_rfl)
        rw [norm_neg]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ k, ‖c2 y i k‖ * T + ∑ i, ‖c1 y i‖ * T + ‖c0 y‖ * T := by
        gcongr with i _ k
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (e2 i k) (norm_nonneg _)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (e1 i) (norm_nonneg _)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ = _ := by simp only [← Finset.sum_mul]; ring

theorem e5_d1_lin {f : E n → ℂ} {q : ℕ} {g : Fin q → E n → ℂ} {c : Fin q → ℂ} {x : E n}
    (hf : DifferentiableAt ℝ f x) (hg : ∀ k, DifferentiableAt ℝ (g k) x) (i : Fin n) :
    d1 (fun y => f y - ∑ k, c k * g k y) i x = d1 f i x - ∑ k, c k * d1 (g k) i x := by
  unfold d1
  have h : HasFDerivAt (fun y => f y - ∑ k, c k * g k y)
      (fderiv ℝ f x - ∑ k, c k • fderiv ℝ (g k) x) x :=
    hf.hasFDerivAt.sub (HasFDerivAt.fun_sum fun k _ => (hg k).hasFDerivAt.const_mul (c k))
  rw [h.fderiv]
  simp

theorem e5_d2_lin {f : E n → ℂ} {q : ℕ} {g : Fin q → E n → ℂ} {c : Fin q → ℂ} {x : E n}
    (hf : ContDiffAt ℝ 2 f x) (hg : ∀ k, ContDiffAt ℝ 2 (g k) x) (i j : Fin n) :
    d2 (fun y => f y - ∑ k, c k * g k y) i j x = d2 f i j x - ∑ k, c k * d2 (g k) i j x := by
  unfold d2
  have hev : (fun z => fderiv ℝ (fun y => f y - ∑ k, c k * g k y) z (axis j)) =ᶠ[𝓝 x]
      fun z => fderiv ℝ f z (axis j) - ∑ k, c k * fderiv ℝ (g k) z (axis j) := by
    have hall : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f z ∧ ∀ k, ContDiffAt ℝ 2 (g k) z := by
      refine (hf.eventually (by simp)).and ?_
      exact eventually_all.2 fun k => (hg k).eventually (by simp)
    filter_upwards [hall] with z hz
    have h : HasFDerivAt (fun y => f y - ∑ k, c k * g k y)
        (fderiv ℝ f z - ∑ k, c k • fderiv ℝ (g k) z) z :=
      (hz.1.differentiableAt (by norm_num)).hasFDerivAt.sub (HasFDerivAt.fun_sum fun k _ =>
        ((hz.2 k).differentiableAt (by norm_num)).hasFDerivAt.const_mul (c k))
    rw [h.fderiv]
    simp
  have hdf : ∀ (u : E n → ℂ), ContDiffAt ℝ 2 u x →
      DifferentiableAt ℝ (fun z => fderiv ℝ u z (axis j)) x := fun u hu =>
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [hev.fderiv_eq]
  have h : HasFDerivAt (fun z => fderiv ℝ f z (axis j) - ∑ k, c k * fderiv ℝ (g k) z (axis j))
      (fderiv ℝ (fun z => fderiv ℝ f z (axis j)) x -
        ∑ k, c k • fderiv ℝ (fun z => fderiv ℝ (g k) z (axis j)) x) x :=
    (hdf f hf).hasFDerivAt.sub (HasFDerivAt.fun_sum fun k _ =>
      (hdf (g k) (hg k)).hasFDerivAt.const_mul (c k))
  rw [h.fderiv]
  simp

/-- `B` is linear on smooth inputs. -/
theorem e5_B_lin (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ}
    {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) {q : ℕ}
    {g : Fin q → E n → ℂ} (hg : ∀ k, ContDiff ℝ ∞ (g k)) (c : Fin q → ℂ) (y : E n) :
    S.B (fun y => f y - ∑ k, c k * g k y) y = S.B f y - ∑ k, c k * S.B (g k) y := by
  have hsm : ContDiff ℝ ∞ (fun y => f y - ∑ k, c k * g k y) :=
    hf.sub (ContDiff.sum fun k _ => contDiff_const.mul (hg k))
  have hf2 : ContDiffAt ℝ 2 f y := hf.contDiffAt.of_le (by norm_num)
  have hg2 : ∀ k, ContDiffAt ℝ 2 (g k) y := fun k => (hg k).contDiffAt.of_le (by norm_num)
  rw [hB.1 _ hsm, hB.1 f hf]
  simp_rw [hB.1 _ (hg _)]
  simp_rw [e5_d2_lin hf2 hg2, e5_d1_lin (hf2.differentiableAt (by norm_num))
    (fun k => (hg2 k).differentiableAt (by norm_num))]
  have h1 : ∑ k, c k * (∑ i, ∑ j, c2 y i j * d2 (g k) i j y) =
      ∑ i, ∑ j, c2 y i j * ∑ k, c k * d2 (g k) i j y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k, c k * (∑ i, c1 y i * d1 (g k) i y) = ∑ i, c1 y i * ∑ k, c k * d1 (g k) i y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : ∑ k, c k * (c0 y * g k y) = c0 y * ∑ k, c k * g k y := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have key : ∑ k, c k * (-(∑ i, ∑ j, c2 y i j * d2 (g k) i j y) +
      ∑ i, c1 y i * d1 (g k) i y + c0 y * g k y) =
      -(∑ i, ∑ j, c2 y i j * ∑ k, c k * d2 (g k) i j y) + ∑ i, c1 y i * ∑ k, c k * d1 (g k) i y +
        c0 y * ∑ k, c k * g k y := by
    rw [← h1, ← h2, ← h3]
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [key]
  ring

end LocalCalderon.Thm21.Geom.E5
