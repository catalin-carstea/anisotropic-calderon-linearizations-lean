module

public import Proof.LocalCalderon.ENodeDefs
import Mathlib

/-! # E7: pointwise jet norms

`jn k f x = ∑_{a ≤ k} ‖Dᵃ f(x)‖` and its calculus (sums, products, coordinate derivatives,
real and imaginary parts), plus the pointwise inversion of `X + E X = ΔU` used for the vector
fields `X, Y'` of case (i). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff

variable {n : ℕ}

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `k`-jet norm `∑_{a ≤ k} ‖Dᵃ f(x)‖`. -/
def jn (k : ℕ) (f : E n → F) (x : E n) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ a f x‖

theorem jn_nonneg (k : ℕ) (f : E n → F) (x : E n) : 0 ≤ jn k f x :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_le_jn {k a : ℕ} (h : a ≤ k) (f : E n → F) (x : E n) :
    ‖iteratedFDeriv ℝ a f x‖ ≤ jn k f x :=
  Finset.single_le_sum (f := fun a => ‖iteratedFDeriv ℝ a f x‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem norm_le_jn' (k : ℕ) (f : E n → F) (x : E n) : ‖f x‖ ≤ jn k f x := by
  simpa [norm_iteratedFDeriv_zero] using norm_le_jn (Nat.zero_le k) f x

theorem jn_mono {k k' : ℕ} (h : k ≤ k') (f : E n → F) (x : E n) : jn k f x ≤ jn k' f x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    (fun _ _ _ => norm_nonneg _)

theorem jn_congr {k : ℕ} {f g : E n → F} {x : E n} (h : f =ᶠ[𝓝 x] g) : jn k f x = jn k g x := by
  unfold jn
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(h.iteratedFDeriv ℝ a).eq_of_nhds]

theorem jn_zero_fun (k : ℕ) (x : E n) : jn k (fun _ : E n => (0 : F)) x = 0 := by
  unfold jn
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (fun _ : E n => (0 : F)) = 0 from rfl, iteratedFDeriv_zero]; simp

theorem jn_eq_zero_of_eventually {k : ℕ} {f : E n → F} {x : E n} (h : f =ᶠ[𝓝 x] 0) :
    jn k f x = 0 := by
  rw [jn_congr h]; exact jn_zero_fun k x

theorem jn_add {k : ℕ} {f g : E n → F} {x : E n} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) : jn k (fun z => f z + g z) x ≤ jn k f x + jn k g x := by
  unfold jn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' : (a : ℕ∞ω) ≤ k := by
    have := Finset.mem_range.1 ha; exact_mod_cast Nat.lt_succ_iff.1 this
  rw [show (fun z => f z + g z) = f + g from rfl, iteratedFDeriv_add_apply (hf.of_le ha') (hg.of_le ha')]
  exact norm_add_le _ _

theorem jn_neg {k : ℕ} (f : E n → F) (x : E n) : jn k (fun z => -f z) x = jn k f x := by
  unfold jn
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (fun z => -f z) = -f from rfl, iteratedFDeriv_neg_apply, norm_neg]

theorem jn_sub {k : ℕ} {f g : E n → F} {x : E n} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) : jn k (fun z => f z - g z) x ≤ jn k f x + jn k g x := by
  have h := jn_add hf hg.neg
  simp only [sub_eq_add_neg]
  refine h.trans (le_of_eq ?_)
  rw [jn_neg]

theorem jn_sum {k : ℕ} {ι : Type*} (s : Finset ι) {f : ι → E n → F} {x : E n}
    (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) x) :
    jn k (fun z => ∑ i ∈ s, f i z) x ≤ ∑ i ∈ s, jn k (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jn_zero_fun]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ContDiffAt ℝ k (fun z => ∑ i ∈ s, f i z) x :=
      ContDiffAt.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (jn_add h1 h2).trans (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Composition with a continuous linear map. -/
theorem jn_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {k : ℕ} {f : E n → F} {x : E n} (hf : ContDiffAt ℝ k f x) :
    jn k (fun z => L (f z)) x ≤ ‖L‖ * jn k f x := by
  unfold jn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha' : (a : ℕ∞ω) ≤ k := by
    have := Finset.mem_range.1 ha; exact_mod_cast Nat.lt_succ_iff.1 this
  exact L.norm_iteratedFDeriv_comp_left hf ha'

/-- The coordinate derivative costs one order. -/
theorem jn_d1 {k : ℕ} {f : E n → F} {x : E n} (hf : ContDiffAt ℝ (k + 1) f x) (i : Fin n) :
    jn k (d1 f i) x ≤ jn (k + 1) f x := by
  have hfd : ContDiffAt ℝ k (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  have h := jn_clm (ContinuousLinearMap.apply ℝ F (axis i)) hfd
  have hL : ‖ContinuousLinearMap.apply ℝ F (axis i)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_)
    simp only [ContinuousLinearMap.apply_apply]
    refine (T.le_opNorm _).trans ?_
    rw [show ‖(axis i : E n)‖ = 1 by simp [axis]]; simp
  have h2 : jn k (fderiv ℝ f) x ≤ jn (k + 1) f x := by
    unfold jn
    rw [Finset.sum_range_succ' _ (k + 1)]
    have : ∑ a ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ a (fderiv ℝ f) x‖ =
        ∑ a ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ (a + 1) f x‖ :=
      Finset.sum_congr rfl fun a _ => norm_iteratedFDeriv_fderiv
    rw [this]; exact le_add_of_nonneg_right (norm_nonneg _)
  calc jn k (d1 f i) x = jn k (fun z => ContinuousLinearMap.apply ℝ F (axis i) (fderiv ℝ f z)) x :=
        rfl
    _ ≤ ‖ContinuousLinearMap.apply ℝ F (axis i)‖ * jn k (fderiv ℝ f) x := h
    _ ≤ 1 * jn (k + 1) f x := mul_le_mul hL h2 (jn_nonneg _ _ _) zero_le_one
    _ = jn (k + 1) f x := one_mul _

theorem jn_d1' {k : ℕ} {f : E n → F} {x : E n} (hf : ContDiffAt ℝ ∞ f x) (i : Fin n) :
    jn k (d1 f i) x ≤ jn (k + 1) f x :=
  jn_d1 (hf.of_le (by exact_mod_cast le_top)) i

theorem jn_const (k : ℕ) (c : F) (x : E n) : jn k (fun _ : E n => c) x = ‖c‖ := by
  unfold jn
  rw [Finset.sum_range_succ']
  have : ∀ a ∈ Finset.range k, ‖iteratedFDeriv ℝ (a + 1) (fun _ : E n => c) x‖ = 0 := by
    intro a _
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero a)]; simp
  rw [Finset.sum_eq_zero this, zero_add, norm_iteratedFDeriv_zero]

/-- Jet norm of a continuous linear map. -/
theorem jn_linear (k : ℕ) (L : E n →L[ℝ] F) (x : E n) : jn k (fun z => L z) x ≤ ‖L x‖ + ‖L‖ := by
  unfold jn
  cases k with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hL : fderiv ℝ (fun z => L z) = fun _ => L := funext fun z => L.fderiv
    have h0 : ∀ a ∈ Finset.range k,
        ‖iteratedFDeriv ℝ (a + 1 + 1) (fun z => L z) x‖ = 0 := by
      intro a _
      rw [← norm_iteratedFDeriv_fderiv, hL, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero a)]
      simp
    rw [Finset.sum_eq_zero h0, ← norm_iteratedFDeriv_fderiv, hL, norm_iteratedFDeriv_zero,
      norm_iteratedFDeriv_zero]
    linarith

end General

section Complex

/-- Product rule for jet norms. -/
def cst (k : ℕ) : ℝ := (k + 1) * 2 ^ k

theorem cst_pos (k : ℕ) : 0 < cst k := by unfold cst; positivity

theorem one_le_cst (k : ℕ) : 1 ≤ cst k := by
  unfold cst
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith [show (0 : ℝ) ≤ k by positivity]

theorem jn_mul {k : ℕ} {O : Set (E n)} (hO : IsOpen O) {f g : E n → ℂ}
    (hf : ContDiffOn ℝ k f O) (hg : ContDiffOn ℝ k g O) {x : E n} (hx : x ∈ O) :
    jn k (fun z => f z * g z) x ≤ cst k * jn k f x * jn k g x := by
  have hb : ∀ a ∈ Finset.range (k + 1),
      ‖iteratedFDeriv ℝ a (fun z => f z * g z) x‖ ≤ 2 ^ k * jn k f x * jn k g x := by
    intro a ha
    have ha' : a ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have h := norm_iteratedFDerivWithin_mul_le hf hg hO.uniqueDiffOn hx
      (n := a) (by exact_mod_cast ha')
    rw [iteratedFDerivWithin_of_isOpen a hO hx] at h
    refine h.trans ?_
    have e : ∀ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f O x‖ *
        ‖iteratedFDerivWithin ℝ (a - i) g O x‖ ≤ (a.choose i : ℝ) * (jn k f x * jn k g x) := by
      intro i hi
      have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [iteratedFDerivWithin_of_isOpen i hO hx, iteratedFDerivWithin_of_isOpen (a - i) hO hx,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_jn (by omega) f x)
        (norm_le_jn (by omega) g x) (norm_nonneg _) (jn_nonneg _ _ _)) (by positivity)
    refine (Finset.sum_le_sum e).trans ?_
    rw [← Finset.sum_mul]
    have hs : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) = 2 ^ a := by
      exact_mod_cast Nat.sum_range_choose a
    rw [hs, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha')
      (mul_nonneg (jn_nonneg _ _ _) (jn_nonneg _ _ _))
  unfold cst
  calc jn k (fun z => f z * g z) x ≤ ∑ a ∈ Finset.range (k + 1), 2 ^ k * jn k f x * jn k g x :=
        Finset.sum_le_sum hb
    _ = ((k : ℝ) + 1) * 2 ^ k * jn k f x * jn k g x := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem jn_const_mul {k : ℕ} (c : ℂ) {f : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ k f x) :
    jn k (fun z => c * f z) x ≤ ‖c‖ * jn k f x := by
  have h := jn_clm (ContinuousLinearMap.mul ℝ ℂ c) hf
  simp only [ContinuousLinearMap.mul_apply'] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (jn_nonneg _ _ _))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  simp

theorem jn_im {k : ℕ} {f : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ k f x) :
    jn k (fun z => ((f z).im : ℂ)) x ≤ jn k f x := by
  have h := jn_clm (Complex.ofRealCLM.comp Complex.imCLM) hf
  refine h.trans ?_
  have : ‖Complex.ofRealCLM.comp Complex.imCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    simpa using Complex.abs_im_le_norm z
  nlinarith [jn_nonneg k f x]

theorem jn_re {k : ℕ} {f : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ k f x) :
    jn k (fun z => ((f z).re : ℂ)) x ≤ jn k f x := by
  have h := jn_clm (Complex.ofRealCLM.comp Complex.reCLM) hf
  refine h.trans ?_
  have : ‖Complex.ofRealCLM.comp Complex.reCLM‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    simpa using Complex.abs_re_le_norm z
  nlinarith [jn_nonneg k f x]

theorem jn_conj {k : ℕ} {f : E n → ℂ} {x : E n} (hf : ContDiffAt ℝ k f x) :
    jn k (fun z => (starRingEnd ℂ) (f z)) x ≤ jn k f x := by
  have h := jn_clm (Complex.conjCLE.toContinuousLinearMap) hf
  refine h.trans ?_
  have : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    simp
  nlinarith [jn_nonneg k f x]

/-- The complexified coordinate `x ↦ xₗ`. -/
def coordC (l : Fin n) : E n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj l : E n →L[ℝ] ℝ)

theorem coordC_apply (l : Fin n) (z : E n) : coordC l z = ((z l : ℝ) : ℂ) := rfl

theorem norm_coordC_le (l : Fin n) : ‖coordC l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  simp only [coordC_apply, Complex.norm_real, one_mul]
  exact PiLp.norm_apply_le z l

theorem jn_coord (k : ℕ) (l : Fin n) (x : E n) :
    jn k (fun z => ((z l : ℝ) : ℂ)) x ≤ ‖x‖ + 1 := by
  have h := jn_linear k (coordC l) x
  simp only [coordC_apply] at h
  refine h.trans (add_le_add ?_ (norm_coordC_le l))
  simpa [Complex.norm_real] using PiLp.norm_apply_le x l

end Complex

/-! ## Pointwise inversion -/

/-- If `X_l + ∑ᵢ Xᵢ E_{li} = ΔU_l` near `x` and `E` has small `k`-jet at `x`, then
`∑ jn_k X ≤ 2 ∑ jn_k ΔU` at `x`. -/
theorem jn_invert {k : ℕ} {O : Set (E n)} (hO : IsOpen O) {X Δ : Fin n → E n → ℂ}
    {Em : Fin n → Fin n → E n → ℂ} (hX : ∀ i, ContDiffOn ℝ ∞ (X i) O)
    (hΔ : ∀ i, ContDiffOn ℝ ∞ (Δ i) O) (hE : ∀ l i, ContDiffOn ℝ ∞ (Em l i) O)
    (heq : ∀ l, ∀ z ∈ O, X l z + ∑ i, X i z * Em l i z = Δ l z) {x : E n} (hx : x ∈ O)
    (hsmall : cst k * ∑ l, ∑ i, jn k (Em l i) x ≤ 1 / 2) :
    ∑ l, jn k (X l) x ≤ 2 * ∑ l, jn k (Δ l) x := by
  have hk : ∀ {f : E n → ℂ}, ContDiffOn ℝ ∞ f O → ContDiffOn ℝ k f O :=
    fun h => h.of_le (by exact_mod_cast le_top)
  have hat : ∀ {f : E n → ℂ}, ContDiffOn ℝ ∞ f O → ContDiffAt ℝ k f x :=
    fun h => (hk h).contDiffAt (hO.mem_nhds hx)
  have hl : ∀ l, jn k (X l) x ≤ jn k (Δ l) x + ∑ i, cst k * jn k (X i) x * jn k (Em l i) x := by
    intro l
    have hev : X l =ᶠ[𝓝 x] fun z => Δ l z - ∑ i, X i z * Em l i z := by
      filter_upwards [hO.mem_nhds hx] with z hz
      rw [← heq l z hz]; ring
    rw [jn_congr hev]
    refine (jn_sub (hat (hΔ l)) ?_).trans (add_le_add le_rfl ?_)
    · exact ContDiffAt.sum fun i _ => (hat (hX i)).mul (hat (hE l i))
    · refine (jn_sum _ fun i _ => (hat (hX i)).mul (hat (hE l i))).trans ?_
      exact Finset.sum_le_sum fun i _ => jn_mul hO (hk (hX i)) (hk (hE l i)) hx
  have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hl l
  rw [Finset.sum_add_distrib] at hsum
  have hb : ∑ l, ∑ i, cst k * jn k (X i) x * jn k (Em l i) x ≤
      (∑ i, jn k (X i) x) * (cst k * ∑ l, ∑ i, jn k (Em l i) x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : jn k (X i) x ≤ ∑ i', jn k (X i') x :=
      Finset.single_le_sum (f := fun i' => jn k (X i') x) (fun _ _ => jn_nonneg _ _ _)
        (Finset.mem_univ i)
    have := cst_pos k
    have := jn_nonneg k (Em l i) x
    calc cst k * jn k (X i) x * jn k (Em l i) x = jn k (X i) x * (cst k * jn k (Em l i) x) := by
          ring
      _ ≤ (∑ i', jn k (X i') x) * (cst k * jn k (Em l i) x) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  have hXn : 0 ≤ ∑ i, jn k (X i) x := Finset.sum_nonneg fun _ _ => jn_nonneg _ _ _
  nlinarith

end LocalCalderon.Thm21.Geom.E7
