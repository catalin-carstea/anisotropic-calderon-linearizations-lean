module

public import Proof.LocalCalderon.CollarCurvInv
public import Proof.LocalCalderon.CollarD1Radius
import Mathlib

/-! # D4 support: coordinate calculus for the conformal curvature computation

Vector expansions in `E n`, a small `d1` calculus, the lowered Christoffel symbol, the conformal
change of the Christoffel symbols (step (a) of `curvature`) and metric compatibility. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace D1

/-! ## Vectors of `E n` -/

theorem cc_axis_apply (k l : Fin n) : (axis k : E n) l = if l = k then 1 else 0 := by
  simp [axis, PiLp.single_apply]

theorem cc_vec_apply (c : Fin n → ℝ) (l : Fin n) : (∑ k, c k • axis k : E n) l = c l := by
  simp [cc_axis_apply]

theorem cc_sum_axis (X : E n) : ∑ k, X k • axis k = X := by
  ext l
  rw [cc_vec_apply]

theorem cc_fderiv_apply (f : E n → ℝ) (x X : E n) : fderiv ℝ f x X = ∑ k, X k * d1 f k x := by
  conv_lhs => rw [← cc_sum_axis X]
  simp [map_sum, map_smul, d1]

theorem cc_chr_apply (G : MetricField n) (x U V : E n) (l : Fin n) :
    chr G x U V l = ∑ i, ∑ j, christoffel G x l i j * U i * V j := by
  unfold chr; rw [cc_vec_apply]

/-! ## `d1` calculus -/

theorem cc_d1_add {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    d1 (fun z => f z + g z) k x = d1 f k x + d1 g k x := by
  simp [d1, fderiv_fun_add hf hg]

theorem cc_d1_sub {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    d1 (fun z => f z - g z) k x = d1 f k x - d1 g k x := by
  simp [d1, fderiv_fun_sub hf hg]

theorem cc_d1_mul {f g : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin n) :
    d1 (fun z => f z * g z) k x = d1 f k x * g x + f x * d1 g k x := by
  simp [d1, fderiv_fun_mul hf hg]
  ring

theorem cc_d1_const_mul {f : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x) (c : ℝ)
    (k : Fin n) : d1 (fun z => c * f z) k x = c * d1 f k x := by
  simp [d1, fderiv_const_mul hf]

theorem cc_d1_mul_const {f : E n → ℝ} {x : E n} (hf : DifferentiableAt ℝ f x) (c : ℝ)
    (k : Fin n) : d1 (fun z => f z * c) k x = d1 f k x * c := by
  unfold d1; rw [fderiv_mul_const hf]; simp [mul_comm]

theorem cc_d1_sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ} {x : E n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (k : Fin n) :
    d1 (fun z => ∑ i ∈ s, f i z) k x = ∑ i ∈ s, d1 (f i) k x := by
  simp [d1, fderiv_fun_sum hf]

theorem cc_d1_const (c : ℝ) (x : E n) (k : Fin n) : d1 (fun _ : E n => c) k x = 0 := by
  simp [d1]

theorem cc_abs_d1_le (f : E n → ℝ) (x : E n) (k : Fin n) : |d1 f k x| ≤ ‖fderiv ℝ f x‖ := by
  unfold d1
  have h := (fderiv ℝ f x).le_opNorm (axis k)
  have hk : ‖(axis k : E n)‖ = 1 := by simp [axis]
  rw [hk, mul_one] at h
  simpa [Real.norm_eq_abs] using h

theorem cc_fderiv_sum_apply {ι : Type*} (s : Finset ι) {f : ι → E n → ℝ} {x : E n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (X : E n) :
    fderiv ℝ (fun z => ∑ i ∈ s, f i z) x X = ∑ i ∈ s, fderiv ℝ (f i) x X := by
  simp [fderiv_fun_sum hf]

/-! ## Lowered Christoffel symbol -/

theorem cc_mul_inv_entry (G : MetricField n) (z : E n) (hdet : (G z).det ≠ 0) (p q : Fin n) :
    ∑ b, G z p b * (G z)⁻¹ b q = if p = q then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv (G z) (isUnit_iff_ne_zero.mpr hdet)) p) q
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

theorem cc_inv_mul_entry (G : MetricField n) (z : E n) (hdet : (G z).det ≠ 0) (p q : Fin n) :
    ∑ b, (G z)⁻¹ p b * G z b q = if p = q then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul (G z) (isUnit_iff_ne_zero.mpr hdet)) p) q
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

theorem cc_lower (G : MetricField n) (z : E n) (hdet : (G z).det ≠ 0) (m i j : Fin n) :
    ∑ l, G z m l * christoffel G z l i j =
      (1 / 2) * (d1 (fun z => G z j m) i z + d1 (fun z => G z i m) j z -
        d1 (fun z => G z i j) m z) := by
  unfold christoffel
  have e : ∀ l, G z m l * ((1 / 2) * ∑ k, (G z)⁻¹ l k * (d1 (fun z => G z j k) i z +
      d1 (fun z => G z i k) j z - d1 (fun z => G z i j) k z)) =
      (1 / 2) * ∑ k, G z m l * (G z)⁻¹ l k * (d1 (fun z => G z j k) i z +
      d1 (fun z => G z i k) j z - d1 (fun z => G z i j) k z) := by
    intro l; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.mul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm]
  simp_rw [cc_mul_inv_entry G z hdet m]
  simp

/-! ## Conformal change of the Christoffel symbols (step (a)) -/

/-- The conformal metric `e^{-2ϱ} G`. -/
def ccConf (G : MetricField n) (ϱ : E n → ℝ) : MetricField n :=
  fun z => Real.exp (-2 * ϱ z) • G z

theorem cc_conf_apply (G : MetricField n) (ϱ : E n → ℝ) (z : E n) (a b : Fin n) :
    ccConf G ϱ z a b = Real.exp (-2 * ϱ z) * G z a b := by
  simp [ccConf]

theorem cc_conf_inv (G : MetricField n) (ϱ : E n → ℝ) (z : E n) (hdet : (G z).det ≠ 0) :
    (ccConf G ϱ z)⁻¹ = Real.exp (2 * ϱ z) • (G z)⁻¹ := by
  unfold ccConf
  have hu : IsUnit (G z).det := isUnit_iff_ne_zero.mpr hdet
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hu, ← Real.exp_add]
  ring_nf; simp

theorem cc_d1_exp {ϱ : E n → ℝ} {z : E n} (hϱ : DifferentiableAt ℝ ϱ z) (c : ℝ) (k : Fin n) :
    d1 (fun z => Real.exp (c * ϱ z)) k z = Real.exp (c * ϱ z) * (c * d1 ϱ k z) := by
  have h := (hϱ.hasFDerivAt.const_mul c).exp
  unfold d1
  rw [h.fderiv]
  simp

theorem cc_differentiableAt_exp {ϱ : E n → ℝ} {z : E n} (hϱ : DifferentiableAt ℝ ϱ z) (c : ℝ) :
    DifferentiableAt ℝ (fun z => Real.exp (c * ϱ z)) z :=
  (hϱ.const_mul c).exp

theorem cc_d1_conf_entry {G : MetricField n} {ϱ : E n → ℝ} {z : E n} {a b : Fin n}
    (hG : DifferentiableAt ℝ (fun z => G z a b) z) (hϱ : DifferentiableAt ℝ ϱ z) (k : Fin n) :
    d1 (fun z => ccConf G ϱ z a b) k z =
      Real.exp (-2 * ϱ z) * (-2 * d1 ϱ k z * G z a b + d1 (fun z => G z a b) k z) := by
  have e : (fun z => ccConf G ϱ z a b) = fun z => Real.exp (-2 * ϱ z) * G z a b := by
    funext z; exact cc_conf_apply G ϱ z a b
  rw [e, cc_d1_mul (cc_differentiableAt_exp hϱ _) hG, cc_d1_exp hϱ]
  ring

/-- Step (a): `Γ_h = Γ_g − (δ dϱ + δ dϱ − g ∇ϱ)` for `h = e^{-2ϱ} g`. -/
theorem cc_christoffel_conf {G : MetricField n} {ϱ : E n → ℝ} {z : E n}
    (hdet : (G z).det ≠ 0) (hsym : (G z).transpose = G z)
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) z) (hϱ : DifferentiableAt ℝ ϱ z)
    (k i j : Fin n) :
    christoffel (ccConf G ϱ) z k i j = christoffel G z k i j - (if k = j then d1 ϱ i z else 0) -
      (if k = i then d1 ϱ j z else 0) + G z i j * ∑ l, (G z)⁻¹ k l * d1 ϱ l z := by
  have hE : Real.exp (2 * ϱ z) * Real.exp (-2 * ϱ z) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hs : ∀ a b, G z a b = G z b a := fun a b => by
    have := congrFun (congrFun hsym b) a
    simpa [Matrix.transpose_apply] using this
  unfold christoffel
  rw [cc_conf_inv G ϱ z hdet]
  simp only [Matrix.smul_apply, smul_eq_mul, cc_d1_conf_entry (hG _ _) hϱ]
  have hterm : ∀ l, Real.exp (2 * ϱ z) * (G z)⁻¹ k l *
      (Real.exp (-2 * ϱ z) * (-2 * d1 ϱ i z * G z j l + d1 (fun z => G z j l) i z) +
        Real.exp (-2 * ϱ z) * (-2 * d1 ϱ j z * G z i l + d1 (fun z => G z i l) j z) -
        Real.exp (-2 * ϱ z) * (-2 * d1 ϱ l z * G z i j + d1 (fun z => G z i j) l z)) =
      (G z)⁻¹ k l * (d1 (fun z => G z j l) i z + d1 (fun z => G z i l) j z -
        d1 (fun z => G z i j) l z) + (-2 * d1 ϱ i z) * ((G z)⁻¹ k l * G z l j) +
        (-2 * d1 ϱ j z) * ((G z)⁻¹ k l * G z l i) + 2 * G z i j * ((G z)⁻¹ k l * d1 ϱ l z) := by
    intro l
    rw [hs j l, hs i l]
    linear_combination ((G z)⁻¹ k l * (-2 * d1 ϱ i z * G z l j + d1 (fun z => G z j l) i z +
      (-2 * d1 ϱ j z * G z l i + d1 (fun z => G z i l) j z) -
      (-2 * d1 ϱ l z * G z i j + d1 (fun z => G z i j) l z))) * hE
  rw [Finset.sum_congr rfl fun l _ => hterm l]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, cc_inv_mul_entry G z hdet]
  split_ifs <;> ring

/-! ## Bilinearity of `gIn` and `chr` -/

theorem cc_gIn_add_left (G : MetricField n) (x U U' V : E n) :
    gIn G x (U + U') V = gIn G x U V + gIn G x U' V := by
  simp [gIn, gInner, mul_add, add_mul, Finset.sum_add_distrib]

theorem cc_gIn_add_right (G : MetricField n) (x U V V' : E n) :
    gIn G x U (V + V') = gIn G x U V + gIn G x U V' := by
  simp [gIn, gInner, mul_add, add_mul, Finset.sum_add_distrib]

theorem cc_gIn_sub_left (G : MetricField n) (x U U' V : E n) :
    gIn G x (U - U') V = gIn G x U V - gIn G x U' V := by
  simp [gIn, gInner, sub_mul, mul_sub, Finset.sum_sub_distrib]

theorem cc_gIn_sub_right (G : MetricField n) (x U V V' : E n) :
    gIn G x U (V - V') = gIn G x U V - gIn G x U V' := by
  simp [gIn, gInner, sub_mul, mul_sub, Finset.sum_sub_distrib]

theorem cc_gIn_neg_left (G : MetricField n) (x U V : E n) :
    gIn G x (-U) V = -gIn G x U V := by
  simp [gIn, gInner]

theorem cc_gIn_neg_right (G : MetricField n) (x U V : E n) :
    gIn G x U (-V) = -gIn G x U V := by
  simp [gIn, gInner]

theorem cc_gIn_smul_left (G : MetricField n) (x U V : E n) (c : ℝ) :
    gIn G x (c • U) V = c * gIn G x U V := by
  simp only [gIn, gInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cc_gIn_smul_right (G : MetricField n) (x U V : E n) (c : ℝ) :
    gIn G x U (c • V) = c * gIn G x U V := by
  simp only [gIn, gInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cc_gIn_symm (G : MetricField n) (x : E n) (hsym : (G x).transpose = G x) (U V : E n) :
    gIn G x U V = gIn G x V U := by
  unfold gIn
  exact gInner_symm G x hsym _ _

theorem cc_chr_add_right (G : MetricField n) (x U V V' : E n) :
    chr G x U (V + V') = chr G x U V + chr G x U V' := by
  ext l
  simp only [PiLp.add_apply, cc_chr_apply, mul_add, Finset.sum_add_distrib]

theorem cc_chr_add_left (G : MetricField n) (x U U' V : E n) :
    chr G x (U + U') V = chr G x U V + chr G x U' V := by
  ext l
  simp only [PiLp.add_apply, cc_chr_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem cc_chr_sub_right (G : MetricField n) (x U V V' : E n) :
    chr G x U (V - V') = chr G x U V - chr G x U V' := by
  ext l
  simp only [PiLp.sub_apply, cc_chr_apply, mul_sub, Finset.sum_sub_distrib]

theorem cc_chr_neg_right (G : MetricField n) (x U V : E n) :
    chr G x U (-V) = -chr G x U V := by
  ext l
  simp [cc_chr_apply]

theorem cc_chr_smul_right (G : MetricField n) (x U V : E n) (c : ℝ) :
    chr G x U (c • V) = c • chr G x U V := by
  ext l
  simp only [PiLp.smul_apply, cc_chr_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cc_chr_smul_left (G : MetricField n) (x U V : E n) (c : ℝ) :
    chr G x (c • U) V = c • chr G x U V := by
  ext l
  simp only [PiLp.smul_apply, cc_chr_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Symmetry of the Christoffel symbols when `G` is symmetric near `x`. -/
theorem cc_christoffel_symm (G : MetricField n) (x : E n)
    (hsym : ∀ᶠ z in 𝓝 x, (G z).transpose = G z) (k i j : Fin n) :
    christoffel G x k i j = christoffel G x k j i := by
  have hd : ∀ a b c, d1 (fun z => G z a b) c x = d1 (fun z => G z b a) c x := by
    intro a b c
    have : (fun z => G z a b) =ᶠ[𝓝 x] fun z => G z b a := by
      filter_upwards [hsym] with z hz
      have := congrFun (congrFun hz b) a
      simpa [Matrix.transpose_apply] using this
    unfold d1; rw [this.fderiv_eq]
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hd i j l]; ring

theorem cc_chr_symm (G : MetricField n) (x : E n) (hsym : ∀ᶠ z in 𝓝 x, (G z).transpose = G z)
    (U V : E n) : chr G x U V = chr G x V U := by
  ext l
  simp only [cc_chr_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cc_christoffel_symm G x hsym]; ring

/-! ## Derivatives of the metric, lowered Christoffel symbols, metric compatibility -/

theorem cc_sum_comm3 (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- `(∂_X G)(U, V)` in coordinates. -/
def ccDG (G : MetricField n) (x X U V : E n) : ℝ :=
  ∑ i, ∑ j, ∑ m, X i * U j * V m * d1 (fun z => G z j m) i x

theorem cc_fderiv_gIn (G : MetricField n) (x : E n)
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) x) (X U V : E n) :
    fderiv ℝ (fun z => gIn G z U V) x X = ccDG G x X U V := by
  rw [cc_fderiv_apply]
  unfold gIn gInner ccDG
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cc_d1_sum _ (fun j _ => DifferentiableAt.fun_sum fun m _ =>
    ((hG j m).mul_const _).mul_const _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cc_d1_sum _ (fun m _ => ((hG j m).mul_const _).mul_const _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cc_d1_mul_const ((hG j m).mul_const _), cc_d1_mul_const (hG j m)]
  ring

theorem cc_differentiableAt_gIn (G : MetricField n) (x : E n)
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) x) (U V : E n) :
    DifferentiableAt ℝ (fun z => gIn G z U V) x := by
  unfold gIn gInner
  exact DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun m _ =>
    ((hG j m).mul_const _).mul_const _

theorem cc_ccDG_symm (G : MetricField n) (x : E n) (hsym : ∀ᶠ z in 𝓝 x, (G z).transpose = G z)
    (X U V : E n) : ccDG G x X U V = ccDG G x X V U := by
  have hd : ∀ a b c, d1 (fun z => G z a b) c x = d1 (fun z => G z b a) c x := by
    intro a b c
    have : (fun z => G z a b) =ᶠ[𝓝 x] fun z => G z b a := by
      filter_upwards [hsym] with z hz
      have := congrFun (congrFun hz b) a
      simpa [Matrix.transpose_apply] using this
    unfold d1; rw [this.fderiv_eq]
  unfold ccDG
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [hd]; ring

/-- Lowered Christoffel symbol in vector form. -/
theorem cc_lowerVec (G : MetricField n) (x : E n) (hdet : (G x).det ≠ 0)
    (hsym : (G x).transpose = G x) (X U V : E n) :
    gIn G x (chr G x X U) V =
      (1 / 2) * (ccDG G x X U V + ccDG G x U X V - ccDG G x V X U) := by
  have hs : ∀ a b, G x a b = G x b a := fun a b => by
    have := congrFun (congrFun hsym b) a
    simpa [Matrix.transpose_apply] using this
  have hL : gIn G x (chr G x X U) V =
      ∑ i, ∑ j, ∑ m, X i * U j * V m * ∑ l, G x m l * christoffel G x l i j := by
    have e1 : gIn G x (chr G x X U) V = ∑ l, ∑ m, ∑ i, ∑ j,
        X i * U j * V m * (G x m l * christoffel G x l i j) := by
      unfold gIn gInner
      simp only [cc_chr_apply]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs m l]; ring
    rw [e1, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun m _ => cc_sum_comm3 (fun l i j =>
      X i * U j * V m * (G x m l * christoffel G x l i j))]
    rw [cc_sum_comm3 (fun m i j => ∑ l, X i * U j * V m * (G x m l * christoffel G x l i j))]
    simp only [Finset.mul_sum]
  have hR1 : ccDG G x U X V = ∑ i, ∑ j, ∑ m, X i * U j * V m * d1 (fun z => G z i m) j x := by
    unfold ccDG; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => by ring
  have hR2 : ccDG G x V X U = ∑ i, ∑ j, ∑ m, X i * U j * V m * d1 (fun z => G z i j) m x := by
    unfold ccDG; rw [cc_sum_comm3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun m _ => by ring
  rw [hL, hR1, hR2]
  unfold ccDG
  simp only [cc_lower G x hdet, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun m _ => by ring

/-- Metric compatibility at `x`. -/
theorem cc_metric_compat (G : MetricField n) (x : E n) (hdet : (G x).det ≠ 0)
    (hsym : ∀ᶠ z in 𝓝 x, (G z).transpose = G z) (X U V : E n) :
    ccDG G x X U V = gIn G x (chr G x X U) V + gIn G x U (chr G x X V) := by
  have hx : (G x).transpose = G x := hsym.self_of_nhds
  rw [cc_gIn_symm G x hx U, cc_lowerVec G x hdet hx, cc_lowerVec G x hdet hx,
    cc_ccDG_symm G x hsym U X V, cc_ccDG_symm G x hsym V X U, cc_ccDG_symm G x hsym X V U]
  ring

/-! ## Gradient and the conformal Christoffel map in vector form -/

/-- `∇_G ϱ` as a vector of `E n`. -/
def ccGrad (G : MetricField n) (ϱ : E n → ℝ) (z : E n) : E n :=
  ∑ k, (∑ l, (G z)⁻¹ k l * d1 ϱ l z) • axis k

theorem cc_grad_apply (G : MetricField n) (ϱ : E n → ℝ) (z : E n) (k : Fin n) :
    ccGrad G ϱ z k = ∑ l, (G z)⁻¹ k l * d1 ϱ l z := by
  unfold ccGrad; rw [cc_vec_apply]

theorem cc_gIn_grad (G : MetricField n) (ϱ : E n → ℝ) (z : E n) (hdet : (G z).det ≠ 0)
    (hsym : (G z).transpose = G z) (W : E n) :
    gIn G z (ccGrad G ϱ z) W = fderiv ℝ ϱ z W := by
  have hs : ∀ a b, G z a b = G z b a := fun a b => by
    have := congrFun (congrFun hsym b) a
    simpa [Matrix.transpose_apply] using this
  rw [cc_fderiv_apply]
  unfold gIn gInner
  simp only [cc_grad_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ i, G z i j * (∑ l, (G z)⁻¹ i l * d1 ϱ l z) * W j =
      W j * ∑ l, (G z j i * (G z)⁻¹ i l) * d1 ϱ l z := by
    intro i; rw [hs i j, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, cc_mul_inv_entry G z hdet]
  simp [mul_comm]

/-- `A(U, V) = Γ_h(U,V) − Γ_G(U,V) = −dϱ(U) V − dϱ(V) U + G(U,V) ∇ϱ`. -/
def ccA (G : MetricField n) (ϱ : E n → ℝ) (z U V : E n) : E n :=
  -(fderiv ℝ ϱ z U • V) - fderiv ℝ ϱ z V • U + gIn G z U V • ccGrad G ϱ z

theorem cc_chr_conf {G : MetricField n} {ϱ : E n → ℝ} {z : E n}
    (hdet : (G z).det ≠ 0) (hsym : (G z).transpose = G z)
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) z) (hϱ : DifferentiableAt ℝ ϱ z)
    (U V : E n) : chr (ccConf G ϱ) z U V = chr G z U V + ccA G ϱ z U V := by
  ext l
  simp only [cc_chr_apply, cc_christoffel_conf hdet hsym hG hϱ, ccA, PiLp.add_apply,
    PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, cc_grad_apply,
    cc_fderiv_apply, gIn, gInner]
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, (if l = j then d1 ϱ i z else 0) * U i * V j = (∑ k, U k * d1 ϱ k z) * V l := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ite_mul, mul_comm, mul_left_comm]
  have h2 : ∑ i, ∑ j, (if l = i then d1 ϱ j z else 0) * U i * V j = (∑ k, V k * d1 ϱ k z) * U l := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have h3 : ∑ i, ∑ j, G z i j * (∑ k, (G z)⁻¹ l k * d1 ϱ k z) * U i * V j =
      (∑ i, ∑ j, G z i j * U i * V j) * ∑ k, (G z)⁻¹ l k * d1 ϱ k z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]
  ring

/-- `Hess_G ϱ(a, b) = ∂_a(∂_b ϱ) − dϱ(Γ(a, b))`. -/
theorem cc_covHess_eq (G : MetricField n) (ϱ : E n → ℝ) (x : E n)
    (hϱ : ∀ j, DifferentiableAt ℝ (fun z => d1 ϱ j z) x) (a b : E n) :
    covHess G ϱ x (fun i => a i) (fun i => b i) =
      fderiv ℝ (fun z => fderiv ℝ ϱ z b) x a - fderiv ℝ ϱ x (chr G x a b) := by
  have e : (fun z => fderiv ℝ ϱ z b) = fun z => ∑ j, b j * d1 ϱ j z := by
    funext z; exact cc_fderiv_apply ϱ z b
  rw [e, cc_fderiv_apply, cc_fderiv_apply]
  unfold covHess
  simp only [cc_chr_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [cc_d1_sum _ fun j _ => (hϱ j).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cc_d1_const_mul (hϱ j)]
    simp only [d2, d1]; ring
  · simp only [Finset.sum_mul]
    conv_rhs => rw [cc_sum_comm3]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring

end D1
end LocalCalderon.Thm21.Geom
