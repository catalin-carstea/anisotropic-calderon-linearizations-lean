module

public import Proof.LocalCalderon.CollarD1Tools
public import Proof.LocalCalderon.CollarCurvCalc
import Mathlib

/-! # D1 core: the Hessian of an eikonal solution kills the gradient, and constrained
negativity implies the `convex` field of `Core` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

variable {n : ℕ}

theorem d2_symm_real {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (i k : Fin n) :
    d2 f i k x = d2 f k i x := by
  have hs : IsSymmSndFDerivAt ℝ f x :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e : ∀ a b : Fin n, d2 f a b x = fderiv ℝ (fderiv ℝ f) x (axis a) (axis b) := by
    intro a b
    have := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis b) x)).fderiv
    unfold d2
    rw [this]; simp
  rw [e, e]
  exact hs (axis i) (axis k)

theorem differentiableAt_d1_real {f : E n → ℝ} {x : E n} (h : ContDiffAt ℝ 2 f x) (k : Fin n) :
    DifferentiableAt ℝ (d1 f k) x :=
  ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

theorem quad_form_eq_dot (X : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    ∑ i, ∑ j, X i j * p i * p j = p ⬝ᵥ (X *ᵥ p) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- derivative of the inverse-metric quadratic form -/
theorem d1_invquad {M : MetricField n} {ψ : E n → ℝ} {x : E n}
    (hM : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x) (hdet : (M x).det ≠ 0)
    (hinvsym : ∀ i j, (M x)⁻¹ i j = (M x)⁻¹ j i)
    (hψ : ContDiffAt ℝ 2 ψ x) (k : Fin n) :
    d1 (fun z => ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) k x =
      -((fun i => ∑ l, (M x)⁻¹ i l * d1 ψ l x) ⬝ᵥ
          (Matrix.of (fun a b => d1 (fun z => M z a b) k x) *ᵥ (fun i => ∑ l, (M x)⁻¹ i l * d1 ψ l x)))
      + ∑ i, ∑ j, (M x)⁻¹ i j * (d2 ψ k i x * d1 ψ j x + d1 ψ i x * d2 ψ k j x) := by
  have hdp : ∀ i, DifferentiableAt ℝ (d1 ψ i) x := fun i => differentiableAt_d1_real hψ i
  have hinvd : ∀ i j, DifferentiableAt ℝ (fun z => (M z)⁻¹ i j) x :=
    D1.differentiableAt_inv_entry hM hdet
  have h1 : ∀ i j, d1 (fun z => (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) k x =
      d1 (fun z => (M z)⁻¹ i j) k x * d1 ψ i x * d1 ψ j x +
        (M x)⁻¹ i j * (d2 ψ k i x * d1 ψ j x + d1 ψ i x * d2 ψ k j x) := by
    intro i j
    have e1 := D1.cc_d1_mul (f := fun z => (M z)⁻¹ i j * d1 ψ i z) (g := d1 ψ j) (x := x)
      ((hinvd i j).mul (hdp i)) (hdp j) k
    have e2 := D1.cc_d1_mul (f := fun z => (M z)⁻¹ i j) (g := d1 ψ i) (x := x)
      (hinvd i j) (hdp i) k
    have r1 : d1 (d1 ψ i) k x = d2 ψ k i x := rfl
    have r2 : d1 (d1 ψ j) k x = d2 ψ k j x := rfl
    rw [e1, e2, r1, r2]
    ring
  have h2 : d1 (fun z => ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) k x =
      ∑ i, ∑ j, d1 (fun z => (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) k x := by
    have e1 := D1.cc_d1_sum (Finset.univ : Finset (Fin n))
      (f := fun i z => ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) (x := x)
      (fun i _ => DifferentiableAt.fun_sum fun j _ => ((hinvd i j).mul (hdp i)).mul (hdp j)) k
    rw [e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact D1.cc_d1_sum (Finset.univ : Finset (Fin n))
      (f := fun j z => (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) (x := x)
      (fun j _ => ((hinvd i j).mul (hdp i)).mul (hdp j)) k
  rw [h2]
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  have h3 : ∀ i j, d1 (fun z => (M z)⁻¹ i j) k x = -∑ p, ∑ q, (M x)⁻¹ i p *
      d1 (fun z => M z p q) k x * (M x)⁻¹ q j := fun i j => D1.d1_inv_entry hM hdet k i j
  simp only [h3]
  set Dm : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun a b => d1 (fun z => M z a b) k x) with hDm
  set pv : Fin n → ℝ := fun l => d1 ψ l x with hpv
  have h4 : ∀ i j, (-∑ p, ∑ q, (M x)⁻¹ i p * d1 (fun z => M z p q) k x * (M x)⁻¹ q j) =
      -((M x)⁻¹ * Dm * (M x)⁻¹) i j := by
    intro i j
    simp only [Matrix.mul_apply, hDm, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h5 : ∑ i, ∑ j, (-∑ p, ∑ q, (M x)⁻¹ i p * d1 (fun z => M z p q) k x * (M x)⁻¹ q j) *
      d1 ψ i x * d1 ψ j x = ∑ i, ∑ j, (-((M x)⁻¹ * Dm * (M x)⁻¹)) i j * pv i * pv j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h4]; simp [Matrix.neg_apply, hpv]
  rw [h5, quad_form_eq_dot]
  have hN : (fun i => ∑ l, (M x)⁻¹ i l * d1 ψ l x) = (M x)⁻¹ *ᵥ pv := by
    funext i; simp [Matrix.mulVec, dotProduct, hpv]
  rw [hN, Matrix.neg_mulVec, dotProduct_neg, neg_inj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]
  have hT : ((M x)⁻¹).transpose = (M x)⁻¹ := by
    ext i j; simpa [Matrix.transpose_apply] using (hinvsym j i)
  have hv : pv ᵥ* (M x)⁻¹ = (M x)⁻¹ *ᵥ pv := by
    conv_lhs => rw [← hT]
    exact Matrix.vecMul_transpose _ _
  rw [hv]
  exact (Matrix.dotProduct_mulVec _ _ _).symm


/-- Differentiating the eikonal equation: `Hess ψ (∇ψ, ·) = 0`. -/
theorem hess_normal_kernel (M : MetricField n) (ψ : E n → ℝ) (x : E n)
    (hM : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x) (hdet : (M x).det ≠ 0)
    (hsym : ∀ᶠ z in 𝓝 x, (M z).transpose = M z) (hψ : ContDiffAt ℝ 2 ψ x)
    (heik : ∀ᶠ z in 𝓝 x, ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z = 1) (k : Fin n) :
    ∑ i, gradVec M ψ x i * (d2 ψ i k x - ∑ l, christoffel M x l i k * d1 ψ l x) = 0 := by
  have hsA : (M x).transpose = M x := hsym.self_of_nhds
  have hinvsym : ∀ i j, (M x)⁻¹ i j = (M x)⁻¹ j i := by
    intro i j
    have h := Matrix.transpose_nonsing_inv (M x)
    rw [hsA] at h
    have := congrFun (congrFun h j) i
    simpa [Matrix.transpose_apply] using this
  have dsym : ∀ a b c, d1 (fun z => M z a b) c x = d1 (fun z => M z b a) c x := by
    intro a b c
    have : (fun z => M z a b) =ᶠ[𝓝 x] fun z => M z b a := by
      filter_upwards [hsym] with z hz
      have := congrFun (congrFun hz b) a
      simpa [Matrix.transpose_apply] using this
    unfold d1; rw [this.fderiv_eq]
  have hF := d1_invquad hM hdet hinvsym hψ k
  have hF0 : d1 (fun z => ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) k x = 0 := by
    have : (fun z => ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) =ᶠ[𝓝 x] fun _ => (1:ℝ) := heik
    have h := this.fderiv_eq (𝕜 := ℝ)
    calc d1 (fun z => ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) k x
        = fderiv ℝ (fun z => ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z) x (axis k) := rfl
      _ = fderiv ℝ (fun _ : E n => (1:ℝ)) x (axis k) := by rw [h]
      _ = 0 := by simp
  rw [hF0] at hF
  set N : Fin n → ℝ := gradVec M ψ x with hNdef
  rw [show (fun i => ∑ l, (M x)⁻¹ i l * d1 ψ l x) = N from rfl] at hF
  have hN : ∀ i, N i = ∑ l, (M x)⁻¹ i l * d1 ψ l x := fun i => rfl
  have d2s : ∀ i, d2 ψ k i x = d2 ψ i k x := fun i => d2_symm_real hψ k i
  have T2 : ∑ i, ∑ j, (M x)⁻¹ i j * (d2 ψ k i x * d1 ψ j x + d1 ψ i x * d2 ψ k j x) =
      2 * ∑ i, N i * d2 ψ k i x := by
    have a1 : ∑ i, ∑ j, (M x)⁻¹ i j * (d2 ψ k i x * d1 ψ j x) = ∑ i, N i * d2 ψ k i x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hN, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have a2 : ∑ i, ∑ j, (M x)⁻¹ i j * (d1 ψ i x * d2 ψ k j x) = ∑ i, N i * d2 ψ k i x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hN, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [hinvsym j i]; ring
    simp only [mul_add, Finset.sum_add_distrib, a1, a2]; ring
  have T1 : N ⬝ᵥ (Matrix.of (fun a b => d1 (fun z => M z a b) k x) *ᵥ N) =
      ∑ i, ∑ m, N i * N m * d1 (fun z => M z i m) k x := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have S : ∑ i, N i * ∑ l, christoffel M x l i k * d1 ψ l x =
      (1 / 2) * ∑ i, ∑ m, N i * N m * d1 (fun z => M z i m) k x := by
    have c1 : ∀ i, ∑ l, christoffel M x l i k * d1 ψ l x = (1 / 2) * ∑ m, N m *
        (d1 (fun z => M z k m) i x + d1 (fun z => M z i m) k x - d1 (fun z => M z i k) m x) := by
      intro i
      unfold christoffel
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hN m, Finset.sum_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hinvsym m l]; ring
    have hi : ∀ i, N i * ∑ l, christoffel M x l i k * d1 ψ l x =
        (1 / 2) * (∑ m, N i * N m * d1 (fun z => M z k m) i x +
          ∑ m, N i * N m * d1 (fun z => M z i m) k x -
          ∑ m, N i * N m * d1 (fun z => M z i k) m x) := by
      intro i
      rw [c1 i, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ => by ring
    have A1 : ∑ i, ∑ m, N i * N m * d1 (fun z => M z k m) i x =
        ∑ i, ∑ m, N i * N m * d1 (fun z => M z i k) m x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
      rw [dsym m k i]; ring
    rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, A1]
    ring
  rw [T1, T2] at hF
  simp only [mul_sub, Finset.sum_sub_distrib, S]
  have : ∑ i, N i * d2 ψ i k x = ∑ i, N i * d2 ψ k i x :=
    Finset.sum_congr rfl fun i _ => by rw [d2s i]
  rw [this]
  linarith


/-- If the quadratic form `Hess ψ + c g` is nonpositive on `ker dψ`, then the convexity inequality
holds in all directions. -/
theorem convex_of_constrained (M : MetricField n) (ψ : E n → ℝ) (x : E n)
    (hM : ∀ a b, DifferentiableAt ℝ (fun z => M z a b) x) (hP : (M x).PosDef)
    (hsym : ∀ᶠ z in 𝓝 x, (M z).transpose = M z) (hψ : ContDiffAt ℝ 2 ψ x)
    (heik : ∀ᶠ z in 𝓝 x, ∑ i, ∑ j, (M z)⁻¹ i j * d1 ψ i z * d1 ψ j z = 1) (c : ℝ)
    (hQ : ∀ w : Fin n → ℝ, ∑ i, d1 ψ i x * w i = 0 →
      covHess M ψ x w w + c * gInner M x w w ≤ 0) (v : Fin n → ℝ) :
    covHess M ψ x v v ≤ -c * (gInner M x v v - (∑ i, d1 ψ i x * v i) ^ 2) := by
  have hdet : (M x).det ≠ 0 := hP.det_pos.ne'
  have hsA : (M x).transpose = M x := hsym.self_of_nhds
  have hker := hess_normal_kernel M ψ x hM hdet hsym hψ heik
  set N : Fin n → ℝ := gradVec M ψ x with hNdef
  set p : Fin n → ℝ := fun i => d1 ψ i x with hpdef
  set H : Fin n → Fin n → ℝ := fun i j => d2 ψ i j x - ∑ l, christoffel M x l i j * d1 ψ l x
    with hHdef
  have hHs : ∀ i j, H i j = H j i := by
    intro i j
    simp only [hHdef]
    rw [d2_symm_real hψ i j]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [D1.cc_christoffel_symm M x hsym l i j]
  have hN : N = (M x)⁻¹ *ᵥ p := by
    funext i; simp [hNdef, gradVec, Matrix.mulVec, dotProduct, hpdef]
  have hMN : M x *ᵥ N = p := by
    rw [hN, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit),
      Matrix.one_mulVec]
  have hpN : p ⬝ᵥ N = 1 := by
    have h1 := heik.self_of_nhds
    have h2 : ∑ i, ∑ j, (M x)⁻¹ i j * d1 ψ i x * d1 ψ j x = p ⬝ᵥ ((M x)⁻¹ *ᵥ p) :=
      quad_form_eq_dot _ _
    rw [hN, ← h2]; exact h1
  -- decomposition
  set a : ℝ := ∑ i, d1 ψ i x * v i with hadef
  have hapd : a = p ⬝ᵥ v := by simp [hadef, hpdef, dotProduct]
  set w : Fin n → ℝ := v - a • N with hwdef
  have hvw : v = w + a • N := by simp [hwdef]
  have hdw : ∑ i, d1 ψ i x * w i = 0 := by
    have : ∑ i, d1 ψ i x * w i = p ⬝ᵥ w := by simp [hpdef, dotProduct]
    rw [this, hwdef, dotProduct_sub, dotProduct_smul, hpN, ← hapd]; simp
  -- Hessian
  have hHk : ∀ k, ∑ i, N i * H i k = 0 := hker
  have hHN : ∀ u : Fin n → ℝ, ∑ i, ∑ j, H i j * N i * u j = 0 := by
    intro u
    have : ∀ j, ∑ i, H i j * N i * u j = 0 := fun j => by
      have := hHk j
      calc ∑ i, H i j * N i * u j = (∑ i, N i * H i j) * u j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [this, zero_mul]
    rw [Finset.sum_comm]
    simp [this]
  have hHN' : ∀ u : Fin n → ℝ, ∑ i, ∑ j, H i j * u i * N j = 0 := by
    intro u
    have : ∀ i, ∑ j, H i j * u i * N j = 0 := fun i => by
      have := hHk i
      calc ∑ j, H i j * u i * N j = u i * ∑ j, N j * H j i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hHs i j]; ring
        _ = 0 := by rw [this, mul_zero]
    simp [this]
  have hHess : covHess M ψ x v v = covHess M ψ x w w := by
    have e1 : ∀ u u' : Fin n → ℝ, covHess M ψ x u u' = ∑ i, ∑ j, H i j * u i * u' j :=
      fun u u' => rfl
    rw [e1, e1]
    have hv : ∀ i, v i = w i + a * N i := fun i => by rw [hvw]; simp
    have : ∀ i j, H i j * v i * v j = H i j * w i * w j + a * (H i j * N i * w j) +
        a * (H i j * w i * N j) + a ^ 2 * (H i j * N i * N j) := by
      intro i j; rw [hv i, hv j]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hHN w, hHN' w, hHN N]; ring
  -- metric
  have hS : ∀ u u' : Fin n → ℝ, gInner M x u u' = u ⬝ᵥ (M x *ᵥ u') := D1.gInner_eq M x
  have hwp : w ⬝ᵥ p = 0 := by rw [dotProduct_comm]; simpa [hpdef, dotProduct] using hdw
  have hNMw : N ⬝ᵥ (M x *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsA, hMN, dotProduct_comm]
    exact hwp
  have hNp : N ⬝ᵥ p = 1 := by rw [dotProduct_comm]; exact hpN
  have hg : gInner M x v v = gInner M x w w + a ^ 2 := by
    rw [hS, hS]
    have hMv : M x *ᵥ v = M x *ᵥ w + a • p := by
      conv_lhs => rw [hvw]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMN]
    rw [hMv]
    conv_lhs => rw [hvw]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, hwp, hNMw, hNp]
    simp [smul_eq_mul]
    ring
  have := hQ w hdw
  rw [hHess]
  have h2 : covHess M ψ x w w + c * gInner M x w w ≤ 0 := this
  rw [hg]
  nlinarith [h2]

/-- A symmetric form with `N` in its kernel does not see multiples of `N`. -/
theorem quad_split_kernel {H : Fin n → Fin n → ℝ} (hHs : ∀ i j, H i j = H j i) {N : Fin n → ℝ}
    (hk : ∀ k, ∑ i, N i * H i k = 0) (w : Fin n → ℝ) (a : ℝ) :
    ∑ i, ∑ j, H i j * (w i + a * N i) * (w j + a * N j) = ∑ i, ∑ j, H i j * w i * w j := by
  have hHN : ∀ u : Fin n → ℝ, ∑ i, ∑ j, H i j * N i * u j = 0 := by
    intro u
    have : ∀ j, ∑ i, H i j * N i * u j = 0 := fun j => by
      have := hk j
      calc ∑ i, H i j * N i * u j = (∑ i, N i * H i j) * u j := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [this, zero_mul]
    rw [Finset.sum_comm]
    simp [this]
  have hHN' : ∀ u : Fin n → ℝ, ∑ i, ∑ j, H i j * u i * N j = 0 := by
    intro u
    have : ∀ i, ∑ j, H i j * u i * N j = 0 := fun i => by
      have := hk i
      calc ∑ j, H i j * u i * N j = u i * ∑ j, N j * H j i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hHs i j]; ring
        _ = 0 := by rw [this, mul_zero]
    simp [this]
  have : ∀ i j, H i j * (w i + a * N i) * (w j + a * N j) = H i j * w i * w j +
      a * (H i j * N i * w j) + a * (H i j * w i * N j) + a ^ 2 * (H i j * N i * N j) := by
    intro i j; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hHN w, hHN' w, hHN N]; ring

end LocalCalderon.Thm21.Geom.Construct
