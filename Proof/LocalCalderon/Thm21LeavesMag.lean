module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! Leaf A0 of the Theorem 2.1 design: the nondivergence expansion of `J P_{g,A,q}` equals the
divergence form (TeX (Schrodinger), 108–114). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem contDiffOn_det_of_entries {U : Set (E n)} {M : E n → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) U) :
    ContDiffOn ℝ ∞ (fun x => (M x).det) U := by
  simp_rw [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => ?_
  refine contDiffOn_const.mul ?_
  exact contDiffOn_prod fun i _ => h _ _

theorem contDiffOn_adjugate_entry {U : Set (E n)} {M : E n → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (M x).adjugate i j) U := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiffOn_det_of_entries fun a b => ?_
  simp only [Matrix.updateRow_apply]
  by_cases ha : a = j
  · simp only [ha, ite_true]; exact contDiffOn_const
  · simp only [ha, ite_false]; exact h a b

theorem contDiffOn_Jg {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) : ContDiffOn ℝ ∞ (Jg g) U := by
  unfold Jg
  refine ContDiffOn.sqrt (contDiffOn_det_of_entries hg.1) fun x hx => ?_
  exact (hg.2 x hx).det_pos.ne'

theorem contDiffOn_Dg {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun x => Dg g x j k) U := by
  have hdet := contDiffOn_det_of_entries hg.1
  have : ∀ x ∈ U, Dg g x j k = Jg g x * ((g x).det)⁻¹ * (g x).adjugate j k := by
    intro x hx
    simp [Dg, Matrix.inv_def, Ring.inverse_eq_inv', mul_assoc]
  refine ContDiffOn.congr ?_ this
  refine (((contDiffOn_Jg hg).mul (hdet.inv fun x hx => (hg.2 x hx).det_pos.ne')).mul ?_)
  exact contDiffOn_adjugate_entry hg.1 j k

theorem contDiffOn_Dg_cplx {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun x => ((Dg g x j k : ℝ) : ℂ)) U :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_Dg hg j k)

section calculus
variable {x : E n}

theorem d1_mul {f g : E n → ℂ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (j : Fin n) : d1 (fun z => f z * g z) j x = d1 f j x * g x + f x * d1 g j x := by
  unfold d1
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

theorem d1_add {f g : E n → ℂ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (j : Fin n) : d1 (fun z => f z + g z) j x = d1 f j x + d1 g j x := by
  unfold d1
  rw [fderiv_fun_add hf hg]; rfl

theorem d1_sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (j : Fin n) :
    d1 (fun z => ∑ i ∈ s, f i z) j x = ∑ i ∈ s, d1 (f i) j x := by
  unfold d1
  rw [fderiv_fun_sum hf]; simp

theorem d1_const_mul {f : E n → ℂ} (c : ℂ) (j : Fin n) :
    d1 (fun z => c * f z) j x = c * d1 f j x := by
  unfold d1
  by_cases hf : DifferentiableAt ℝ f x
  · rw [fderiv_const_mul hf]; simp
  · by_cases hc : c = 0
    · simp [hc]
    · have : ¬ DifferentiableAt ℝ (fun z => c * f z) x := fun h => by
        apply hf
        have := h.const_mul (c⁻¹)
        simpa [← mul_assoc, inv_mul_cancel₀ hc] using this
      rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt this]; simp

theorem d1_d1 {u : E n → ℂ} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (j k : Fin n) :
    d1 (fun z => d1 u k z) j x = fderiv ℝ (fderiv ℝ u) x (axis j) (axis k) := by
  unfold d1
  have := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ u) (u := fun _ => axis k) hu
    (differentiableAt_const _) (x := x)
  rw [this]; simp

end calculus


theorem mag_alg {n : ℕ} (c dc dA w : Fin n → Fin n → ℂ) (v a : Fin n → ℂ) (uu Jq : ℂ)
    (hs : ∀ j k, c j k = c k j) :
    -∑ i, ∑ k, c i k * w i k + ∑ i, (-∑ j, dc j i - 2 * Complex.I * ∑ j, c j i * a j) * v i +
      (-(Complex.I * ∑ j, ∑ k, (dc j k * a k + c j k * dA j k)) + ∑ j, ∑ k, c j k * a j * a k + Jq) * uu
    = -∑ j, (∑ k, (dc j k * (v k + Complex.I * a k * uu) + c j k * (w j k + (Complex.I * dA j k * uu + Complex.I * a k * v j))) + Complex.I * a j * ∑ k, c j k * (v k + Complex.I * a k * uu)) + Jq * uu := by
  have hswap : ∑ j, ∑ k, c j k * (a k * v j) = ∑ j, ∑ k, c j k * (a j * v k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs j k]
  have hswap2 : ∑ i, (-∑ j, dc j i - 2 * Complex.I * ∑ j, c j i * a j) * v i =
      ∑ j, ∑ k, (-dc j k - 2 * Complex.I * (c j k * a j)) * v k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Finset.sum_mul, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  rw [hswap2]
  have hL : -∑ i, ∑ k, c i k * w i k + ∑ j, ∑ k, (-dc j k - 2 * Complex.I * (c j k * a j)) * v k +
      (-(Complex.I * ∑ j, ∑ k, (dc j k * a k + c j k * dA j k)) + ∑ j, ∑ k, c j k * a j * a k + Jq) * uu
      = ∑ j, ∑ k, (-(c j k * w j k) + (-dc j k - 2 * Complex.I * (c j k * a j)) * v k +
        (-(Complex.I * (dc j k * a k + c j k * dA j k)) + c j k * a j * a k) * uu) + Jq * uu := by
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul,
      add_mul, neg_mul, mul_add]
    ring
  have hR : -∑ j, (∑ k, (dc j k * (v k + Complex.I * a k * uu) + c j k * (w j k + (Complex.I * dA j k * uu + Complex.I * a k * v j))) + Complex.I * a j * ∑ k, c j k * (v k + Complex.I * a k * uu)) + Jq * uu
      = ∑ j, ∑ k, (-(dc j k * (v k + Complex.I * a k * uu) + c j k * (w j k + (Complex.I * dA j k * uu + Complex.I * a k * v j)) + Complex.I * a j * (c j k * (v k + Complex.I * a k * uu)))) + Jq * uu := by
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [hL, hR]
  congr 1
  have hD : ∀ j k, (-(c j k * w j k) + (-dc j k - 2 * Complex.I * (c j k * a j)) * v k +
        (-(Complex.I * (dc j k * a k + c j k * dA j k)) + c j k * a j * a k) * uu) =
      (-(dc j k * (v k + Complex.I * a k * uu) + c j k * (w j k + (Complex.I * dA j k * uu + Complex.I * a k * v j)) + Complex.I * a j * (c j k * (v k + Complex.I * a k * uu)))) +
      (Complex.I * (c j k * (a k * v j)) - Complex.I * (c j k * (a j * v k))) := by
    intro j k
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [hD, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
  ring

theorem Dg_symm {U : Set (E n)} {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {x : E n} (hx : x ∈ U) (j k : Fin n) :
    Dg g x j k = Dg g x k j := by
  have h1 : (g x)ᵀ = g x := by
    have := (hg.2 x hx).isHermitian.eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h2 : ((g x)⁻¹) k j = ((g x)⁻¹) j k := by
    have := Matrix.transpose_nonsing_inv (g x)
    rw [h1] at this
    simpa using congrFun (congrFun this j) k
  simp [Dg, h2]

/-- A0. The nondivergence expansion of `J P_{g,A,q}` agrees with the divergence form. -/
theorem magOp_app_eq (U : Set (E n)) (hU : IsOpen U)
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : SmoothElliptic U g)
    (A : E n → Fin n → ℂ) (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U) (q : E n → ℂ)
    (u : E n → ℂ) (hu : ContDiffOn ℝ ∞ u U) (x : E n) (hx : x ∈ U) :
    (magOp g A q).app u x =
      -(∑ j, (d1 (fun z => ∑ k, (Dg g z j k : ℂ) * (d1 u k z + Complex.I * A z k * u z)) j x +
          Complex.I * A x j * ∑ k, (Dg g x j k : ℂ) * (d1 u k x + Complex.I * A x k * u x))) +
        (Jg g x : ℂ) * q x * u x := by
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  have hc : ∀ j k, DifferentiableAt ℝ (fun z => (Dg g z j k : ℂ)) x := fun j k =>
    ((contDiffOn_Dg_cplx hg j k).contDiffAt hUx).differentiableAt (by simp)
  have hAd : ∀ k, DifferentiableAt ℝ (fun z => A z k) x := fun k =>
    ((hA k).contDiffAt hUx).differentiableAt (by simp)
  have hu' : ContDiffAt ℝ ∞ u x := hu.contDiffAt hUx
  have hud : DifferentiableAt ℝ u x := hu'.differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu'.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hdk : ∀ k, DifferentiableAt ℝ (fun z => d1 u k z) x := fun k => by
    unfold d1; exact hfd.clm_apply (differentiableAt_const _)
  have hI : ∀ k, DifferentiableAt ℝ (fun z => Complex.I * A z k * u z) x := fun k =>
    ((differentiableAt_const _).mul (hAd k)).mul hud
  have hin : ∀ k, DifferentiableAt ℝ (fun z => d1 u k z + Complex.I * A z k * u z) x :=
    fun k => (hdk k).add (hI k)
  have key : ∀ j, d1 (fun z => ∑ k, (Dg g z j k : ℂ) * (d1 u k z + Complex.I * A z k * u z)) j x =
      ∑ k, (d1 (fun z => (Dg g z j k : ℂ)) j x * (d1 u k x + Complex.I * A x k * u x) +
        (Dg g x j k : ℂ) * (fderiv ℝ (fderiv ℝ u) x (axis j) (axis k) +
          (Complex.I * d1 (fun z => A z k) j x * u x + Complex.I * A x k * d1 u j x))) := by
    intro j
    rw [d1_sum Finset.univ (f := fun k z => (Dg g z j k : ℂ) * (d1 u k z + Complex.I * A z k * u z))
      (fun k _ => (hc j k).mul (hin k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : d1 (fun z => Complex.I * A z k * u z) j x =
        Complex.I * d1 (fun z => A z k) j x * u x + Complex.I * A x k * d1 u j x := by
      rw [d1_mul (f := fun z => Complex.I * A z k) (g := u)
        ((differentiableAt_const _).mul (hAd k)) hud, d1_const_mul]
    rw [d1_mul (hc j k) (hin k), d1_add (hdk k) (hI k), d1_d1 hfd, h3]
  have key2 : ∀ j k, d1 (fun z => (Dg g z j k : ℂ) * A z k) j x =
      d1 (fun z => (Dg g z j k : ℂ)) j x * A x k + (Dg g x j k : ℂ) * d1 (fun z => A z k) j x :=
    fun j k => d1_mul (hc j k) (hAd k) j
  simp only [Op.app, Op.jet, magOp, key, key2, cplx, Matrix.map_apply]
  exact mag_alg (fun j k => (Dg g x j k : ℂ)) (fun j k => d1 (fun z => (Dg g z j k : ℂ)) j x)
    (fun j k => d1 (fun z => A z k) j x) (fun j k => fderiv ℝ (fderiv ℝ u) x (axis j) (axis k))
    (fun k => fderiv ℝ u x (axis k)) (fun k => A x k) (u x) ((Jg g x : ℂ) * q x)
    (fun j k => by simp only [Dg_symm hg hx j k])

end LocalCalderon.Thm21
