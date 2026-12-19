module

public import Proof.LocalCalderon.Thm21CarlemanGain
public import Proof.LocalCalderon.Thm21Defs
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib

/-! Geometry of the strict-pseudoconvexity hypothesis for `carleman_strict`: the identification of
`StrictAt g ψ x` (Hessian/Christoffel form) with the pointwise coercivity hypotheses of
`pointwise_gain` for `a = g⁻¹` (identities `E1 = 4 Hess(η, η)`, `Pf = 2 Hess(b, b)`), persistence of
strictness on a thickening of a compact set, a global smooth principal part, and the resulting
smooth Carleman estimate. -/

@[expose] public section

noncomputable section
open scoped ContDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix Finset Filter Topology Metric
namespace LocalCalderon.Carleman
namespace Alg
variable {d : ℕ}

def tri (G : Fin d → Matrix (Fin d) (Fin d) ℝ) (u v w : Fin d → ℝ) : ℝ :=
  ∑ i, u i * (v ⬝ᵥ (G i *ᵥ w))

def hq (G : Fin d → Matrix (Fin d) (Fin d) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (b v : Fin d → ℝ) : ℝ :=
  v ⬝ᵥ (D *ᵥ v) - tri G v v b + (1 / 2) * tri G b v v

theorem sym_dot (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = A) (u v : Fin d → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec]
  conv_lhs => rw [← hA]
  rw [Matrix.vecMul_transpose]

theorem alg_E1 (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = A)
    (G : Fin d → Matrix (Fin d) (Fin d) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (p ξ : Fin d → ℝ)
    (Ad : Fin d → Matrix (Fin d) (Fin d) ℝ) (hAd : ∀ i, Ad i = -(A * G i * A)) :
    4 * ∑ i, ∑ j, ∑ l, A i l * ξ l * (∑ k, (Ad i j k * p k + A j k * D i k)) * ξ j -
      2 * ∑ j, (A *ᵥ p) j * ∑ i, ∑ k, Ad j i k * ξ i * ξ k =
    4 * hq G D (A *ᵥ p) (A *ᵥ ξ) := by
  set η := A *ᵥ ξ with hη
  have hY : ∀ i j, ∑ k, (Ad i j k * p k + A j k * D i k) = (Ad i *ᵥ p + A *ᵥ (D i)) j := by
    intro i j
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have key : ∀ (Y : ℝ) (i j : Fin d), ∑ l, A i l * ξ l * Y * ξ j = η i * (ξ j * Y) := by
    intro Y i j
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have : ∑ l, A i l * ξ l = η i := rfl
    rw [this]; ring
  have h1 : ∀ i, ∑ j, ∑ l, A i l * ξ l * (∑ k, (Ad i j k * p k + A j k * D i k)) * ξ j =
      η i * (-(η ⬝ᵥ (G i *ᵥ (A *ᵥ p))) + η ⬝ᵥ (D i)) := by
    intro i
    rw [Finset.sum_congr rfl fun j _ => key _ i j, ← Finset.mul_sum]
    congr 1
    have e : ∑ j, ξ j * ∑ k, (Ad i j k * p k + A j k * D i k) = ξ ⬝ᵥ (Ad i *ᵥ p + A *ᵥ (D i)) := by
      simp only [hY]; rfl
    rw [e, dotProduct_add, sym_dot A hA ξ (D i), hAd i, Matrix.neg_mulVec, dotProduct_neg,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sym_dot A hA ξ]
  have h2 : ∀ j, ∑ i, ∑ k, Ad j i k * ξ i * ξ k = -(η ⬝ᵥ (G j *ᵥ η)) := by
    intro j
    have e : ∑ i, ∑ k, Ad j i k * ξ i * ξ k = ξ ⬝ᵥ (Ad j *ᵥ ξ) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e, hAd j, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      sym_dot A hA ξ]
  have e3 : ∑ i, η i * (η ⬝ᵥ (D i)) = η ⬝ᵥ (D *ᵥ η) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1, h2, hq, tri]
  have s1 : ∑ i, η i * (-(η ⬝ᵥ (G i *ᵥ (A *ᵥ p))) + η ⬝ᵥ (D i)) =
      -(∑ i, η i * (η ⬝ᵥ (G i *ᵥ (A *ᵥ p)))) + ∑ i, η i * (η ⬝ᵥ (D i)) := by
    simp [mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have s2 : ∑ j, (A *ᵥ p) j * -(η ⬝ᵥ (G j *ᵥ η)) = -(∑ j, (A *ᵥ p) j * (η ⬝ᵥ (G j *ᵥ η))) := by
    simp [Finset.sum_neg_distrib]
  rw [s1, s2, e3]
  ring

theorem alg_Pf (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = A)
    (G : Fin d → Matrix (Fin d) (Fin d) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (p : Fin d → ℝ)
    (Ad : Fin d → Matrix (Fin d) (Fin d) ℝ) (hAd : ∀ i, Ad i = -(A * G i * A)) :
    ∑ j, (A *ᵥ p) j * ∑ i, ((∑ k, (Ad j i k * p k + A i k * D j k)) * p i + (A *ᵥ p) i * D j i) =
    2 * hq G D (A *ᵥ p) (A *ᵥ p) := by
  set b := A *ᵥ p with hb
  have hY : ∀ j i, ∑ k, (Ad j i k * p k + A i k * D j k) = (Ad j *ᵥ p + A *ᵥ (D j)) i := by
    intro j i
    simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
  have h1 : ∀ j, ∑ i, ((∑ k, (Ad j i k * p k + A i k * D j k)) * p i + b i * D j i) =
      -(b ⬝ᵥ (G j *ᵥ b)) + 2 * (b ⬝ᵥ (D j)) := by
    intro j
    simp only [hY]
    have e : ∑ i, ((Ad j *ᵥ p + A *ᵥ (D j)) i * p i + b i * D j i) =
        (Ad j *ᵥ p + A *ᵥ (D j)) ⬝ᵥ p + b ⬝ᵥ (D j) := by
      simp only [dotProduct, Finset.sum_add_distrib]
    have t1 : (Ad j *ᵥ p) ⬝ᵥ p = -(b ⬝ᵥ (G j *ᵥ b)) := by
      rw [hAd j, Matrix.neg_mulVec, neg_dotProduct, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← sym_dot A hA, dotProduct_comm]
    have t2 : (A *ᵥ (D j)) ⬝ᵥ p = b ⬝ᵥ (D j) := by
      rw [← sym_dot A hA, dotProduct_comm]
    rw [e, add_dotProduct, t1, t2]
    ring
  have e3 : ∑ j, b j * (b ⬝ᵥ (D j)) = b ⬝ᵥ (D *ᵥ b) := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [h1, hq, tri]
  have s1 : ∑ j, b j * (-(b ⬝ᵥ (G j *ᵥ b)) + 2 * (b ⬝ᵥ (D j))) =
      -(∑ j, b j * (b ⬝ᵥ (G j *ᵥ b))) + 2 * ∑ j, b j * (b ⬝ᵥ (D j)) := by
    simp [mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [s1, e3]
  ring

theorem alg_hess (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = A)
    (G : Fin d → Matrix (Fin d) (Fin d) ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (p v : Fin d → ℝ) :
    ∑ i, ∑ j, (D i j - ∑ k, ((1 / 2) * ∑ l, A k l * (G i j l + G j i l - G l i j)) * p k) * v i * v j =
    hq G D (A *ᵥ p) v := by
  set b := A *ᵥ p with hb
  have hk : ∀ i j, ∑ k, ((1 / 2) * ∑ l, A k l * (G i j l + G j i l - G l i j)) * p k =
      (1 / 2) * ∑ l, b l * (G i j l + G j i l - G l i j) := by
    intro i j
    simp only [hb, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    have : A k l = A l k := by
      have := congrFun (congrFun hA l) k
      simpa [Matrix.transpose_apply] using this
    rw [this]; ring
  simp only [hk]
  have a1 : ∑ i, ∑ j, D i j * v i * v j = v ⬝ᵥ (D *ᵥ v) := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have a2 : ∑ i, ∑ j, ∑ l, b l * G i j l * v i * v j = tri G v v b := by
    simp only [tri, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have a3 : ∑ i, ∑ j, ∑ l, b l * G j i l * v i * v j = tri G v v b := by
    rw [← a2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have a4 : ∑ i, ∑ j, ∑ l, b l * G l i j * v i * v j = tri G b v v := by
    calc ∑ i, ∑ j, ∑ l, b l * G l i j * v i * v j = ∑ i, ∑ l, ∑ j, b l * G l i j * v i * v j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ j, b l * G l i j * v i * v j := Finset.sum_comm
      _ = tri G b v v := by
          simp only [tri, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring
  have pt : ∀ i j, (D i j - 1 / 2 * ∑ l, b l * (G i j l + G j i l - G l i j)) * v i * v j =
      D i j * v i * v j - 1 / 2 * ((∑ l, b l * G i j l * v i * v j) +
        (∑ l, b l * G j i l * v i * v j) - ∑ l, b l * G l i j * v i * v j) := by
    intro i j
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      sub_mul, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [pt, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, a1, a2, a3, a4, hq]
  ring
end Alg

open LocalCalderon.Thm21
variable {d : ℕ}

theorem d1_eq_pd (u : E d → ℝ) (i : Fin d) (x : E d) : d1 u i x = pd i u x := rfl
theorem d2_eq_pd (ψ : E d → ℝ) (i j : Fin d) (x : E d) : d2 ψ i j x = pd i (pd j ψ) x := rfl

theorem pd_inv_rel {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    {g : E d → Matrix (Fin d) (Fin d) ℝ} {x : E d}
    (hgd : ∀ i k, DifferentiableAt ℝ (fun z => g z i k) x)
    (hga : ∀ᶠ z in 𝓝 x, g z * Matrix.of (fun i k => a i k z) = 1) (i : Fin d) :
    Matrix.of (fun m s => d1 (fun z => g z m s) i x) * Matrix.of (fun m k => a m k x) +
      g x * Matrix.of (fun m k => pd i (a m k) x) = 0 := by
  ext j k
  have h1 : (fun z => ∑ m, g z j m * a m k z) =ᶠ[𝓝 x] fun _ => (1 : Matrix (Fin d) (Fin d) ℝ) j k := by
    filter_upwards [hga] with z hz
    have := congrFun (congrFun hz j) k
    simpa [Matrix.mul_apply] using this
  have h2 := h1.fderiv_eq (𝕜 := ℝ)
  have hdm : ∀ m, DifferentiableAt ℝ (fun z => g z j m * a m k z) x := fun m =>
    (hgd j m).mul (diffAt (ha m k) x)
  rw [fderiv_fun_sum (fun m _ => hdm m)] at h2
  have h3 := congrArg (fun L : E d →L[ℝ] ℝ => L (axis i)) h2
  simp at h3
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, d1_eq_pd]
  rw [← Finset.sum_add_distrib, ← h3]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [fderiv_fun_mul (hgd j m) (diffAt (ha m k) x)]
  simp [pd, d1, axis]
  ring

theorem gInner_eq (g : E d → Matrix (Fin d) (Fin d) ℝ) (x : E d) (u w : Fin d → ℝ) :
    gInner g x u w = u ⬝ᵥ (g x *ᵥ w) := by
  simp only [gInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Alg.hq_smul (G : Fin d → Matrix (Fin d) (Fin d) ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (b v : Fin d → ℝ) (c : ℝ) : Alg.hq G D b (c • v) = c ^ 2 * Alg.hq G D b v := by
  simp only [Alg.hq, Alg.tri, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Pi.smul_apply]
  have h1 : ∑ i, c * v i * (c * (v ⬝ᵥ (G i *ᵥ b))) = c ^ 2 * ∑ i, v i * (v ⬝ᵥ (G i *ᵥ b)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, b i * (c * (c * (v ⬝ᵥ (G i *ᵥ v)))) = c ^ 2 * ∑ i, b i * (v ⬝ᵥ (G i *ᵥ v)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]; ring

section Pt
variable {d : ℕ} {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k))
    (hsymm : ∀ i k, a i k = a k i) {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {g : E d → Matrix (Fin d) (Fin d) ℝ} {x : E d}
    (hgd : ∀ i k, DifferentiableAt ℝ (fun z => g z i k) x)
    (hpd : ∀ᶠ z in 𝓝 x, (g z).PosDef)
    (hxa : ∀ᶠ z in 𝓝 x, ∀ i k, a i k z = (g z)⁻¹ i k)
include ha hsymm hψ hgd hpd hxa

theorem strict_pointwise
    (hS : StrictAt g ψ x) :
    0 < Nf a ψ x ∧ ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Sl a ψ x ξ = 0 → 0 < Ht a ψ x ξ := by
  set A : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i k => a i k x) with hAdef
  have hpdx : (g x).PosDef := hpd.self_of_nhds
  have hunit : IsUnit (g x).det := (Matrix.isUnit_iff_isUnit_det _).mp hpdx.isUnit
  have hAinv : A = (g x)⁻¹ := by
    ext i k
    exact hxa.self_of_nhds i k
  have hgA : g x * A = 1 := by rw [hAinv]; exact Matrix.mul_nonsing_inv _ hunit
  have hAg : A * g x = 1 := by rw [hAinv]; exact Matrix.nonsing_inv_mul _ hunit
  have hAs : Aᵀ = A := by
    ext i k
    simp [hAdef, transpose_apply, hsymm k i]
  have hga : ∀ᶠ z in 𝓝 x, g z * Matrix.of (fun i k => a i k z) = 1 := by
    filter_upwards [hpd, hxa] with z hz hza
    have hu : IsUnit (g z).det := (Matrix.isUnit_iff_isUnit_det _).mp hz.isUnit
    have : Matrix.of (fun i k => a i k z) = (g z)⁻¹ := by
      ext i k; exact hza i k
    rw [this]; exact Matrix.mul_nonsing_inv _ hu
  set G : Fin d → Matrix (Fin d) (Fin d) ℝ := fun i => Matrix.of (fun m s => d1 (fun z => g z m s) i x) with hG
  set Ad : Fin d → Matrix (Fin d) (Fin d) ℝ := fun i => Matrix.of (fun m k => pd i (a m k) x) with hAddef
  have hrel : ∀ i, G i * A + g x * Ad i = 0 := fun i => pd_inv_rel ha hgd hga i
  have hAd : ∀ i, Ad i = -(A * G i * A) := by
    intro i
    have h1 : g x * Ad i = -(G i * A) := eq_neg_of_add_eq_zero_right (hrel i)
    calc Ad i = (A * g x) * Ad i := by rw [hAg, one_mul]
      _ = A * (g x * Ad i) := by rw [mul_assoc]
      _ = _ := by rw [h1, mul_neg, ← mul_assoc]
  set D : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => d2 ψ i j x) with hD
  set p : Fin d → ℝ := fun k => d1 ψ k x with hp
  have hb : ∀ j, bv a ψ j x = (A *ᵥ p) j := by
    intro j; simp [bv, hAdef, hp, d1_eq_pd, Matrix.mulVec, dotProduct]
  have hpdbv : ∀ i j, pd i (bv a ψ j) x = ∑ k, (Ad i j k * p k + A j k * D i k) := by
    intro i j
    have hs : ∀ k, ContDiff ℝ ∞ (fun z => a j k z * pd k ψ z) := fun k => (ha j k).mul (contDiff_pd hψ)
    show pd i (fun z => ∑ k, a j k z * pd k ψ z) x = _
    rw [pd_sum hs]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_mul (ha j k) (contDiff_pd hψ)]
    simp [hAddef, hAdef, hp, hD, d1_eq_pd, d2_eq_pd]
  have hpdN : ∀ j, pd j (Nf a ψ) x = ∑ i, (pd j (bv a ψ i) x * p i + bv a ψ i x * D j i) := by
    intro j
    have hs : ∀ i, ContDiff ℝ ∞ (fun z => bv a ψ i z * pd i ψ z) := fun i =>
      (contDiff_bv ha hψ i).mul (contDiff_pd hψ)
    show pd j (fun z => ∑ i, bv a ψ i z * pd i ψ z) x = _
    rw [pd_sum hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_mul (contDiff_bv ha hψ i) (contDiff_pd hψ)]
    simp [hp, hD, d1_eq_pd, d2_eq_pd]
  have hE1 : ∀ ξ, E1 a ψ x ξ = 4 * Alg.hq G D (A *ᵥ p) (A *ᵥ ξ) := by
    intro ξ
    rw [← Alg.alg_E1 A hAs G D p ξ Ad hAd]
    simp only [E1, hpdbv, hb]
    rfl
  have hPf : Pf a ψ x = 2 * Alg.hq G D (A *ᵥ p) (A *ᵥ p) := by
    rw [← Alg.alg_Pf A hAs G D p Ad hAd]
    simp only [Pf, hpdN, hpdbv, hb]
  have hCH : ∀ v, covHess g ψ x v v = Alg.hq G D (A *ᵥ p) v := by
    intro v
    rw [← Alg.alg_hess A hAs G D p v]
    simp only [covHess, christoffel, ← hAinv]
    rfl
  obtain ⟨hS1, hS2⟩ := hS
  have hp0 : p ≠ 0 := by
    intro h0
    apply hS1
    ext v
    have hv : v = ∑ k, v k • axis k := by
      ext i
      simp [axis, Pi.single_apply]
    have hL : ∀ k, fderiv ℝ ψ x (axis k) = 0 := fun k => congrFun h0 k
    rw [hv, map_sum]
    simp [hL]
  have hNf : Nf a ψ x = (A *ᵥ p) ⬝ᵥ p := by
    simp only [Nf, hb, dotProduct, hp, d1_eq_pd]
  have hAp : 0 < p ⬝ᵥ (A *ᵥ p) := by
    have := hpdx.inv.dotProduct_mulVec_pos hp0
    simpa [← hAinv] using this
  have hNpos : 0 < Nf a ψ x := by rw [hNf, dotProduct_comm]; exact hAp
  have hgv : gradVec g ψ x = A *ᵥ p := by
    funext k
    simp only [gradVec, Matrix.mulVec, dotProduct, ← hAinv]
    rfl
  have hgb : g x *ᵥ (A *ᵥ p) = p := by rw [Matrix.mulVec_mulVec, hgA, Matrix.one_mulVec]
  have hgI : gInner g x (A *ᵥ p) (A *ᵥ p) = Nf a ψ x := by rw [gInner_eq, hgb, hNf]
  refine ⟨hNpos, ?_⟩
  intro ξ hξ hSl
  have hqpos : 0 < ξ ⬝ᵥ (A *ᵥ ξ) := by
    have := hpdx.inv.dotProduct_mulVec_pos hξ
    simpa [← hAinv] using this
  set q := ξ ⬝ᵥ (A *ᵥ ξ) with hq
  have hquad : quad a x ξ = q := by
    simp only [quad, hq, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    simp [hAdef]; ring
  have hSl' : (A *ᵥ p) ⬝ᵥ ξ = 0 := by
    simp only [Sl, hb] at hSl; exact hSl
  set η := A *ᵥ ξ with hη
  have hηp : η ⬝ᵥ p = 0 := by
    rw [hη, ← Alg.sym_dot A hAs, dotProduct_comm, hSl']
  have hgη : g x *ᵥ η = ξ := by rw [hη, Matrix.mulVec_mulVec, hgA, Matrix.one_mulVec]
  have hηξ : η ⬝ᵥ ξ = q := by rw [dotProduct_comm]
  set N := Real.sqrt (Nf a ψ x) with hN
  have hNp : 0 < N := Real.sqrt_pos.2 hNpos
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hqpos
  dsimp only at hS2
  rw [hgv, hgI] at hS2
  set v : Fin d → ℝ := (Real.sqrt q)⁻¹ • η with hv
  have hv1 : gInner g x v (N⁻¹ • (A *ᵥ p)) = 0 := by
    rw [gInner_eq, Matrix.mulVec_smul, hgb, hv]
    simp [smul_dotProduct, dotProduct_smul, hηp]
  have hv2 : gInner g x v v = 1 := by
    rw [gInner_eq, hv, Matrix.mulVec_smul, hgη]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hηξ]
    field_simp
    exact (Real.sq_sqrt hqpos.le).symm
  have key := hS2 v hv1 hv2
  rw [hCH, hCH, Alg.hq_smul, Alg.hq_smul] at key
  have hN2 : N⁻¹ ^ 2 = (Nf a ψ x)⁻¹ := by rw [inv_pow, hN, Real.sq_sqrt hNpos.le]
  have hs2 : ((Real.sqrt q)⁻¹) ^ 2 = q⁻¹ := by rw [inv_pow, Real.sq_sqrt hqpos.le]
  rw [hN2, hs2] at key
  have hHt : Ht a ψ x ξ = 4 * Nf a ψ x * q * ((Nf a ψ x)⁻¹ * Alg.hq G D (A *ᵥ p) (A *ᵥ p) +
      q⁻¹ * Alg.hq G D (A *ᵥ p) η) := by
    rw [Ht, hPf, hE1, hquad]
    field_simp
    ring
  rw [hHt]
  have := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) hNpos) hqpos) key
  exact this
end Pt

theorem Ht_hom (a : Fin d → Fin d → E d → ℝ) (ψ : E d → ℝ) (x : E d) (t : ℝ) (ξ : Fin d → ℝ) :
    Ht a ψ x (t • ξ) = t ^ 2 * Ht a ψ x ξ := by
  simp only [Ht, quad_hom', E1_hom]; ring

section Open
variable {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k)) {ψ : E d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
include ha hψ

/-- Strictness on a compact set persists on a thickening. -/
theorem coercive_thicken {K : Set (E d)} (hK : IsCompact K)
    (hN : ∀ x ∈ K, 0 < Nf a ψ x)
    (hstr : ∀ x ∈ K, ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Sl a ψ x ξ = 0 → 0 < Ht a ψ x ξ) :
    ∃ δ > 0, (∀ x ∈ cthickening δ K, 0 < Nf a ψ x) ∧
      ∀ x ∈ cthickening δ K, ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Sl a ψ x ξ = 0 → 0 < Ht a ψ x ξ := by
  obtain ⟨n, α, hα, hαK⟩ := finsler ha hψ hK hstr
  set Φ : E d × (Fin d → ℝ) → ℝ := fun p => Ht a ψ p.1 p.2 + n * Sl a ψ p.1 p.2 ^ 2 with hΦ
  have hΦc : Continuous Φ := by
    have h1 := continuous_Ht ha hψ
    have h2 := continuous_Sl ha hψ
    simp only [hΦ]; fun_prop
  set S := sphere (0 : Fin d → ℝ) 1 with hSdef
  have hS : IsCompact S := isCompact_sphere _ _
  have hev : ∀ x₀ ∈ K, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ S, α / 2 < Φ (x, y) := by
    intro x₀ hx₀
    refine hS.eventually_forall_of_forall_eventually (P := fun x y => α / 2 < Φ (x, y)) ?_
    intro y hy
    have h1 : α ≤ Φ (x₀, y) := by
      have := hαK x₀ hx₀ y
      rw [mem_sphere_zero_iff_norm.1 hy] at this
      simpa [hΦ] using this
    exact (hΦc.continuousAt (x := (x₀, y))).eventually (lt_mem_nhds (by linarith))
  set O := {x : E d | ∀ y ∈ S, α / 2 < Φ (x, y)} with hO
  have hKO : K ⊆ interior O := fun x hx => mem_interior_iff_mem_nhds.2 (hev x hx)
  obtain ⟨δ₁, hδ₁, hδ₁O⟩ := hK.exists_cthickening_subset_open isOpen_interior hKO
  have hNo : IsOpen {x : E d | 0 < Nf a ψ x} :=
    isOpen_lt continuous_const (contDiff_Nf ha hψ).continuous
  obtain ⟨δ₂, hδ₂, hδ₂N⟩ := hK.exists_cthickening_subset_open hNo (fun x hx => hN x hx)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx => hδ₂N (cthickening_mono (min_le_right _ _) _ hx), ?_⟩
  intro x hx ξ hξ hSl
  have hxO : x ∈ O := interior_subset (hδ₁O (cthickening_mono (min_le_left _ _) _ hx))
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hnp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hu : ‖ξ‖⁻¹ • ξ ∈ S := by
    rw [hSdef, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h1 := hxO _ hu
  have hhom : Φ (x, ξ) = ‖ξ‖ ^ 2 * Φ (x, ‖ξ‖⁻¹ • ξ) := by
    have : ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ) := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    simp only [hΦ]
    conv_lhs => rw [this]
    rw [Ht_hom, Sl_hom]; ring
  have h2 : 0 < Φ (x, ξ) := by
    rw [hhom]; exact mul_pos (by positivity) (by linarith)
  simpa [hΦ, hSl] using h2

end Open

/-- Global smooth symmetric principal part agreeing with `g⁻¹` near a compact subset of `U`. -/
theorem exists_global_principal {U : Set (E d)} (hU : IsOpen U) {g : E d → Matrix (Fin d) (Fin d) ℝ}
    (hg : SmoothElliptic U g) (hginv : ∀ i k, ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i k) U)
    {K₂ : Set (E d)} (hK₂ : IsCompact K₂) (hKU : K₂ ⊆ U) :
    ∃ a : Fin d → Fin d → E d → ℝ, (∀ i k, ContDiff ℝ ∞ (a i k)) ∧ (∀ i k, a i k = a k i) ∧
      ∀ x ∈ K₂, ∀ᶠ z in 𝓝 x, ∀ i k, a i k z = (g z)⁻¹ i k := by
  obtain ⟨χ, hχ, -, hχ1, -, hχU⟩ := hK₂.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  refine ⟨fun i k z => χ z * (g z)⁻¹ i k + (1 - χ z) * (if i = k then 1 else 0), ?_, ?_, ?_⟩
  · intro i k
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · have h1 : ContDiffAt ℝ ∞ (fun z => (g z)⁻¹ i k) z := (hginv i k).contDiffAt (hU.mem_nhds hz)
      exact (hχ.contDiffAt.mul h1).add ((contDiffAt_const.sub hχ.contDiffAt).mul contDiffAt_const)
    · have hz' : z ∉ tsupport χ := fun h => hz (hχU h)
      have h0 : χ =ᶠ[𝓝 z] fun _ => 0 := by
        have : (tsupport χ)ᶜ ∈ 𝓝 z := (isClosed_tsupport χ).isOpen_compl.mem_nhds hz'
        filter_upwards [this] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      refine contDiffAt_const (c := (if i = k then (1:ℝ) else 0)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hy]
  · intro i k
    funext z
    by_cases hz : z ∈ U
    · have hs : ((g z)⁻¹).PosDef := (hg.2 z hz).inv
      have := hs.isHermitian
      have h2 : (g z)⁻¹ k i = (g z)⁻¹ i k := by
        have := congrFun (congrFun hs.isHermitian.eq i) k
        simpa [Matrix.conjTranspose_apply] using this
      simp only [h2, eq_comm (a := k)]
    · have hz' : z ∉ tsupport χ := fun h => hz (hχU h)
      have := image_eq_zero_of_notMem_tsupport hz'
      simp [this, eq_comm (a := k)]
  · intro x hx
    filter_upwards [hχ1 x hx] with z hz i k
    simp [hz]


/-- The smooth Carleman estimate on a thickening of the strict compact set, for a global smooth
symmetric principal part agreeing with `g⁻¹` on `K`. -/
theorem exists_smooth_carleman {U : Set (E d)} (hU : IsOpen U) {g : E d → Matrix (Fin d) (Fin d) ℝ}
    (hg : SmoothElliptic U g) (hginv : ∀ i k, ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i k) U)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K : Set (E d)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hstrict : ∀ x ∈ K, StrictAt g ψ x) :
    ∃ (a : Fin d → Fin d → E d → ℝ) (δ τ₀ C₀ : ℝ), (∀ i k, ContDiff ℝ ∞ (a i k)) ∧
      (∀ i k, a i k = a k i) ∧ 0 < δ ∧ 0 < C₀ ∧ (∀ x ∈ K, ∀ i k, a i k x = (g x)⁻¹ i k) ∧
      ∀ τ ≥ τ₀, ∀ w : E d → ℝ, ContDiff ℝ ∞ w → tsupport w ⊆ cthickening δ K →
        τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) +
          τ * (∫ x, Real.exp (2 * τ * ψ x) * nsq (grad w x)) ≤
        C₀ * ∫ x, Real.exp (2 * τ * ψ x) * Lop a w x ^ 2 := by
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK₂ : IsCompact (cthickening δ₁ K) := hK.cthickening
  obtain ⟨a, ha, hsymm, hnear⟩ := exists_global_principal hU hg hginv hK₂ hδ₁U
  have hKK₂ : ∀ x ∈ K, x ∈ cthickening δ₁ K := fun x hx => self_subset_cthickening _ hx
  have hpt : ∀ x ∈ K, 0 < Nf a ψ x ∧ ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Sl a ψ x ξ = 0 → 0 < Ht a ψ x ξ := by
    intro x hx
    have hxU : x ∈ U := hKU hx
    refine strict_pointwise ha hsymm hψ ?_ ?_ (hnear x (hKK₂ x hx)) (hstrict x hx)
    · intro i k
      have := (hg.1 i k).contDiffAt (hU.mem_nhds hxU)
      exact this.differentiableAt (by simp)
    · filter_upwards [hU.mem_nhds hxU] with z hz using hg.2 z hz
  obtain ⟨δ₃, hδ₃, hN3, hstr3⟩ := coercive_thicken ha hψ hK (fun x hx => (hpt x hx).1)
    (fun x hx => (hpt x hx).2)
  set δ := min δ₃ δ₁ with hδ
  have hδpos : 0 < δ := lt_min hδ₃ hδ₁
  have hK' : IsCompact (cthickening δ K) := hK.cthickening
  have hsub3 : cthickening δ K ⊆ cthickening δ₃ K := cthickening_mono (min_le_left _ _) _
  obtain ⟨μ, hμ, c, m1, n1, hc, hm1, hn1, hgradE, hzeroE⟩ := pointwise_gain ha hψ hK'
    (fun x hx => hN3 x (hsub3 hx)) (fun x hx => hstr3 x (hsub3 hx))
  obtain ⟨C, τ₀, hC, hmain⟩ := carleman_smooth_weight ha hsymm hψ hμ hK' hc hm1 hn1 hgradE hzeroE
  refine ⟨a, δ, τ₀, C, ha, hsymm, hδpos, hC, fun x hx i k => ?_, hmain⟩
  exact (hnear x (hKK₂ x hx)).self_of_nhds i k

end LocalCalderon.Carleman
