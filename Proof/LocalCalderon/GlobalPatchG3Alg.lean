module

public import Proof.LocalCalderon.GlobalPatchBasic
public import Proof.LocalCalderon.ProductUCPTranspose
public import Proof.LocalCalderon.Thm21LeavesMag
import Mathlib

/-! # G3, algebra: the formal transpose of `magOp g A q` is `magOp g (-A) q` -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal

section Alg

variable {n : ℕ}

theorem GP.Lt_magOp_c {U : Set (E n)} (hU : IsOpen U) {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    (q : E n → ℂ) {x : E n} (hx : x ∈ U) :
    (Thm21.PU.Lt (Thm21.magOp g A q)).c x = (Thm21.magOp g (fun z i => -A z i) q).c x := by
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  set a : Fin n → Fin n → E n → ℂ := fun j k z => ((Thm21.Dg g z j k : ℝ) : ℂ) with ha
  have ha2 : ∀ j k, ContDiffAt ℝ 2 (a j k) x := fun j k =>
    ((Thm21.contDiffOn_Dg_cplx hg j k).contDiffAt hUx).of_le (by simp)
  have haD : ∀ j k, DifferentiableAt ℝ (a j k) x := fun j k => (ha2 j k).differentiableAt (by norm_num)
  have hAD : ∀ j, DifferentiableAt ℝ (fun z => A z j) x := fun j =>
    ((hA j).contDiffAt hUx).differentiableAt (by simp)
  have hA2 : ∀ j, ContDiffAt ℝ 2 (fun z => A z j) x := fun j =>
    ((hA j).contDiffAt hUx).of_le (by simp)
  have hda : ∀ j k m, DifferentiableAt ℝ (Thm21.d1 (a j k) m) x := fun j k m =>
    Thm21.PU.differentiableAt_d1 (ha2 j k) m
  have hsymf : ∀ j k, a j k =ᶠ[𝓝 x] a k j := fun j k => by
    filter_upwards [hUx] with z hz using by simp only [ha]; rw [Thm21.Dg_symm hg hz j k]
  have hsym1 : ∀ j k m, Thm21.d1 (a j k) m x = Thm21.d1 (a k j) m x := fun j k m =>
    Thm21.d1_congr_eventually (hsymf j k) m
  have hsym2 : ∀ j k i m, Thm21.d2 (a j k) i m x = Thm21.d2 (a k j) i m x := fun j k i m =>
    Thm21.d2_congr_eventually (hsymf j k) i m
  have hsym0 : ∀ j k, a j k x = a k j x := fun j k => (hsymf j k).eq_of_nhds
  -- derivative of `b i`
  have hb1 : ∀ i, Thm21.d1 (fun z => (Thm21.magOp g A q).b z i) i x =
      -(∑ j, Thm21.d2 (a j i) i j x) - 2 * Complex.I * ∑ j, (Thm21.d1 (a j i) i x * A x j +
        a j i x * Thm21.d1 (fun z => A z j) i x) := by
    intro i
    have e1 : (fun z => (Thm21.magOp g A q).b z i) = fun z =>
        -(∑ j, Thm21.d1 (a j i) j z) - 2 * Complex.I * ∑ j, a j i z * A z j := rfl
    rw [e1]
    have hS1 : DifferentiableAt ℝ (fun z => ∑ j, Thm21.d1 (a j i) j z) x :=
      DifferentiableAt.fun_sum fun j _ => hda j i j
    have hS2 : DifferentiableAt ℝ (fun z => ∑ j, a j i z * A z j) x :=
      DifferentiableAt.fun_sum fun j _ => (haD j i).mul (hAD j)
    refine (Thm21.IH.d1_sub (f := fun z => -∑ j, Thm21.d1 (a j i) j z)
      (g := fun z => 2 * Complex.I * ∑ j, a j i z * A z j) hS1.neg (hS2.const_mul _) i).trans ?_
    rw [Thm21.PU.d1_neg',
      Thm21.d1_const_mul, Thm21.PU.d1_finsum _ (fun j _ => hda j i j),
      Thm21.PU.d1_finsum _ (f := fun j z => a j i z * A z j) (fun j _ => (haD j i).mul (hAD j))]
    simp only [Thm21.PU.d2_eq]
    congr 2
    refine Finset.sum_congr rfl fun j _ => Thm21.d1_mul (haD j i) (hAD j) i
  have hc1 : ∀ (B : E n → Fin n → ℂ), (∀ k, DifferentiableAt ℝ (fun z => B z k) x) →
      (Thm21.magOp g B q).c x = -(Complex.I * ∑ j, ∑ k, (Thm21.d1 (a j k) j x * B x k +
        a j k x * Thm21.d1 (fun z => B z k) j x)) + ∑ j, ∑ k, a j k x * B x j * B x k +
        (Thm21.Jg g x : ℂ) * q x := by
    intro B hB
    show -(Complex.I * ∑ j, ∑ k, Thm21.d1 (fun z => a j k z * B z k) j x) +
      (∑ j, ∑ k, a j k x * B x j * B x k) + (Thm21.Jg g x : ℂ) * q x = _
    have hm : ∀ j k, Thm21.d1 (fun z => a j k z * B z k) j x =
        Thm21.d1 (a j k) j x * B x k + a j k x * Thm21.d1 (fun z => B z k) j x :=
      fun j k => Thm21.d1_mul (haD j k) (hB k) j
    simp only [hm]
  have hBn : ∀ k, DifferentiableAt ℝ (fun z => (fun z i => -A z i) z k) x := fun k =>
    (hAD k).neg
  have hdn : ∀ j k, Thm21.d1 (fun z => (fun z i => -A z i) z k) j x =
      -Thm21.d1 (fun z => A z k) j x := fun j k => Thm21.PU.d1_neg' j
  have e1 : ∀ i j, Thm21.d2 (a j i) i j x = Thm21.d2 (a i j) i j x := fun i j => hsym2 j i i j
  have e2 : ∀ i j, Thm21.d1 (a j i) i x = Thm21.d1 (a i j) i x := fun i j => hsym1 j i i
  have e3 : ∀ i j, a j i x = a i j x := fun i j => hsym0 j i
  set S1 : ℂ := ∑ i, ∑ j, Thm21.d1 (a i j) i x * A x j with hS1
  set S2 : ℂ := ∑ i, ∑ j, a i j x * Thm21.d1 (fun z => A z j) i x with hS2
  set D2 : ℂ := ∑ i, ∑ j, Thm21.d2 (a i j) i j x with hD2
  set S3 : ℂ := ∑ j, ∑ k, a j k x * A x j * A x k with hS3
  have hLcA : (Thm21.magOp g A q).c x = -(Complex.I * (S1 + S2)) + S3 + (Thm21.Jg g x : ℂ) * q x := by
    rw [hc1 A hAD]
    simp only [hS1, hS2, hS3, mul_add, Finset.sum_add_distrib]
  have hLcB : (Thm21.magOp g (fun z i => -A z i) q).c x =
      Complex.I * (S1 + S2) + S3 + (Thm21.Jg g x : ℂ) * q x := by
    rw [hc1 _ hBn]
    simp only [hdn, hS1, hS2, hS3, mul_add, Finset.sum_add_distrib, mul_neg, neg_mul, neg_neg,
      Finset.sum_neg_distrib]
    ring
  have hbs : ∑ i, Thm21.d1 (fun z => (Thm21.magOp g A q).b z i) i x =
      -D2 - 2 * Complex.I * (S1 + S2) := by
    simp only [hb1, e1, e2, e3, hS1, hS2, hD2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum, mul_add]
  have hLc : (Thm21.PU.Lt (Thm21.magOp g A q)).c x = (Thm21.magOp g A q).c x -
      ∑ i, ∑ k, Thm21.d2 (a i k) i k x - ∑ i, Thm21.d1 (fun z => (Thm21.magOp g A q).b z i) i x := rfl
  rw [hLc, hbs, hLcA, hLcB]
  show _ - D2 - _ = _
  ring

theorem GP.Lt_magOp_b {U : Set (E n)} (hU : IsOpen U) {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) (A : E n → Fin n → ℂ) (q : E n → ℂ) {x : E n} (hx : x ∈ U)
    (k : Fin n) :
    (Thm21.PU.Lt (Thm21.magOp g A q)).b x k = (Thm21.magOp g (fun z i => -A z i) q).b x k := by
  have hUx : U ∈ 𝓝 x := hU.mem_nhds hx
  have hsymf : ∀ j k, (fun z => ((Thm21.Dg g z j k : ℝ) : ℂ)) =ᶠ[𝓝 x]
      fun z => ((Thm21.Dg g z k j : ℝ) : ℂ) := fun j k => by
    filter_upwards [hUx] with z hz using by rw [Thm21.Dg_symm hg hz j k]
  have e : ∀ i, Thm21.d1 (fun z => ((Thm21.Dg g z k i : ℝ) : ℂ)) i x =
      Thm21.d1 (fun z => ((Thm21.Dg g z i k : ℝ) : ℂ)) i x := fun i =>
    Thm21.d1_congr_eventually (hsymf k i) i
  show -(∑ i, (Thm21.d1 (fun z => ((Thm21.Dg g z i k : ℝ) : ℂ)) i x +
      Thm21.d1 (fun z => ((Thm21.Dg g z k i : ℝ) : ℂ)) i x)) -
    (-(∑ j, Thm21.d1 (fun z => ((Thm21.Dg g z j k : ℝ) : ℂ)) j x) -
      2 * Complex.I * ∑ j, ((Thm21.Dg g x j k : ℝ) : ℂ) * A x j) =
    -(∑ j, Thm21.d1 (fun z => ((Thm21.Dg g z j k : ℝ) : ℂ)) j x) -
      2 * Complex.I * ∑ j, ((Thm21.Dg g x j k : ℝ) : ℂ) * (-A x j)
  simp only [e, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

/-- The formal transpose `Lᵀ ψ` of `J P_{g,A,q}` is `J P_{g,-A,q} ψ` on `U`. -/
theorem GP.appT_magOp {U : Set (E n)} (hU : IsOpen U) {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    (q : E n → ℂ) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) {x : E n} (hx : x ∈ U) :
    (Thm21.magOp g A q).appT ψ x = (Thm21.magOp g (fun z i => -A z i) q).app ψ x := by
  have ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => (Thm21.magOp g A q).a x i k) U := fun i k =>
    Thm21.contDiffOn_Dg_cplx hg i k
  have hb : ∀ i, ContDiffOn ℝ ∞ (fun x => (Thm21.magOp g A q).b x i) U := by
    intro i
    have h1 : ∀ j, ContDiffOn ℝ ∞ (fun z => Thm21.d1 (fun w => ((Thm21.Dg g w j i : ℝ) : ℂ)) j z) U :=
      fun j => Thm21.PU.contDiffOn_d1 hU (Thm21.contDiffOn_Dg_cplx hg j i) j
    have h2 : ∀ j, ContDiffOn ℝ ∞ (fun z => ((Thm21.Dg g z j i : ℝ) : ℂ) * A z j) U :=
      fun j => (Thm21.contDiffOn_Dg_cplx hg j i).mul (hA j)
    exact (ContDiffOn.sum fun j _ => h1 j).neg.sub (contDiffOn_const.mul (ContDiffOn.sum fun j _ => h2 j))
  have hψ2 : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt.of_le (by simp)
  rw [Thm21.PU.Op.appT_eq _ hU ha hb hψ2 hx, Thm21.PU.Op.app_eq_d _ hψ2,
    Thm21.PU.Op.app_eq_d _ hψ2]
  have hc := GP.Lt_magOp_c hU hg hA q hx
  have hb' := GP.Lt_magOp_b hU hg A q hx
  rw [hc]
  simp only [hb']
  rfl

end Alg

end LocalCalderon.Global
