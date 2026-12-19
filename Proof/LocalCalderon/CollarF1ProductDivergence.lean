module

public import Proof.LocalCalderon.CollarF1ProductCoeff
import Proof.LocalCalderon.CollarF1MetricCompat
import Proof.LocalCalderon.CollarCurvInv
import Proof.LocalCalderon.CollarD5Dual
import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

/-! The divergence of the tangential product flux in the two factors. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Filter PG
open scoped ContDiff BigOperators Matrix
variable {n : ℕ}

def blockField (V₁ V₂ : P n → Fin n → ℝ) (z : E (n + n)) (i : Fin (n + n)) : ℝ :=
  Sum.elim (V₁ ((PU.pe n).symm z)) (V₂ ((PU.pe n).symm z)) (finSumFinEquiv.symm i)

theorem covDiv_blockField (g₁ g₂ : MetricField n) {p : P n}
    (h₁ : (g₁ p.1).det ≠ 0) (h₂ : (g₂ p.2).det ≠ 0)
    (hg₁ : ∀ i j, DifferentiableAt ℝ (fun y => g₁ y i j) p.1)
    (hg₂ : ∀ i j, DifferentiableAt ℝ (fun y => g₂ y i j) p.2)
    {V₁ V₂ : P n → Fin n → ℝ}
    (hv₁ : ∀ i, DifferentiableAt ℝ (fun q => V₁ q i) p)
    (hv₂ : ∀ i, DifferentiableAt ℝ (fun q => V₂ q i) p) :
    covDiv (blockMetric g₁ g₂) (blockField V₁ V₂) (PU.pe n p) =
      covDiv g₁ (fun x => V₁ (x, p.2)) p.1 + covDiv g₂ (fun y => V₂ (p.1, y)) p.2 := by
  unfold covDiv
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold covDerivVec
    have hfun : (fun z => blockField V₁ V₂ z (finSumFinEquiv (Sum.inl i))) =
        (fun q => V₁ q i) ∘ (PU.pe n).symm := by
      funext z
      simp only [blockField, Equiv.symm_apply_apply, Sum.elim_inl, Function.comp_apply]
    rw [hfun, d1_comp_pe_symm_real_slice (hv₁ i), ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [blockField, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      ContinuousLinearEquiv.symm_apply_apply, christoffel_blockMetric g₁ g₂ p h₁ h₂ hg₁ hg₂,
      zero_mul, Finset.sum_const_zero, add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    unfold covDerivVec
    have hfun : (fun z => blockField V₁ V₂ z (finSumFinEquiv (Sum.inr i))) =
        (fun q => V₂ q i) ∘ (PU.pe n).symm := by
      funext z
      simp only [blockField, Equiv.symm_apply_apply, Sum.elim_inr, Function.comp_apply]
    rw [hfun, d1_comp_pe_symm_real_slice (hv₂ i), ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    simp only [blockField, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      ContinuousLinearEquiv.symm_apply_apply, christoffel_blockMetric g₁ g₂ p h₁ h₂ hg₁ hg₂,
      zero_mul, Finset.sum_const_zero, zero_add]

theorem covDiv_congr {g : MetricField n} {V W : E n → Fin n → ℝ} {x : E n}
    (h : V =ᶠ[nhds x] W) : covDiv g V x = covDiv g W x := by
  unfold covDiv
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold covDerivVec
  have h₁ : (fun y => V y i) =ᶠ[nhds x] fun y => W y i := h.fun_comp (fun v => v i)
  simp only [d1, h₁.fderiv_eq, h.self_of_nhds]

theorem covDiv_neg (g : MetricField n) (V : E n → Fin n → ℝ) (x : E n) :
    covDiv g (fun y i => -V y i) x = -covDiv g V x := by
  have hd (i : Fin n) : d1 (fun y => -V y i) i x = -d1 (fun y => V y i) i x := by
    simp [d1, fderiv_fun_neg]
  simp only [covDiv, covDerivVec, hd, mul_neg, Finset.sum_neg_distrib, ← neg_add]

theorem dxGrad_differentiableAt (g : MetricField n) {F : P n → ℝ} {p : P n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun x => g x i j) p.1)
    (hdet : (g p.1).det ≠ 0) (hf : ContDiffAt ℝ 2 F p) (i : Fin n) :
    DifferentiableAt ℝ (fun q => dxGrad g F q i) p := by
  have hgrad : (fun q => dxGrad g F q i) =ᶠ[nhds p]
      fun q => ∑ j, (g q.1)⁻¹ i j * rx F q j := by
    filter_upwards [hf.eventually (by simp)] with q hq
    simp only [dxGrad, gradVec, rx_fderiv_slice (hq.differentiableAt (by norm_num))]
  refine (DifferentiableAt.fun_sum fun j _ => ?_).congr_of_eventuallyEq hgrad
  have hr : DifferentiableAt ℝ (fun q => rx F q j) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  exact ((D1.differentiableAt_inv_entry hg hdet i j).comp p differentiableAt_fst).mul hr

theorem dyGrad_differentiableAt (g : MetricField n) {F : P n → ℝ} {p : P n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) p.2)
    (hdet : (g p.2).det ≠ 0) (hf : ContDiffAt ℝ 2 F p) (i : Fin n) :
    DifferentiableAt ℝ (fun q => dyGrad g F q i) p := by
  have hgrad : (fun q => dyGrad g F q i) =ᶠ[nhds p]
      fun q => ∑ j, (g q.2)⁻¹ i j * ry F q j := by
    filter_upwards [hf.eventually (by simp)] with q hq
    simp only [dyGrad, gradVec, ry_fderiv_slice (hq.differentiableAt (by norm_num))]
  refine (DifferentiableAt.fun_sum fun j _ => ?_).congr_of_eventuallyEq hgrad
  have hr : DifferentiableAt ℝ (fun q => ry F q j) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero
  exact ((D1.differentiableAt_inv_entry hg hdet i j).comp p differentiableAt_snd).mul hr

theorem tangentialAlpha_differentiableAt {g : MetricField n} {l : P n → ℝ} {p : P n}
    (hg : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) p.2)
    (hdet : (g p.2).det ≠ 0) (hl : ContDiffAt ℝ 2 l p) :
    DifferentiableAt ℝ (tangentialAlpha g l) p := by
  unfold tangentialAlpha gInner
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  exact (((hg i j).comp p differentiableAt_snd).mul
    (dyGrad_differentiableAt g hg hdet hl i)).mul (dyGrad_differentiableAt g hg hdet hl j)

theorem covDiv_tangentialA {g₁ g₂ : MetricField n} {l u : P n → ℝ} {p : P n}
    (h₁ : 0 < (g₁ p.1).det) (h₂ : 0 < (g₂ p.2).det)
    (hs₁ : ∀ᶠ y in nhds p.1, (g₁ y).transpose = g₁ y)
    (hs₂ : ∀ᶠ y in nhds p.2, (g₂ y).transpose = g₂ y)
    (hg₁ : ∀ i j, DifferentiableAt ℝ (fun y => g₁ y i j) p.1)
    (hg₂ : ∀ i j, DifferentiableAt ℝ (fun y => g₂ y i j) p.2)
    (hl : ContDiffAt ℝ 2 l p) (hu : ContDiffAt ℝ 2 u p) :
    covDiv (blockMetric g₁ g₂) (energyFlux (tangentialA g₁ g₂ l) (u ∘ (PU.pe n).symm)) (PU.pe n p) =
      tangentialAlpha g₂ l p * lap g₁ (fun x => u (x,p.2)) p.1 -
        lap g₂ (fun y => u (p.1,y)) p.2 +
        coordDot (fun i => d1 (fun x => tangentialAlpha g₂ l (x,p.2)) i p.1) (dxGrad g₁ u p) := by
  let V₁ := fun q i => tangentialAlpha g₂ l q * dxGrad g₁ u q i
  let V₂ := fun q i => -dyGrad g₂ u q i
  have hnear : ∀ᶠ z in nhds (PU.pe n p), ContDiffAt ℝ 2 u ((PU.pe n).symm z) := by
    have hC : ContinuousAt (PU.pe n).symm (PU.pe n p) := (PU.pe n).symm.continuous.continuousAt
    apply hC.eventually
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hu.eventually (by simp)
  have hloc : energyFlux (tangentialA g₁ g₂ l) (u ∘ (PU.pe n).symm)
      =ᶠ[nhds (PU.pe n p)] blockField V₁ V₂ := by
    filter_upwards [hnear] with z hz
    obtain ⟨q, rfl⟩ := (PU.pe n).surjective z
    rw [ContinuousLinearEquiv.symm_apply_apply] at hz
    funext i
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    rw [tangentialA_energyFlux g₁ g₂ l (hz.differentiableAt (by norm_num))]
    cases a <;> simp only [blockField, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      V₁, V₂, ContinuousLinearEquiv.symm_apply_apply]
  have hα := tangentialAlpha_differentiableAt hg₂ h₂.ne' hl
  have hX (i : Fin n) := dxGrad_differentiableAt g₁ hg₁ h₁.ne' hu i
  have hY (i : Fin n) := dyGrad_differentiableAt g₂ hg₂ h₂.ne' hu i
  have hV₁ (i : Fin n) : DifferentiableAt ℝ (fun q => V₁ q i) p := hα.mul (hX i)
  have hV₂ (i : Fin n) : DifferentiableAt ℝ (fun q => V₂ q i) p := (hY i).neg
  rw [covDiv_congr hloc, covDiv_blockField g₁ g₂ h₁.ne' h₂.ne' hg₁ hg₂ hV₁ hV₂]
  have hpx : DifferentiableAt ℝ (fun x : E n => (x, p.2)) p.1 := by fun_prop
  have hsx : ContDiffAt ℝ 2 (fun x => u (x, p.2)) p.1 :=
    hu.comp p.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have hsy : ContDiffAt ℝ 2 (fun y => u (p.1, y)) p.2 :=
    hu.comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  change covDiv g₁ (fun x i => tangentialAlpha g₂ l (x,p.2) * gradVec g₁ (fun x => u (x,p.2)) x i) p.1 +
    covDiv g₂ (fun y i => -gradVec g₂ (fun y => u (p.1,y)) y i) p.2 = _
  have hdX (i : Fin n) : DifferentiableAt ℝ (fun x => gradVec g₁ (fun x => u (x,p.2)) x i) p.1 :=
    by
      have h := (hX i).comp p.1 hpx
      exact h
  have hαx : DifferentiableAt ℝ (fun x => tangentialAlpha g₂ l (x,p.2)) p.1 := by
    have h := hα.comp p.1 hpx
    exact h
  rw [covDiv_mul hαx hdX, covDiv_neg, covDiv_gradVec hg₁ h₁ hs₁ hsx,
    covDiv_gradVec hg₂ h₂ hs₂ hsy]
  change _ = _ - _ + coordDot _ (gradVec g₁ (fun x => u (x,p.2)) p.1)
  ring

end LocalCalderon.Thm21.Geom.Energy
