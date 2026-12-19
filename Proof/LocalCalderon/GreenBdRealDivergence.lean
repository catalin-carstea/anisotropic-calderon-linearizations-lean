module

public import Proof.LocalCalderon.GreenBdRealComponents
public import Proof.LocalCalderon.GreenBdFluxIbp
import TauCeti.Analysis.Sobolev.Leibniz
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory TopologicalSpace Set Filter TauCeti TauCeti.PDE
open LocalCalderon.Thm21.GK0
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Elementwise

variable {n : ℕ}

theorem basisFun_eq_axis (i : Fin n) : EuclideanSpace.basisFun (Fin n) ℝ i = axis i := by
  ext j
  simp [axis, EuclideanSpace.basisFun_apply]

set_option maxHeartbeats 1000000 in
/-- Convert the normalized second-order component equation to its weak
divergence form. The derivative of the principal coefficient is included
in the first-order forcing. -/
theorem normalized_component_energy {L : Op n} {Ω : Opens (E n)}
    {m : E n → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Ω : Set (E n)) m lam Lam)
    (hm : ∀ x ∈ Ω, L.a x = cplx (m x))
    (hc : ∀ i j, ContDiffOn ℝ ∞ (fun x => m x i j) Ω)
    (hm₀ : ∀ i j, MemLp (fun x => m x i j) ⊤ (volume.restrict (Ω : Set (E n))))
    (hm₁ : ∀ i j, MemLp (d1 (fun x => m x i j) i) ⊤ (volume.restrict (Ω : Set (E n))))
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : HasWeakFDerivOn volume Ω u Du) (hDu : HasWeakFDerivOn volume Ω Du D2u)
    (hEq : ∀ᵐ x ∂volume.restrict (Ω : Set (E n)), L.jet u Du D2u x = 0)
    (hg : MemLp Du 2 (volume.restrict (Ω : Set (E n))))
    (s : ℂ →L[ℝ] ℝ) (w : Wkp (volume : Measure (E n)) Ω 2 2)
    (hw : (Wkp.value 2 w : E n → ℝ) =ᵐ[volume.restrict (Ω : Set (E n))] fun x => s (u x))
    (v : W1p0 (volume : Measure (E n)) Ω 2) :
    energyFormH1 m 0 0 (Wkp.lowerOrder 1 w) (v : W1p volume Ω 2) =
      ∫ x in Ω, (-s (∑ i, L.b x i * Du x (axis i) + L.c x * u x) -
        ∑ i, ∑ j, d1 (fun y => m y i j) i x * s (Du x (axis j))) *
          W1p.value (v : W1p volume Ω 2) x := by
  let μ := (volume : Measure (E n)).restrict (Ω : Set (E n))
  let J (i j : Fin n) (x : E n) :=
    m x i j * s (D2u x (axis i) (axis j)) + d1 (fun y => m y i j) i x * s (Du x (axis j))
  obtain ⟨hgr, hess⟩ := wkp_derivs_of_value s hu hDu w hw
  rw [Wkp.iteratedGradient_zero] at hgr
  have hJ (i : Fin n) : MemLp (fun x => ∑ j, J i j x) 2 μ := by
    apply memLp_finsetSum
    intro j _
    have hh : MemLp (fun x => ⟪Wkp.iteratedGradient 1 w x (axis i), axis j⟫_ℝ) 2 μ := by
      have hh' := memLp_clm_comp (Lp.memLp (Wkp.iteratedGradient 1 w))
        ((innerSL ℝ (axis j)).comp (ContinuousLinearMap.apply ℝ (E n) (axis i)))
      refine hh'.ae_eq (.of_forall fun x => ?_)
      exact real_inner_comm (axis j : E n) (Wkp.iteratedGradient 1 w x (axis i)) |>.symm
    have h₁ := hh.ae_eq (hess.mono fun x hx => by rw [hx, inner_hessFn_apply])
    have h₂ := memLp_clm_comp hg (s.comp (ContinuousLinearMap.apply ℝ ℂ (axis j)))
    exact ((hm₀ i j).mul (r := 2) h₁).add ((hm₁ i j).mul (r := 2) h₂)
  let d (i : Fin n) := (hJ i).toLp _
  have hd (i : Fin n) : HasWeakLineDerivOn volume Ω
      (fun x => ∑ j, m x i j * ⟪W1p.gradient (Wkp.lowerOrder 1 w) x,
        EuclideanSpace.basisFun (Fin n) ℝ j⟫_ℝ) (d i) (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    simp only [basisFun_eq_axis]
    have hmain : HasWeakLineDerivOn volume Ω
        (fun x => ∑ j, m x i j * s (Du x (axis j))) (fun x => ∑ j, J i j x) (axis i) := by
      apply HasWeakLineDerivOn.sum Finset.univ
      intro j _
      have hj := (hDu.clm_comp (s.comp (ContinuousLinearMap.apply ℝ ℂ (axis j)))).hasWeakLineDerivOn (axis i)
      simpa only [d1, J, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
        hj.contDiffOn_smul (hc i j)
    refine (hmain.congr_ae ?_).congr_ae_deriv (hJ i).coeFn_toLp.symm
    filter_upwards [hgr] with x hx
    apply Finset.sum_congr rfl
    intro j _
    congr 1

    rw [hx, gradCLM_apply]
  have cm : ContinuousOn m (Ω : Set (E n)) := fun x hx =>
    continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => (hc i j).continuousOn x hx
  have cm' : ContinuousOn (fun x => (m x : Fin n → Fin n → ℝ)) (Ω : Set (E n)) := cm
  have hmeas' : AEStronglyMeasurable (fun x => (m x : Fin n → Fin n → ℝ)) μ :=
    ContinuousOn.aestronglyMeasurable (β := Fin n → Fin n → ℝ) cm' Ω.isOpen.measurableSet
  have hmeas : AEStronglyMeasurable m μ := hmeas'
  rw [green_energyFormH1_eq_setIntegral_neg_sum_of_hasWeakLineDerivOn
    (hell.memLp_energyIntegrand_zero_zero (mu := volume) hmeas) hd v]
  apply integral_congr_ae
  filter_upwards [Filter.eventually_all.2 (fun i => (hJ i).coeFn_toLp),
    normalized_component_equation hm hu hDu hEq s w hw, hess] with x hx he hh
  change (-∑ i, d i x) * _ = _
  have hd' (i : Fin n) : d i x = ∑ j, J i j x := hx i
  simp only [hd', J, Finset.sum_add_distrib]
  have he' : (∑ i, ∑ j, m x i j * s (D2u x (axis i) (axis j))) =
      s (∑ i, L.b x i * Du x (axis i) + L.c x * u x) := by
    refine Eq.trans ?_ he
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hh, inner_hessFn_apply]
  rw [he']
  ring

end LocalCalderon.Thm21.GB
