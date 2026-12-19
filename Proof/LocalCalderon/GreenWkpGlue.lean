module

public import Proof.LocalCalderon.Sobolev
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib

/-! Glue between the complex `H2Loc` jets of `Sobolev.lean` and Tau Ceti's real `Wkp`.

The lemmas are proved over an abstract finite-dimensional inner product space: instances on
`EuclideanSpace` make unification of `ContinuousLinearMap` instances very slow. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

section Generic
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- The Riesz map `X* → X` as a real linear map. -/
def gradLin : (X →L[ℝ] ℝ) →ₗ[ℝ] X where
  toFun f := (InnerProductSpace.toDual ℝ X).symm f
  map_add' f g := map_add _ f g
  map_smul' c f := by simp

/-- Gradient (through the inner product) of the real component `s ∘ Du`. -/
def gradCLM (s : ℂ →L[ℝ] ℝ) : (X →L[ℝ] ℂ) →L[ℝ] X :=
  (LinearMap.toContinuousLinearMap gradLin).comp (ContinuousLinearMap.compL ℝ X ℂ ℝ s)

/-- Hessian endomorphism of the real component `s ∘ ·` from a complex second jet. -/
def hessFn (s : ℂ →L[ℝ] ℝ) (M : X →L[ℝ] X →L[ℝ] ℂ) : X →L[ℝ] X :=
  (gradCLM (X := X) s).comp M

theorem gradCLM_apply (s : ℂ →L[ℝ] ℝ) (M : X →L[ℝ] ℂ) (w : X) :
    ⟪gradCLM (X := X) s M, w⟫_ℝ = s (M w) := by
  simp [gradCLM, gradLin, InnerProductSpace.toDual_symm_apply]

theorem inner_hessFn_apply (s : ℂ →L[ℝ] ℝ) (M : X →L[ℝ] X →L[ℝ] ℂ) (v w : X) :
    ⟪hessFn (X := X) s M v, w⟫_ℝ = s (M v w) := by
  simp [hessFn, gradCLM_apply]

theorem memLp_clm_comp {α F G : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : α → F}
    (h : MemLp f 2 μ) (L : F →L[ℝ] G) : MemLp (fun x => L (f x)) 2 μ :=
  h.of_le_mul (c := ‖L‖) (L.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => L.le_opNorm (f x))

theorem aesm_hessFn (s : ℂ →L[ℝ] ℝ) {μ : Measure X} {D2u : X → X →L[ℝ] X →L[ℝ] ℂ}
    (h : MemLp D2u 2 μ) : AEStronglyMeasurable (fun x => hessFn (X := X) s (D2u x)) μ := by
  have : Continuous (fun M : X →L[ℝ] X →L[ℝ] ℂ => hessFn (X := X) s M) :=
    continuous_const.clm_comp continuous_id
  exact this.comp_aestronglyMeasurable h.aestronglyMeasurable

theorem norm_hessFn_le (s : ℂ →L[ℝ] ℝ) (M : X →L[ℝ] X →L[ℝ] ℂ) :
    ‖hessFn (X := X) s M‖ ≤ ‖gradCLM (X := X) s‖ * ‖M‖ :=
  (gradCLM (X := X) s).opNorm_comp_le _

theorem memLp_hessFn (s : ℂ →L[ℝ] ℝ) {μ : Measure X} {D2u : X → X →L[ℝ] X →L[ℝ] ℂ}
    (h : MemLp D2u 2 μ) : MemLp (fun x => hessFn (X := X) s (D2u x)) 2 μ :=
  MemLp.of_le_mul (f := fun x => hessFn (X := X) s (D2u x)) (g := D2u)
    (c := ‖gradCLM (X := X) s‖) h (aesm_hessFn s h)
    (Filter.Eventually.of_forall fun x => norm_hessFn_le s (D2u x))

theorem exists_wkp_comp_generic {μ : Measure X} [μ.IsAddHaarMeasure] (s : ℂ →L[ℝ] ℝ)
    {V : Opens X} {u : X → ℂ} {Du : X → X →L[ℝ] ℂ} {D2u : X → X →L[ℝ] X →L[ℝ] ℂ}
    (hu2 : MemLp u 2 (μ.restrict (V : Set X))) (hDu2 : MemLp Du 2 (μ.restrict (V : Set X)))
    (hD22 : MemLp D2u 2 (μ.restrict (V : Set X)))
    (hwu : HasWeakFDerivOn μ V u Du) (hwD : HasWeakFDerivOn μ V Du D2u) :
    ∃ w : Wkp μ V 2 2,
      (Wkp.value 2 w : X → ℝ) =ᵐ[μ.restrict (V : Set X)] (fun x => s (u x)) ∧
      (Wkp.iteratedGradient 1 w : X → X →L[ℝ] X) =ᵐ[μ.restrict (V : Set X)]
        (fun x => hessFn (X := X) s (D2u x)) := by
  have hu : MemLp (fun x => s (u x)) 2 (μ.restrict (V : Set X)) := memLp_clm_comp hu2 s
  have hD1 : MemLp (fun x => s.comp (Du x)) 2 (μ.restrict (V : Set X)) :=
    memLp_clm_comp hDu2 (ContinuousLinearMap.compL ℝ X ℂ ℝ s)
  have hw1 : HasWeakFDerivOn μ V (fun x => s (u x)) (fun x => s.comp (Du x)) :=
    hwu.clm_comp s
  obtain ⟨v, hv1, hv2⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hD1 hw1
  have hD : MemLp (fun x => hessFn (X := X) s (D2u x)) 2 (μ.restrict (V : Set X)) := by
    exact memLp_hessFn s hD22
  have hg : HasWeakFDerivOn μ V (fun x => gradCLM (X := X) s (Du x))
      (fun x => hessFn (X := X) s (D2u x)) := hwD.clm_comp (gradCLM (X := X) s)
  have e : Wkp.iteratedGradient 0 (v : Wkp μ V 2 1) = W1p.gradient v :=
    Wkp.iteratedGradient_zero _
  have hgv : (Wkp.iteratedGradient 0 (v : Wkp μ V 2 1) : X → X)
      =ᵐ[μ.restrict (V : Set X)] fun x => gradCLM (X := X) s (Du x) := by
    rw [e]
    filter_upwards [hv2] with x hx
    rw [hx]
    rfl
  have hh : HasWeakFDerivOn μ V (Wkp.iteratedGradient 0 (v : Wkp μ V 2 1)) (hD.toLp _) :=
    (hg.congr_ae hgv.symm).congr_ae_deriv hD.coeFn_toLp.symm
  refine ⟨Wkp.mk 0 (v : Wkp μ V 2 1) (hD.toLp _) hh, ?_, ?_⟩
  · have e2 : Wkp.value 2 (Wkp.mk 0 (v : Wkp μ V 2 1) (hD.toLp _) hh) = Wkp.value 1 (v : Wkp μ V 2 1) :=
      Wkp.value_mk 0 _ _ hh
    have e4' : Wkp.value 1 (v : Wkp μ V 2 1) = W1p.value v := Wkp.value_one v
    have e4 : (Wkp.value 1 (v : Wkp μ V 2 1) : X → ℝ) = (W1p.value v : X → ℝ) :=
      congrArg (fun f : Lp ℝ 2 (μ.restrict (V : Set X)) => (f : X → ℝ)) e4'
    have e5 : (Wkp.value 2 (Wkp.mk 0 (v : Wkp μ V 2 1) (hD.toLp _) hh) : X → ℝ) =
        (W1p.value v : X → ℝ) :=
      (congrArg (fun f : Lp ℝ 2 (μ.restrict (V : Set X)) => (f : X → ℝ)) e2).trans e4
    rw [e5]
    exact hv1
  · have e3 : Wkp.iteratedGradient 1 (Wkp.mk 0 (v : Wkp μ V 2 1) (hD.toLp _) hh) = hD.toLp _ :=
      Wkp.iteratedGradient_mk 0 _ _ hh
    rw [e3]
    exact hD.coeFn_toLp

end Generic

variable {n : ℕ}

theorem memLp_restrict_of_l2loc {F : Type*} [NormedAddCommGroup F] {U : Opens (E n)} {g : E n → F}
    (hg : L2Loc (U : Set (E n)) g) {V : Opens (E n)} (hc : IsCompact (closure (V : Set (E n))))
    (hcl : closure (V : Set (E n)) ⊆ U) : MemLp g 2 (volume.restrict (V : Set (E n))) :=
  (hg _ hcl hc).mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- Glue: a complex `H²_loc` jet, composed with a real functional `s`, is `W^{2,2}` on a
relatively compact open `V ⋐ U`, with the Hessian field `hessFn s D2u`. -/
theorem exists_wkp_comp (s : ℂ →L[ℝ] ℝ) {U : Opens (E n)} {u : E n → ℂ}
    {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ} (h : H2Loc U u Du D2u)
    {V : Opens (E n)} (hc : IsCompact (closure (V : Set (E n))))
    (hcl : closure (V : Set (E n)) ⊆ U) :
    ∃ w : Wkp (volume : Measure (E n)) V 2 2,
      (Wkp.value 2 w : E n → ℝ) =ᵐ[volume.restrict (V : Set (E n))] (fun x => s (u x)) ∧
      (Wkp.iteratedGradient 1 w : E n → E n →L[ℝ] E n) =ᵐ[volume.restrict (V : Set (E n))]
        (fun x => hessFn (X := E n) s (D2u x)) := by
  obtain ⟨⟨hu2, hDu2, hwu⟩, hD22, hwD⟩ := h
  have hVU : V ≤ U := subset_closure.trans hcl
  exact exists_wkp_comp_generic s (memLp_restrict_of_l2loc hu2 hc hcl)
    (memLp_restrict_of_l2loc hDu2 hc hcl) (memLp_restrict_of_l2loc hD22 hc hcl)
    (hwu.mono hVU) (hwD.mono hVU)

end LocalCalderon.Thm21.GK0
