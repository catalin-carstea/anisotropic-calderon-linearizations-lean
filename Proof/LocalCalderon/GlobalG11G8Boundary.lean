module

-- Adapted from writers/global-g8-2/Proof/LocalCalderon/GlobalG8Boundary.lean (anisotropic-calderon-linearizations)
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Regularity
public import TauCeti.Analysis.Sobolev.W1p.HyperplaneReflection
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Regularity.Hessian.Freezing
import TauCeti.Analysis.Sobolev.Wkp.Extension
public import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.Normed.Operator.LinearIsometry
import TauCeti.MeasureTheory.Function.Lp.Dilation
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Linear
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.IntegrabilityGain
public import TauCeti.Analysis.Sobolev.W1p.Localization
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
import Mathlib
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
-- Adapted from TauCeti/Analysis/PDE/Regularity/Hessian/HalfSpace/IntegrabilityGain.lean (Tau Ceti)
namespace LocalCalderon.G8
open TauCeti _root_.MeasureTheory Set TopologicalSpace
open Metric Filter
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
def reflectCoeff (a : ℝ)
    (b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) (x : WithLp 2 (ℝ × E)) :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
  ContinuousLinearMap.id ℝ _ +
    (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator
      (fun y => b y - ContinuousLinearMap.id ℝ _) x +
    (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator
        (fun y => b y - ContinuousLinearMap.id ℝ _) (normalReflection E a x) ∘L
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trace pairing is invariant under conjugating both factors by the linear normal
reflection: `tr ((R ∘ B ∘ R) ∘ (R ∘ D ∘ R)) = tr (B ∘ D)`. -/
theorem traceCLM_normalLinearReflection_conj_comp
    (B D : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :
    traceCLM ℝ (WithLp 2 (ℝ × E))
        (((normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L B ∘L
            (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) ∘L
          ((normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L D ∘L
            (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)))) =
      traceCLM ℝ (WithLp 2 (ℝ × E)) (B ∘L D) := by
  have hRR : ((normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L B ∘L
          (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) ∘L
        ((normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L D ∘L
          (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) =
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L (B ∘L D) ∘L
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) := by
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)),
      normalLinearReflection_comp_normalLinearReflection, ContinuousLinearMap.id_comp]
  rw [hRR, ContinuousLinearMap.traceCLM_comp_comp_of_comp_eq_id
    normalLinearReflection_comp_normalLinearReflection]

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the half-space the reflected coefficient is the coefficient itself. -/
theorem reflectCoeff_of_mem {a : ℝ}
    (b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) :
    reflectCoeff a b x = b x := by
  rw [reflectCoeff, indicator_of_mem hx,
    indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx), ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, add_zero, add_sub_cancel]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Below the boundary hyperplane the reflected coefficient is `R ∘ b(ρ x) ∘ R`. -/
theorem reflectCoeff_of_mem_normalReflection {a : ℝ}
    (b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) {x : WithLp 2 (ℝ × E)}
    (hx : x ∉ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))
    (hρx : normalReflection E a x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) :
    reflectCoeff a b x =
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
        b (normalReflection E a x) ∘L
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) := by
  rw [reflectCoeff, indicator_of_notMem hx, indicator_of_mem hρx, add_zero,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.id_comp,
    normalLinearReflection_comp_normalLinearReflection, add_sub_cancel]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Off the half-space and its reflection, the reflected coefficient is the identity. -/
theorem reflectCoeff_of_notMem {a : ℝ}
    (b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) {x : WithLp 2 (ℝ × E)}
    (hx : x ∉ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))))
    (hρx : normalReflection E a x ∉ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))) :
    reflectCoeff a b x = ContinuousLinearMap.id ℝ _ := by
  rw [reflectCoeff, indicator_of_notMem hx, indicator_of_notMem hρx,
    ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero, add_zero]

/-- The reflected coefficient is measurable when `b` is measurable on the half-space. -/
theorem aestronglyMeasurable_reflectCoeff {a : ℝ}
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hb : AEStronglyMeasurable b
      ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a))) :
    AEStronglyMeasurable (reflectCoeff a b) volume := by
  have hc : AEStronglyMeasurable ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator
      fun y => b y - ContinuousLinearMap.id ℝ _) volume :=
    (aestronglyMeasurable_indicator_iff (normalHalfSpace (E := E) a).isOpen.measurableSet).2
      (hb.sub aestronglyMeasurable_const)
  have hconj : Continuous fun M : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) =>
      (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L M ∘L
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact (aestronglyMeasurable_const.add hc).add (hconj.comp_aestronglyMeasurable
    (hc.comp_measurePreserving (measurePreserving_normalReflection a)))

/-- If `b` is within `δ` of the identity almost everywhere on the half-space, so is its odd
reflection almost everywhere on the whole space. -/
theorem ae_norm_reflectCoeff_sub_id_le {a δ : ℝ} (hδ : 0 ≤ δ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hbδ : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
      ‖b x - ContinuousLinearMap.id ℝ _‖ ≤ δ) :
    ∀ᵐ x ∂volume, ‖reflectCoeff a b x - ContinuousLinearMap.id ℝ _‖ ≤ δ := by
  have hS := (normalHalfSpace (E := E) a).isOpen.measurableSet
  have hb := (ae_restrict_iff' hS).1 hbδ
  filter_upwards [hb, (measurePreserving_normalReflection a).quasiMeasurePreserving.ae hb]
    with x h₁ h₂
  by_cases hx : x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  · rw [reflectCoeff_of_mem b hx]
    exact h₁ hx
  · by_cases hρx : normalReflection E a x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
    · have h := (normalLinearReflection E).norm_comp_comp_symm_sub_id (b (normalReflection E a x))
      rw [normalLinearReflection_symm] at h
      rw [reflectCoeff_of_mem_normalReflection b hx hρx, h]
      exact h₂ hρx
    · rw [reflectCoeff_of_notMem b hx hρx, sub_self, ContinuousLinearMap.opNorm_zero]
      exact hδ

/-- **The reflected equation.** If `tr (b D²u) = f` almost everywhere on the half-space and `D` is
the odd reflection `D²u(x) - R ∘ D²u(ρ x) ∘ R` of the weak Hessian of `u`, then
`tr (b' D) = f'` almost everywhere, where `b'` is the reflected coefficient and `f'` is the odd
reflection `f(x) - f(ρ x)` of `f`, both extended by zero off the half-space. -/
theorem ae_traceCLM_reflectCoeff_comp_eq {a : ℝ}
    {b D G : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {f : WithLp 2 (ℝ × E) → ℝ}
    (htr : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (b x ∘L G x) = f x)
    (hD : D =ᵐ[volume] fun x =>
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator G x -
        (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
          (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator G
            (normalReflection E a x) ∘L
          (normalLinearReflection E : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))) :
    ∀ᵐ x ∂volume, traceCLM ℝ (WithLp 2 (ℝ × E)) (reflectCoeff a b x ∘L D x) =
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f x -
        (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))).indicator f
          (normalReflection E a x) := by
  set S : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  have ht := (ae_restrict_iff' (normalHalfSpace (E := E) a).isOpen.measurableSet).1 htr
  filter_upwards [hD, ht, (measurePreserving_normalReflection a).quasiMeasurePreserving.ae ht]
    with x hDx h₁ h₂
  rw [hDx]
  by_cases hx : x ∈ S
  · -- `ρ` maps `H` off itself.
    have hρx : normalReflection E a x ∉ S := normalReflection_notMem_normalHalfSpace hx
    simp only [reflectCoeff_of_mem b hx, indicator_of_mem hx, indicator_of_notMem hρx,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero, h₁ hx]
  · by_cases hρx : normalReflection E a x ∈ S
    · simp only [reflectCoeff_of_mem_normalReflection b hx hρx, indicator_of_notMem hx,
        indicator_of_mem hρx, zero_sub, ContinuousLinearMap.comp_neg, map_neg,
        traceCLM_normalLinearReflection_conj_comp, h₂ hρx]
    · simp only [reflectCoeff_of_notMem b hx hρx, indicator_of_notMem hx, indicator_of_notMem hρx,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, sub_zero, map_zero]

/-- The half-space is `{x | a < ⟪x, (1,0)⟫}`. -/
theorem mem_normalHalfSpace_iff_inner (a : ℝ) (x : WithLp 2 (ℝ × E)) :
    x ∈ normalHalfSpace (E := E) a ↔
      a < ⟪x, (WithLp.toLp 2 ((1 : ℝ), (0 : E)) : WithLp 2 (ℝ × E))⟫_ℝ := by
  simp [mem_normalHalfSpace, WithLp.prod_inner_apply]

/-- **Integrability gain on a half-space with retention of the zero boundary condition
(coefficients close to the identity).** As Tau Ceti's
`exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_id_le_of_normalHalfSpace`, with the extra
conclusion that the first-order part of the output lies in `W^{1,r}_0(H)`. -/
theorem gain_id
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hr : 1 < r) (hr_top : r ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)},
      AEStronglyMeasurable b
        ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
      (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
        ‖b x - ContinuousLinearMap.id ℝ _‖ ≤ δ) →
      ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2)
        {f : WithLp 2 (ℝ × E) → ℝ},
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace a) p →
        MemLp f r ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
        MemLp (Wkp.value 2 u : WithLp 2 (ℝ × E) → ℝ) r
          ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
        (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
          traceCLM ℝ (WithLp 2 (ℝ × E)) (b x ∘L Wkp.iteratedGradient 1 u x) = f x) →
        ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) r 2,
          Wkp.firstOrder 1 v ∈ w1p0Submodule volume (normalHalfSpace a) r ∧
          (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
              =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
            Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
              =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, hgain⟩ :=
    exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_norm_sub_id_le
      (E := WithLp 2 (ℝ × E)) hp hp_top hr hr_top
  refine ⟨δ, hδ, fun a {b} hb hbδ u {f} hu hf hur htr => ?_⟩
  set S : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E)))
  have hS : MeasurableSet S := (normalHalfSpace (E := E) a).isOpen.measurableSet
  have hρ := measurePreserving_normalReflection (E := E) a
  obtain ⟨w, hwv, hwD⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection u hu
  have hfS : MemLp (S.indicator f) r volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hf
  have huS : MemLp (S.indicator (Wkp.value 2 u : WithLp 2 (ℝ × E) → ℝ)) r volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hur
  obtain ⟨v₀, hv₀, -⟩ := hgain (reflectCoeff a b) (aestronglyMeasurable_reflectCoeff hb)
    (ae_norm_reflectCoeff_sub_id_le hδ.le hbδ) w _ (hfS.sub (hfS.comp_measurePreserving hρ))
    ((huS.sub (huS.comp_measurePreserving hρ)).ae_eq hwv.symm)
    ((ae_traceCLM_reflectCoeff_comp_eq htr hwD).mono fun x hx => by rwa [← traceCLM_apply])
  have hle : normalHalfSpace (E := E) a ≤ ⊤ := le_top
  have hv : (Wkp.value 2 (Wkp.restrictL hle 2 v₀) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict S] Wkp.value 2 u := by
    filter_upwards [Wkp.value_restrictL_ae hle 2 v₀, ae_restrict_of_ae hv₀,
      ae_restrict_of_ae hwv, ae_restrict_mem hS] with x h₁ h₂ h₃ hx
    rw [h₁, h₂, h₃, indicator_of_mem hx,
      indicator_of_notMem (normalReflection_notMem_normalHalfSpace hx), sub_zero]
  -- oddness of the whole-space output
  have h1 : (W1p.value (Wkp.firstOrder 1 v₀) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E)))] Wkp.value 2 w := by
    rw [Wkp.value_firstOrder]; exact hv₀
  have hodd : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))),
      W1p.value (Wkp.firstOrder 1 v₀) (hyperplaneReflection
        (WithLp.toLp 2 ((1 : ℝ), (0 : E)) : WithLp 2 (ℝ × E)) a x) =
        -W1p.value (Wkp.firstOrder 1 v₀) x := by
    filter_upwards [h1, hρ.quasiMeasurePreserving.ae h1, hwv,
      hρ.quasiMeasurePreserving.ae hwv] with x e1 e2 e3 e4
    rw [← normalReflection_eq_hyperplaneReflection]
    rw [e2, e1, e4, e3, normalReflection_normalReflection]
    ring
  have hodd' := W1p.restrictL_mem_w1p0Submodule_of_odd (H := normalHalfSpace (E := E) a)
    (c := a) hr_top (mem_normalHalfSpace_iff_inner a) (Wkp.firstOrder 1 v₀) hodd
  refine ⟨Wkp.restrictL hle 2 v₀, Wkp.firstOrder_mem_w1p0Submodule_of_value_ae_eq hodd' ?_, hv,
    Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hv⟩
  refine (W1p.value_restrictL_ae le_top _).trans ?_
  rw [Wkp.value_firstOrder]
  exact (Wkp.value_restrictL_ae hle 2 v₀).symm

/-- **Integrability gain on a half-space for a frozen elliptic coefficient, with retention of the
zero boundary condition.** As Tau Ceti's
`exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_norm_sub_le_of_normalHalfSpace`, with the extra
conclusion that the first-order part of the output lies in `W^{1,r}_0(H)`. -/
theorem gain_frozen
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hr : 1 < r) (hr_top : r ≠ ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) {A : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)} {lam : ℝ},
      0 < lam → (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A ξ, ξ⟫_ℝ) →
      ∀ {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)},
      AEStronglyMeasurable b
        ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
      (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
        ‖b x - A‖ ≤ δ * lam) →
      ∀ (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2)
        {f : WithLp 2 (ℝ × E) → ℝ},
        Wkp.firstOrder 1 u ∈ w1p0Submodule volume (normalHalfSpace a) p →
        MemLp f r ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
        MemLp (Wkp.value 2 u : WithLp 2 (ℝ × E) → ℝ) r
          ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) →
        (∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a),
          traceCLM ℝ (WithLp 2 (ℝ × E)) (b x ∘L Wkp.iteratedGradient 1 u x) = f x) →
        ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) r 2,
          Wkp.firstOrder 1 v ∈ w1p0Submodule volume (normalHalfSpace a) r ∧
          (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
              =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
            Wkp.value 2 u ∧
          (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
              =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
            Wkp.iteratedGradient 1 u := by
  obtain ⟨δ, hδ, hid⟩ := gain_id (E := E) hp hp_top hr hr_top
  refine ⟨δ, hδ, fun a {A lam} hlam hA {b} hb hbA u {f} hu hf hur htr => ?_⟩
  obtain ⟨e, c, hee, he, hH⟩ := exists_continuousLinearEquiv_preimage_normalHalfSpace hlam hA
  have hq := e.quasiMeasurePreserving_restrict (volume : Measure (WithLp 2 (ℝ × E)))
    ((mapsTo_preimage e _).mono_left (hH a).subset)
  have hMN : (e : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
      (e.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) = ContinuousLinearMap.id ℝ _ := by
    ext x; simp
  obtain ⟨w, hwv, hwD, hw0⟩ := Wkp.exists_value_ae_eq_comp_continuousLinearEquiv e (hH a) u
  obtain ⟨v', hv'0, hv', -⟩ := hid (a / c)
    (b := fun y => (e.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) ∘L
      ((2⁻¹ : ℝ) • (b (e y) + (b (e y)).adjoint)) ∘L
        (e.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).adjoint)
    ((ContinuousLinearMap.continuous_conj_symmPart _).comp_aestronglyMeasurable
      (hb.comp_quasiMeasurePreserving hq))
    (by
      filter_upwards [hq.ae hbA] with y hy
      exact ContinuousLinearMap.norm_conj_symmPart_sub_id_le_of_norm_sub_le hlam e hee he hy)
    w (hw0 hu) (hH a ▸ hf.comp_continuousLinearEquiv_restrict_preimage e)
    ((hH a ▸ hur.comp_continuousLinearEquiv_restrict_preimage e).ae_eq hwv.symm)
    (by
      filter_upwards [hwD, hq.ae (Wkp.adjoint_iteratedGradient_one_ae_eq u), hq.ae htr]
        with y h₁ h₂ h₃
      rw [h₁, ContinuousLinearMap.traceCLM_conj_symmPart_comp_of_comp_eq_id hMN _ _ h₂, h₃])
  have hWU : ((normalHalfSpace (E := E) a : Opens _) : Set (WithLp 2 (ℝ × E))) =
      e.symm ⁻¹' ((normalHalfSpace (E := E) (a / c) : Opens _) : Set (WithLp 2 (ℝ × E))) := by
    rw [hH a, ← preimage_comp]
    ext x
    simp
  obtain ⟨v, hv, -, hv0⟩ := Wkp.exists_value_ae_eq_comp_continuousLinearEquiv e.symm hWU v'
  have hq' := e.symm.quasiMeasurePreserving_restrict (volume : Measure (WithLp 2 (ℝ × E)))
    ((mapsTo_preimage e.symm _).mono_left hWU.subset)
  have hvu : (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
        Wkp.value 2 u := by
    filter_upwards [hv, hq'.ae (hv'.trans hwv)] with y h₁ h₂
    rw [h₁, h₂]
    simp
  exact ⟨v, hv0 hv'0, hvu, Wkp.iteratedGradient_ae_eq_of_value_ae_eq 1 hvu⟩


/-- Bounds for a smooth compactly supported function and its gradient. -/
theorem exists_bounds {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {ψ : F → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x, |ψ x| ≤ M) ∧ ∀ x, ‖∇ ψ x‖ ≤ M := by
  obtain ⟨M₁, h₁⟩ := hc.exists_bound_of_continuous hψ.continuous
  obtain ⟨M₂, h₂⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hψ.continuous_fderiv (by simp))
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun x => ?_, fun x => ?_⟩
  · calc |ψ x| = ‖ψ x‖ := (Real.norm_eq_abs _).symm
      _ ≤ M₁ := h₁ x
      _ ≤ _ := (le_max_left _ _).trans (le_max_left _ _)
  · have : ‖∇ ψ x‖ = ‖fderiv ℝ ψ x‖ := by
      simp [gradient]
    rw [this]
    exact (h₂ x).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- **The cutoff of `u`, extended by zero to the half-space.** Let `Ω ∩ U = H ∩ U`, let `K ⊆ U` be
compact, and let `ζ` be smooth with compact support in `K`. If `ψ u ∈ W^{1,p}_0(Ω)` for every
smooth `ψ` compactly supported in `U`, some `W ∈ W^{2,p}(H)`, with first-order part in
`W^{1,p}_0(H)`, has value `1_Ω ζ u` and weak Hessian `1_Ω (ζ D²u + T)` on `H`, where `T` is the
Leibniz remainder; the remainder is measurable on `Ω`. -/
theorem exists_wkp_normalHalfSpace_value_ae_eq_indicator_mul {a : ℝ}
    {Omega U : Opens (WithLp 2 (ℝ × E))}
    (hΩU : (Omega : Set (WithLp 2 (ℝ × E))) ∩ U =
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U)
    {K : Set (WithLp 2 (ℝ × E))} (hK : IsCompact K) (hKU : K ⊆ U) {zeta : WithLp 2 (ℝ × E) → ℝ}
    (hzeta : ContDiff ℝ ∞ zeta) (hcpt : HasCompactSupport zeta) (htsK : tsupport zeta ⊆ K)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
    (hu0 : ∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
        W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
          fun x => ψ x * Wkp.value 2 u x) :
    ∃ W : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace a) p 2,
      Wkp.firstOrder 1 W ∈ w1p0Submodule volume (normalHalfSpace a) p ∧
      (Wkp.value 2 W : WithLp 2 (ℝ × E) → ℝ)
          =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
        (Omega : Set (WithLp 2 (ℝ × E))).indicator (fun x => zeta x * Wkp.value 2 u x) ∧
      (Wkp.iteratedGradient 1 W : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E))
          =ᵐ[(volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)]
        (Omega : Set (WithLp 2 (ℝ × E))).indicator (fun x => zeta x • Wkp.iteratedGradient 1 u x +
          leibnizRemainder zeta (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x)
            (Wkp.value 2 u x) x) ∧
      AEStronglyMeasurable (fun x => leibnizRemainder zeta
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x) (Wkp.value 2 u x) x)
        (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) := by
  have hΩm : MeasurableSet (Omega : Set (WithLp 2 (ℝ × E))) := Omega.isOpen.measurableSet
  -- The cutoff `w = ζ u`, with zero boundary values and weak Hessian `ζ D²u + T`.
  obtain ⟨w, hwv⟩ := Wkp.exists_value_ae_eq_mul_of_hasCompactSupport 2 hzeta hcpt u
  have hwD := Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul hzeta hwv
  have hwK : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      x ∉ K → Wkp.value 2 w x = 0 := by
    filter_upwards [hwv] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport fun h => hxK (htsK h), zero_mul]
  obtain ⟨v, hv⟩ := hu0 zeta hzeta hcpt (htsK.trans hKU)
  -- Its extension `W` by zero to `H` has zero boundary values on `∂H`.
  obtain ⟨W, hW0, hW, hWD⟩ := Wkp.exists_value_ae_eq_indicator_of_inter_eq_of_isCompact hΩU hK hKU
    (Wkp.firstOrder_mem_w1p0Submodule_of_value_ae_eq v.property (hv.trans hwv.symm)) hwK
  refine ⟨W, hW0, ?_, ?_, Wkp.aestronglyMeasurable_leibnizRemainder_of_value_ae_eq_mul hzeta hwv⟩
  · filter_upwards [hW, ae_restrict_of_ae ((ae_restrict_iff' hΩm).1 hwv)] with x h₁ h₂
    by_cases hx : x ∈ (Omega : Set (WithLp 2 (ℝ × E)))
    · rw [h₁, indicator_of_mem hx, indicator_of_mem hx, h₂ hx]
    · rw [h₁, indicator_of_notMem hx, indicator_of_notMem hx]
  · filter_upwards [hWD, ae_restrict_of_ae ((ae_restrict_iff' hΩm).1 hwD)] with x h₁ h₂
    by_cases hx : x ∈ (Omega : Set (WithLp 2 (ℝ × E)))
    · rw [h₁, indicator_of_mem hx, indicator_of_mem hx, h₂ hx]
    · rw [h₁, indicator_of_notMem hx, indicator_of_notMem hx]

/-- **`W^{2,q}` regularity near a flat boundary portion for continuous principal coefficients**
(Gilbarg–Trudinger, Lemma 9.16). Let `1 < p, q < ∞`, let `H = {x | a < x.fst}` be a half-space of
`ℝ × E`, and let `Ω` and `U` be open with `Ω ∩ U = H ∩ U`. Let `A` be a field of endomorphisms of
`ℝ × E`, measurable on `Ω`, and let `x₀ ∈ U` be a point at which `A` is continuous within `Ω` and,
if `x₀` lies in the closure of `Ω`, elliptic: `λ ‖ξ‖² ≤ ⟪A x₀ ξ, ξ⟫` for some `λ > 0`. Let
`u ∈ W^{2,p}(Ω)` vanish on the flat boundary
portion, in the sense that `ψ u ∈ W^{1,p}_0(Ω)` for every smooth `ψ` compactly supported in `U`,
and solve `tr (A D²u) = f` almost everywhere on `Ω`, where `f`, the value of `u` and its weak
gradient `∇u = TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)` lie in `L^q(Ω)`.
Then there is a ball `B(x₀, ρ) ⊆ U` such that `u` lies in `W^{2,q}(Ω ∩ B(x₀, ρ))`: some element `v`
of that space has the value and the weak Hessian of `u` there.

The point `x₀` may lie on the boundary hyperplane, and `A x₀` is then the boundary value of `A`.
No relation between `p` and `q` is assumed, `A` need not be symmetric, and nothing is assumed
about `∂Ω` outside `U`. -/
theorem regularity_boundary
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) (a : ℝ)
    {Omega U : Opens (WithLp 2 (ℝ × E))}
    (hΩU : (Omega : Set (WithLp 2 (ℝ × E))) ∩ U =
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ U) (hcont : ContinuousWithinAt A Omega x₀)
    (hell : x₀ ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x₀ ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2) {f : WithLp 2 (ℝ × E) → ℝ}
    (hu0 : ∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
        W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
          fun x => ψ x * Wkp.value 2 u x)
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (htr : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) = f x) :
    ∃ ρ > 0, ball x₀ ρ ⊆ U ∧
      ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) q 2,
        (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict
            ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
              Set (WithLp 2 (ℝ × E)))]
          Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
            =ᵐ[volume.restrict
              ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
                Set (WithLp 2 (ℝ × E)))]
          Wkp.iteratedGradient 1 u ∧
        ∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ ball x₀ ρ →
          ∃ w : W1p0 (volume : Measure (WithLp 2 (ℝ × E)))
              (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) q,
            W1p.value (w : W1p volume
                (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) q)
              =ᵐ[volume.restrict
                ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
                  Set (WithLp 2 (ℝ × E)))]
              fun x => ψ x * Wkp.value 2 v x := by
  obtain ⟨δ, hδ, hgain⟩ :=
    gain_frozen (E := E) hp hp_top hq hq_top
  -- Freeze the coefficient at `A₀`, within `δ λ` of `A` on `Ω ∩ B(x₀, 3ρ)`.
  obtain ⟨A₀, lam, hlam, hA₀, ρ₀, hρ₀, hρ₀U, hosc₀⟩ :=
    exists_ball_subset_forall_norm_sub_le U.isOpen hx₀ hcont hell hδ
  set ρ := ρ₀ / 3 with hρ_def
  have hρ : 0 < ρ := by positivity
  set K := closedBall x₀ (2 * ρ)
  have hKρ₀ : K ⊆ ball x₀ ρ₀ := closedBall_subset_ball (by linarith)
  have hKU : K ⊆ U := hKρ₀.trans hρ₀U
  have hKc : IsCompact K := isCompact_closedBall x₀ (2 * ρ)
  have hΩm : MeasurableSet (Omega : Set (WithLp 2 (ℝ × E))) := Omega.isOpen.measurableSet
  have hBK : ball x₀ ρ ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : ρ ≤ 2 * ρ))
  -- A cutoff `ζ`, equal to `1` on `closedBall x₀ ρ` and supported in `B(x₀, 2ρ) ⊆ K`.
  obtain ⟨zeta, hzeta, -, hone, hcpt, hts⟩ :=
    (isCompact_closedBall x₀ ρ).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (by linarith : ρ < 2 * ρ))
  have htsK : tsupport zeta ⊆ K := hts.trans ball_subset_closedBall
  have hzetaTop : MemLp zeta ∞ volume := hzeta.continuous.memLp_top_of_hasCompactSupport hcpt _
  -- The cutoff `ζ u`, extended by zero to `H`, solves `tr (Ã D²W) = G` on `H` with
  -- `Ã = A₀ + 1_{Ω ∩ K} (A - A₀)` within `δ λ` of `A₀` and `G = 1_{Ω ∩ K} (ζ f + tr (A T))`.
  obtain ⟨W, hW0, hWv, hWD, hR⟩ :=
    exists_wkp_normalHalfSpace_value_ae_eq_indicator_mul hΩU hKc hKU hzeta hcpt htsK u hu0
  obtain ⟨hb, hbδ⟩ := aestronglyMeasurable_add_indicator_sub_and_norm_sub_le
    (hΩm.inter hKc.measurableSet) (hA.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
    (mul_pos hδ hlam).le fun x hx => hosc₀ x hx.1 (hKρ₀ hx.2)
  have hG := memLp_indicator_mul_add_traceCLM_comp_leibnizRemainder hKc hzeta hzetaTop hA
    (Λ := ‖A₀‖ + δ * lam)
    (fun x hx => (norm_le_norm_add_norm_sub' (A x) A₀).trans
      (by linarith [hosc₀ x hx.1 (hKρ₀ hx.2)]))
    u hf huq hgq hR
  have hWq : MemLp (Wkp.value 2 W : WithLp 2 (ℝ × E) → ℝ) q
      ((volume : Measure (WithLp 2 (ℝ × E))).restrict (normalHalfSpace (E := E) a)) :=
    (((memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2
      ((hzetaTop.restrict _).fun_mul huq)).restrict _).ae_eq hWv.symm
  -- The half-space integrability gain for `W`.
  obtain ⟨V, hV0, hV, -⟩ := hgain a hlam hA₀ hb.restrict (ae_of_all _ hbδ) W hW0 (hG.restrict _) hWq
    (ae_traceCLM_comp_eq_indicator_of_eqOn htsK
      (fun x hx ↦ by rw [indicator_of_mem hx, add_sub_cancel])
      (ae_restrict_of_ae ((ae_restrict_iff' hΩm).1 htr)) hWD)
  -- On `Ω ∩ B(x₀, ρ) ⊆ H`, where `ζ = 1`, the value of `W` is that of `u`.
  set B : Opens (WithLp 2 (ℝ × E)) := Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩
  have hBH : B ≤ normalHalfSpace (E := E) a := fun x hx =>
    ((hΩU ▸ ⟨hx.1, hKU (hBK hx.2)⟩ :
      x ∈ (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U)).1
  have hval : (Wkp.value 2 V : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (B : Set (WithLp 2 (ℝ × E)))] Wkp.value 2 u := by
    filter_upwards [ae_mono (Measure.restrict_mono hBH le_rfl) (hV.trans hWv),
      ae_restrict_mem B.isOpen.measurableSet] with x h hx
    rw [h, indicator_of_mem hx.1, interior_subset (hone (ball_subset_closedBall hx.2)), one_mul]
  have hBeq : B = normalHalfSpace (E := E) a ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ := by
    refine SetLike.ext fun x => ?_
    have hx := Set.ext_iff.1 hΩU x
    have hb : x ∈ ball x₀ ρ → x ∈ U := fun h => hKU (hBK h)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(hx.1 ⟨h1, hb h2⟩).1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(hx.2 ⟨h1, hb h2⟩).1, h2⟩
  refine ⟨ρ, hρ, hBK.trans hKU, Wkp.restrictL hBH 2 V, (Wkp.value_restrictL_ae hBH 2 V).trans hval,
    Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq hBH inf_le_left 1 hval, ?_⟩
  intro ψ hψ hψc hψs
  obtain ⟨M, hM, hψM, hgM⟩ := exists_bounds hψ hψc
  have hg := W1p.contDiffSMul_mem_w1p0Submodule (Omega := normalHalfSpace (E := E) a)
    (mu := (volume : Measure (WithLp 2 (ℝ × E)))) hψ hM (fun x _ => hψM x) (fun x _ => hgM x) hV0
  have hg0 : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))).restrict
      (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))), x ∉ tsupport ψ →
      W1p.value (W1p.contDiffSMul ψ hψ hM (fun x _ => hψM x) (fun x _ => hgM x)
        (Wkp.firstOrder 1 V)) x = 0 := by
    filter_upwards [W1p.value_contDiffSMul_ae hψ hM (fun x _ => hψM x) (fun x _ => hgM x)
      (Wkp.firstOrder 1 V)] with x hx hxK
    rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul]
  have hg' := W1p.restrictL_mem_w1p0Submodule_of_isCompact
    (V := (⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E)))) hψc.isCompact hψs hg hg0
  have key : ∀ B' : Opens (WithLp 2 (ℝ × E)),
      B' = normalHalfSpace (E := E) a ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ →
      ∀ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) B' q 2,
        (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (B' : Set (WithLp 2 (ℝ × E)))]
          Wkp.value 2 V →
        ∃ w : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) B' q,
          W1p.value (w : W1p volume B' q) =ᵐ[volume.restrict (B' : Set (WithLp 2 (ℝ × E)))]
            fun x => ψ x * Wkp.value 2 v x := by
    intro B' hB' v hv
    subst hB'
    refine ⟨⟨_, hg'⟩, ?_⟩
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (inf_le_left : normalHalfSpace (E := E) a ⊓
        (⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) ≤ _))
      (W1p.value_contDiffSMul_ae hψ hM (fun x _ => hψM x) (fun x _ => hgM x)
        (Wkp.firstOrder 1 V))
    simp only [Wkp.value_firstOrder] at h2
    filter_upwards [W1p.value_restrictL_ae (inf_le_left : normalHalfSpace (E := E) a ⊓
        (⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) ≤ _) (W1p.contDiffSMul ψ hψ hM
          (fun x _ => hψM x) (fun x _ => hgM x) (Wkp.firstOrder 1 V)), h2, hv] with x h1 h2 h3
    show W1p.value (W1p.restrictL _ _) x = _
    rw [h1, h2, h3, smul_eq_mul]
  exact key B hBeq _ (Wkp.value_restrictL_ae hBH 2 V)

end LocalCalderon.G8
