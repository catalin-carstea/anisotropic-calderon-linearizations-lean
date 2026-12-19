module

public import Proof.LocalCalderon.GreenWkpGlue
public import Proof.LocalCalderon.GreenWkpBootstrap
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Embedding
public import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
import Mathlib

/-! Abstract (coordinate-free) Sobolev lemmas used for the `L^p` gain: identification of the
Hessian of a `Wkp` representative, and interior embedding into `L^q` on relatively compact
open subsets. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory TopologicalSpace TauCeti Module
open scoped ENNReal NNReal InnerProductSpace

section Generic
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]

/-- A `Wkp` representative of `s ∘ u` has gradient `gradCLM s Du` and Hessian `hessFn s D2u`. -/
theorem wkp_derivs_of_value (s : ℂ →L[ℝ] ℝ) {V : Opens X} {q : ENNReal} [Fact (1 ≤ q)]
    {u : X → ℂ} {Du : X → X →L[ℝ] ℂ} {D2u : X → X →L[ℝ] X →L[ℝ] ℂ}
    (hwu : HasWeakFDerivOn μ V u Du) (hwD : HasWeakFDerivOn μ V Du D2u)
    (w : Wkp μ V q 2)
    (hw : (Wkp.value 2 w : X → ℝ) =ᵐ[μ.restrict (V : Set X)] fun x => s (u x)) :
    (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : X → X) =ᵐ[μ.restrict (V : Set X)]
        (fun x => gradCLM (X := X) s (Du x)) ∧
    (Wkp.iteratedGradient 1 w : X → X →L[ℝ] X) =ᵐ[μ.restrict (V : Set X)]
        (fun x => hessFn (X := X) s (D2u x)) := by
  have h1 : HasWeakFDerivOn μ V (Wkp.value 1 (Wkp.lowerOrder 1 w) : X → ℝ)
      (fun x => innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x)) :=
    Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 w)
  have e1 : (Wkp.value 1 (Wkp.lowerOrder 1 w) : X → ℝ) = (Wkp.value 2 w : X → ℝ) :=
    congrArg (fun f : Lp ℝ q (μ.restrict (V : Set X)) => (f : X → ℝ)) (Wkp.value_succ 1 w).symm
  have h1' : HasWeakFDerivOn μ V (fun x => s (u x))
      (fun x => innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x)) :=
    h1.congr_ae (by rw [e1]; exact hw)
  have h2 : HasWeakFDerivOn μ V (fun x => s (u x)) (fun x => s.comp (Du x)) := hwu.clm_comp s
  have hgr : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : X → X) =ᵐ[μ.restrict (V : Set X)]
      (fun x => gradCLM (X := X) s (Du x)) := by
    filter_upwards [h1'.ae_eq h2] with x hx
    have : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x : X) =
        (InnerProductSpace.toDual ℝ X).symm (innerSL ℝ (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) x)) := by
      apply ext_inner_right ℝ
      intro v
      rw [InnerProductSpace.toDual_symm_apply]
      simp
    rw [this, hx]
    rfl
  refine ⟨hgr, ?_⟩
  have h3 : HasWeakFDerivOn μ V (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w))
      (Wkp.iteratedGradient 1 w) := Wkp.hasWeakFDerivOn_iteratedGradient 0 w
  have h4 : HasWeakFDerivOn μ V (fun x => gradCLM (X := X) s (Du x))
      (fun x => hessFn (X := X) s (D2u x)) := hwD.clm_comp (gradCLM (X := X) s)
  exact (h3.congr_ae hgr).ae_eq h4

/-- Interior Sobolev embedding on relatively compact open subsets: a `W^{2,p}` function has value
and gradient in `L^q` there when `1/p - 1/q ≤ 1/dim`. -/
theorem emb_local [Nontrivial X] {Ω : Opens X} {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    [Fact (1 ≤ (q : ℝ≥0∞))] (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ X : ℝ)⁻¹)
    (w : Wkp μ Ω (p : ℝ≥0∞) 2) {V : Opens X} (hVc : IsCompact (closure (V : Set X)))
    (hVΩ : closure (V : Set X) ⊆ Ω) :
    MemLp (Wkp.value 2 w : X → ℝ) (q : ℝ≥0∞) (μ.restrict (V : Set X)) ∧
    MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) : X → X) (q : ℝ≥0∞)
      (μ.restrict (V : Set X)) := by
  have hVΩ' : V ≤ Ω := subset_closure.trans hVΩ
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_inv_sub_inv_le (μ := μ) hpq hgap hVc hVΩ
  obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_succ_of_ae_eq hVΩ' S hS 0
  exact ⟨(Lp.memLp (Wkp.value 1 (T w))).ae_eq (hT w).1,
    (Lp.memLp (Wkp.iteratedGradient 0 (T w))).ae_eq (hT w).2⟩

end Generic

end LocalCalderon.Thm21.GK0
