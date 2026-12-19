module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalT1SplitAux
public import Proof.LocalCalderon.GlobalT1Div
public import Proof.LocalCalderon.GlobalT1DivXuH1
import Mathlib

/-! # T1: `variation_split` -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter Finset
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon LocalCalderon.Global.T1Form

section Aux

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- The real part of a complex form, as a complex-valued form. -/
def realForm (Dw : Form n M) : Form n M := fun x =>
  Complex.ofRealCLM.comp ((Complex.reCLM).comp (Dw x))

theorem dPair_realForm (g : Metric n M) (Dw : Form n M) (v : M → ℝ) (x : M) :
    dPair g (realForm Dw) v x = ((dPair g (realForm Dw) v x).re : ℂ) := by
  have : dPair g (realForm Dw) v x = ((∑ i : Fin n, ∑ j : Fin n, (gram g x)⁻¹ i j *
      (Dw x (basisAt x i)).re * (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) v x (basisAt x j)) : ℝ) : ℂ) := by
    unfold dPair realForm
    push_cast
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Function.comp, Complex.ofRealCLM_apply, Complex.reCLM_apply]
    exact ((Complex.ofReal_mul _ _).trans (congrArg₂ _ (Complex.ofReal_mul _ _) rfl)).symm
  rw [this, Complex.ofReal_re]

theorem byParts_congr {D : Set (E n)} (hD : MeasurableSet D) {i : Fin n} {f f' g g' : E n → ℂ}
    (hf : ∀ y ∈ D, f y = f' y) (hg : g =ᵐ[volume.restrict D] g')
    (h : ByParts D i f g) : ByParts D i f' g' := by
  intro φ hφ hc hs
  have := h φ hφ hc hs
  have e1 : ∫ y in D, partialD i φ y • f' y = ∫ y in D, partialD i φ y • f y :=
    setIntegral_congr_fun hD (fun y hy => by simp only [hf y hy])
  rw [e1, this]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg] with y hy
  rw [hy]

end Aux

section Main

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

theorem contMDiff_innerGrad (g : Metric (m + 1) M) {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ v) :
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (innerGrad g u v) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  haveI := g.isContMDiffRiemannianBundle
  have h := (LocalCalderon.contMDiff_grad g hu).inner_bundle (LocalCalderon.contMDiff_grad g hv)
  exact h

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The variation split with the two Sobolev witnesses kept equal to the actual
directional derivatives along the gauge field. -/
theorem variation_split_field_aux {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ) {k : Tensor (m + 1) M}
    (hk : SymmetricL2 k) {X : ∀ x : M, TangentSpace (𝓡∂ (m + 1)) x} (hX : WeakGaugeBy g Γ k X)
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ v)
    (hus : Supported (n := m + 1) Γ u) (hvs : Supported (n := m + 1) Γ v) :
    ∃ Dw Dw' : Form (m + 1) M,
      H1Zero (fun x => (Xu u X x : ℂ)) Dw ∧ H1Zero (fun x => (Xu v X x : ℂ)) Dw' ∧
      ((∫ x, variation g k u v x ∂μ : ℝ) : ℂ) =
        -(∫ x, dPair g Dw v x ∂μ) - ∫ x, dPair g Dw' u x ∂μ := by
  classical
  haveI := hμ.isFiniteMeasure
  have hks := hk.1
  obtain ⟨D, Dw, Dw', hD, h1, h1', h2, h2'⟩ := exists_form_Xu_pair hX hu hv
  -- real forms
  have hd0 : ∀ p i, (fun y => realForm Dw ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
      =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
        cFormC (u ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i := by
    intro p i
    filter_upwards [h1 p i] with y hy
    simp only [realForm, ContinuousLinearMap.comp_apply, Function.comp, Complex.ofRealCLM_apply, Complex.reCLM_apply, hy, cFormC,
      Complex.ofReal_re]
  have hd0' : ∀ p i, (fun y => realForm Dw' ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
      =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
        cFormC (v ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i := by
    intro p i
    filter_upwards [h1' p i] with y hy
    simp only [realForm, ContinuousLinearMap.comp_apply, Function.comp, Complex.ofRealCLM_apply, Complex.reCLM_apply, hy, cFormC,
      Complex.ofReal_re]
  have hcd : ∀ (f : M → ℝ) (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) p i,
      ∀ᵐ y ∂volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target,
        cFormC (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i y =
          ((T1Div.dxu (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i y : ℝ) : ℂ) := by
    intro f hf p i
    exact ae_target_of_interior p (ae_restrict_of_forall_mem isOpen_interior.measurableSet
      fun y hy => by simp only [cFormC, cFormR_eq_dxu p _ _ _ i hy])
  have H1 : ∀ (f : M → ℝ) (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hfs : Supported (n := m + 1) Γ f)
      (Dg : Form (m + 1) M)
      (h1g : ∀ p i, (fun y => Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
        =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
          cFormC (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i)
      (h2g : ∀ p, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
          (fun y => ((Xu f X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℝ) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt (𝓡∂ (m + 1)) p).target i
          (fun y => ((Xu f X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℝ) : ℂ))
          (fun y => realForm Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i)))
      (hd : ∀ p i, (fun y => realForm Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
        =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
          cFormC (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i),
      H1Zero (fun x => ((Xu f X x : ℝ) : ℂ)) (realForm Dg) := by
    intro f hf hfs Dg h1g h2g hd p
    refine ⟨(h2g p).1, (h2g p).2, ?_⟩
    have hxh := T1Div.xu_h1Zero_chart p hΓ hf hfs (hD p).1 (hD p).2.1 (hD p).2.2.1
      (hD p).2.2.2.1
    refine byParts_congr (measurableSet_extChartAt_target p) ?_ ?_ hxh.2.2
    · intro y hy
      exact congrArg _ (T1Div.xu_eq_dr p hy f X)
    · have e1 : cFormC (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) 0
          =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
          fun y => ((T1Div.dxu (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) 0 y
            : ℝ) : ℂ) := hcd f hf p 0
      exact e1.symm.trans (hd p 0).symm
  have h2r : ∀ (f : M → ℝ) (Dg : Form (m + 1) M)
      (h1g : ∀ p i, (fun y => Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
        =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
          cFormC (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i)
      (hd : ∀ p i, (fun y => realForm Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
        =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
          cFormC (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i)
      (h2g : ∀ p, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
          (fun y => ((Xu f X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℝ) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt (𝓡∂ (m + 1)) p).target i
          (fun y => ((Xu f X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℝ) : ℂ))
          (fun y => Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))) (p : M),
      LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
          (fun y => ((Xu f X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℝ) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt (𝓡∂ (m + 1)) p).target i
          (fun y => ((Xu f X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℝ) : ℂ))
          (fun y => realForm Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i)) := by
    intro f Dg h1g hd h2g p
    refine ⟨(h2g p).1, fun i => ?_⟩
    have hdd := (h1g p i).trans (hd p i).symm
    exact ⟨localL2_congr_ae ((h2g p).2 i).1 hdd,
      ((h2g p).2 i).2.congr_ae_deriv
        (hdd.filter_mono (ae_mono (Measure.restrict_mono interior_subset le_rfl)))⟩
  have hH1 := H1 u hu hus Dw h1 (h2r u Dw h1 hd0 h2) hd0
  have hH1' := H1 v hv hvs Dw' h1' (h2r v Dw' h1' hd0' h2') hd0'
  -- integrability
  have hL : ∀ (f : M → ℝ) (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (Dg : Form (m + 1) M)
      (hd : ∀ p i, (fun y => realForm Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
        =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
          cFormC (f ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i) (p : M) (i : Fin (m + 1)),
      LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
        (fun y => realForm Dg ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i)) := by
    intro f hf Dg hd p i
    have := T1Div.localL2_ofReal (cFormR_L2 p (contDiffOn_read hf p) (components X p) (D p)
      (hD p).1 (hD p).2.1 i)
    exact localL2_congr_ae this (hd p i).symm
  have hvar : Integrable (fun x => variation g k u v x) μ :=
    (hμ.memLp_two_of_localL2 fun p => localL2_variation g hk hu hv p).integrable (by norm_num)
  have hdp : Integrable (fun x => dPair g (realForm Dw) v x) μ :=
    (hμ.memLp_two_of_localL2 fun p => localL2_dPair g hv p (hL u hu Dw hd0 p)).integrable
      (by norm_num)
  have hdp' : Integrable (fun x => dPair g (realForm Dw') u x) μ :=
    (hμ.memLp_two_of_localL2 fun p => localL2_dPair g hu p (hL v hv Dw' hd0' p)).integrable
      (by norm_num)
  have hdiv : ∫ x, (variation g k u v x + (dPair g (realForm Dw) v x).re
      + (dPair g (realForm Dw') u x).re) ∂μ = 0 := by
    refine T1Div.integral_div_eq_zero hμ (Φ := innerGrad g u v) (contMDiff_innerGrad g hu hv)
      (X := X) (F := fun x => variation g k u v x + (dPair g (realForm Dw) v x).re
        + (dPair g (realForm Dw') u x).re) fun p => ⟨D p, (hD p).1, fun a => (hD p).2.1 a a,
        (hD p).2.2.1, ?_⟩
    exact chart_ae_real hks hu hv p (hD p) (hd0 p) (hd0' p)
  have hi1 : Integrable (fun x => (dPair g (realForm Dw) v x).re) μ := hdp.re
  have hi2 : Integrable (fun x => (dPair g (realForm Dw') u x).re) μ := hdp'.re
  have hi12 : Integrable (fun x => variation g k u v x + (dPair g (realForm Dw) v x).re) μ :=
    hvar.add hi1
  rw [integral_add hi12 hi2, integral_add hvar hi1] at hdiv
  refine ⟨realForm Dw, realForm Dw', hH1, hH1', ?_⟩
  have i1 : ∫ x, dPair g (realForm Dw) v x ∂μ = ((∫ x, (dPair g (realForm Dw) v x).re ∂μ : ℝ) : ℂ) := by
    refine (integral_congr_ae (Eventually.of_forall fun x => dPair_realForm g Dw v x)).trans ?_
    exact integral_ofReal
  have i2 : ∫ x, dPair g (realForm Dw') u x ∂μ = ((∫ x, (dPair g (realForm Dw') u x).re ∂μ : ℝ) : ℂ) := by
    refine (integral_congr_ae (Eventually.of_forall fun x => dPair_realForm g Dw' u x)).trans ?_
    exact integral_ofReal
  rw [i1, i2]
  have : ∫ x, variation g k u v x ∂μ = -(∫ x, (dPair g (realForm Dw) v x).re ∂μ) -
      ∫ x, (dPair g (realForm Dw') u x).re ∂μ := by linarith
  rw [this]
  push_cast
  ring

theorem variation_split_aux {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ) {k : Tensor (m + 1) M}
    (hk : SymmetricL2 k) {X : ∀ x : M, TangentSpace (𝓡∂ (m + 1)) x} (hX : WeakGaugeBy g Γ k X)
    {u v : M → ℝ} (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ u)
    (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ v)
    (hus : Supported (n := m + 1) Γ u) (hvs : Supported (n := m + 1) Γ v) :
    ∃ (w w' : M → ℂ) (Dw Dw' : Form (m + 1) M), H1Zero w Dw ∧ H1Zero w' Dw' ∧
      ((∫ x, variation g k u v x ∂μ : ℝ) : ℂ) =
        -(∫ x, dPair g Dw v x ∂μ) - ∫ x, dPair g Dw' u x ∂μ := by
  obtain ⟨D, D', hD, hD', heq⟩ := variation_split_field_aux hμ hΓ hk hX hu hv hus hvs
  exact ⟨_, _, D, D', hD, hD', heq⟩

end Main

section Final

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- **T1.** The variation split. -/
theorem variation_split : variation_splitStmt n M := by
  intro _ _ _ _ _ _ hn g μ hμ Γ hΓ k hk X hX u v hu hv hus hvs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact variation_split_aux hμ hΓ hk hX hu hv hus hvs

end Final

end LocalCalderon.Global
