module

public import Proof.LocalCalderon.GlobalT1Split
import Proof.LocalCalderon.GlobalT1Orth
import Mathlib

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter Finset
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon LocalCalderon.Global.T1Form

section Main

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
def observedChart (p : M) (Γ : Set M) : Set (E (m + 1)) :=
  interior (extChartAt (𝓡∂ (m + 1)) p).target ∪
    ((extChartAt (𝓡∂ (m + 1)) p).target ∩ (extChartAt (𝓡∂ (m + 1)) p).symm ⁻¹' Γ)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem observedChart_subset (p : M) (Γ : Set M) :
    observedChart (m := m) p Γ ⊆ (extChartAt (𝓡∂ (m + 1)) p).target :=
  union_subset interior_subset inter_subset_left

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem observedChart_relOpen (p : M) {Γ : Set M} (hΓ : Patch (m + 1) Γ) :
    RelOpen (observedChart (m := m) p Γ) := by
  have hsupport : Supported (n := m + 1) Γ (0 : M → ℝ) := by
    simp [Supported, tsupport]
  obtain ⟨R, _, hR, _, he, _, _, _⟩ :=
    T1Div.exists_pieces p hΓ (contMDiff_const (c := (0 : ℝ))) hsupport
  rw [he] at hR
  exact hR

/-- The variation split with the two Sobolev witnesses kept equal to the actual
directional derivatives along the gauge field. -/
theorem variation_split_observed {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Γ : Set M} (hΓ : Patch (m + 1) Γ) {k : Tensor (m + 1) M}
    (hk : SymmetricL2 k) {X : ∀ x : M, TangentSpace (𝓡∂ (m + 1)) x} (hX : WeakGaugeBy g Γ k X)
    {u : M → ℝ} (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ u) :
    ∃ Dw : Form (m + 1) M,
      (∀ p, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
        (fun y => (Xu u X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt (𝓡∂ (m + 1)) p).target i
          (fun y => (Xu u X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℂ))
          (fun y => Dw ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))) ∧
      (∀ p, ByParts (observedChart (m := m) p Γ) 0
        (fun y => (Xu u X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℂ))
        (fun y => Dw ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y 0))) ∧
      ∀ {v : M → ℝ} (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ v)
        (hvs : Supported (n := m + 1) Γ v), ∃ Dw' : Form (m + 1) M,
        H1Zero (fun x => (Xu v X x : ℂ)) Dw' ∧
        ((∫ x, variation g k u v x ∂μ : ℝ) : ℂ) =
          -(∫ x, dPair g Dw v x ∂μ) - ∫ x, dPair g Dw' u x ∂μ := by
  classical
  have := hμ.isFiniteMeasure
  have hks := hk.1
  choose D hD using hX
  obtain ⟨Dw, h1, h2⟩ := exists_form_Xu_of_D hD hu
  -- real forms
  have hd0 : ∀ p i, (fun y => realForm Dw ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
      =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
        cFormC (u ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i := by
    intro p i
    filter_upwards [h1 p i] with y hy
    simp only [realForm, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, hy, cFormC,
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
  refine ⟨realForm Dw, h2r u Dw h1 hd0 h2, ?_, ?_⟩
  · intro p
    let T := (extChartAt (𝓡∂ (m + 1)) p).target
    let R := observedChart (m := m) p Γ
    have hRT := observedChart_subset (m := m) p Γ
    have hR := observedChart_relOpen p hΓ
    let û := u ∘ (extChartAt (𝓡∂ (m + 1)) p).symm
    have hû := contDiffOn_read hu p
    have hψ (a : Fin (m + 1)) :=
      contDiffOn_dpart_real (T1Div.relOpen_target p) hû a
    have hV a := T1Div.localL2_mono ((hD p).1 a) hRT
    have hW i a := T1Div.weakPartial_mono hRT hR ((hD p).2.1 i a)
    have hB₁ (a : Fin (m + 1)) : ByParts R 0 (components X p a) (D p 0 a) :=
      (hD p).2.2.2.1 a
    have hb : ByParts R 0 (T1Div.xu û (components X p))
        (T1Div.dxu û (components X p) (D p) 0) := by
      refine T1Div.byParts_finsetSum hR Finset.univ ?_ ?_ ?_
      · intro a ha
        simpa only [smul_eq_mul] using
          LocalL2.smul_continuousOn ((hψ a).continuousOn.mono hRT) (hV a)
      · intro a ha
        exact (T1Div.weakPartial_mul_real hR ((hψ a).mono hRT) (hV a) (hW 0 a)).1
      · intro a ha
        simpa only [smul_eq_mul] using byParts_mul_real hR ((hψ a).mono hRT)
          (hV a) (hW 0 a).1 (hB₁ a)
    refine byParts_congr hR.measurableSet
      (fun y hy => congrArg _ (T1Div.xu_eq_dr p (hRT hy) u X)) ?_
      (T1Div.byParts_ofReal hb)
    exact (EventuallyEq.trans (EventuallyEq.symm (hcd u hu p 0)) (hd0 p 0).symm).filter_mono
      (ae_mono (Measure.restrict_mono hRT le_rfl))
  intro v hv hvs
  obtain ⟨Dw', h1', h2'⟩ := exists_form_Xu_of_D hD hv
  have hd0' : ∀ p i, (fun y => realForm Dw' ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))
      =ᵐ[volume.restrict (extChartAt (𝓡∂ (m + 1)) p).target]
        cFormC (v ∘ (extChartAt (𝓡∂ (m + 1)) p).symm) (components X p) (D p) i := by
    intro p i
    filter_upwards [h1' p i] with y hy
    simp only [realForm, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply, hy, cFormC,
      Complex.ofReal_re]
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
  refine ⟨realForm Dw', hH1', ?_⟩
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

variable [ConnectedSpace M]

/-- Invisibility and harmonic orthogonality imply zero pairing on the inner patch. -/
theorem observed_pairing_zero {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ Γ' : Set M} (hΓ' : Patch (m + 1) Γ')
    (hsub : Γ' ⊆ Γ) {k : Tensor (m + 1) M} (hk : SymmetricL2 k)
    (hinv : Invisible g μ Γ k) {X : ∀ x : M, TangentSpace (𝓡∂ (m + 1)) x}
    (hX : WeakGaugeBy g Γ' k X) {u : M → ℝ}
    (hu : HarmonicTest g μ Γ u) :
    ∃ Du : Form (m + 1) M,
      (∀ p, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
        (fun y => (Xu u X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℂ)) ∧
        ∀ i, WeakPartial (extChartAt (𝓡∂ (m + 1)) p).target i
          (fun y => (Xu u X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℂ))
          (fun y => Du ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y i))) ∧
      (∀ p, ByParts (observedChart (m := m) p Γ') 0
        (fun y => (Xu u X ((extChartAt (𝓡∂ (m + 1)) p).symm y) : ℂ))
        (fun y => Du ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y 0))) ∧
      ∀ {v : M → ℝ}, HarmonicTest g μ Γ' v → ∫ x, dPair g Du v x ∂μ = 0 := by
  obtain ⟨Du, hDu, hDir, hPair⟩ := variation_split_observed hμ hΓ' hk hX hu.1
  refine ⟨Du, hDu, hDir, ?_⟩
  intro v hv
  obtain ⟨Dv, hDv, hsplit⟩ := hPair hv.1 hv.2.1
  have hv' : HarmonicTest g μ Γ v :=
    ⟨hv.1, hv.2.1.trans (preimage_mono hsub), hv.2.2⟩
  rw [hinv u v hu hv', harmonic_orth (m + 1) M hμ hu hDv] at hsplit
  simpa using hsplit.symm

end Main

end LocalCalderon.Global
