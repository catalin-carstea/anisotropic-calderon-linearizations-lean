module

public import Proof.LocalCalderon.GlobalT13Ghost
public import Proof.LocalCalderon.GlobalT13TraceGeom
import Mathlib
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import Proof.LocalCalderon.GlobalG9Glue
import TauCeti.MeasureTheory.Function.Jacobian

/-! # T13: zero normal trace of the field pulled back from a full cap -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace _root_.Metric TauCeti
open scoped ContDiff Manifold Topology Distributions

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "En" => LocalCalderon.E n
local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace J

omit [CompactSpace M] in
/-- Express the cap pullback in the smooth local inverse chart. -/
theorem pullField_trace_coord {Γ : Set M} (c : Cap n Γ) (X : ∀ x : M, T x) (p q : M)
    {Φ : OpenPartialHomeomorph En En}
    (hΦ : ContDiffOn ℝ ∞ Φ Φ.source) (hiΦ : ContDiffOn ℝ ∞ Φ.symm Φ.target)
    {y : En} (hy : y ∈ Φ.source) (hdom : y ∈ chartRepDom (n := n) c.emb q p)
    (hEq : Φ y = chartRep (n := n) c.emb q p y)
    (hder : fderiv ℝ Φ y =
      fderivWithin ℝ (chartRep (n := n) c.emb q p) (range J) y) :
    fderiv ℝ Φ.symm (Φ y) (WithLp.toLp 2 (fun a => components X q a (Φ y))) =
      WithLp.toLp 2 (fun a => components (pullVectorField c X) p a y) := by
  obtain ⟨hD, hiD⟩ := Φ.differentiableAt_and_differentiableAt_symm_of_contDiffOn
    hΦ hiΦ (by simp) hy
  have hV := pullField_chart_push c X p q hdom
  dsimp only at hV
  rw [← hder, ← hEq] at hV
  rw [← hV]
  exact congrArg (fun L : En →L[ℝ] En => L _) (Φ.fderiv_symm_comp_fderiv_of_mem_source hy hD hiD)

/-- On a local ball, the pulled-back field has zero normal trace. Its derivative is the
derivative supplied on the original (closed) chart. -/
theorem pullField_normalTrace_piece {Γ : Set M} (c : Cap n Γ) (hc : c.CoversExterior)
    {g' : Metric n M} {k' : Tensor n M} {X : ∀ x : M, T x}
    (hX : TangentLie g' k' X) (hXE : ∀ x ∈ c.E, X x = 0) (p : M)
    {D : Fin n → Fin n → En → ℝ}
    (hU : ∀ a, LocalL2 (extChartAt J p).target (components (pullVectorField c X) p a))
    (hD : ∀ i a, WeakPartial (extChartAt J p).target i (components (pullVectorField c X) p a) (D i a))
    {y₀ : En} (hy₀ : y₀ ∈ (extChartAt J p).target) :
    ∃ r > 0, ball y₀ r ∩ range J ⊆ (extChartAt J p).target ∧
      HasWeakLineDerivOn volume ⟨ball y₀ r, isOpen_ball⟩
        ((ball y₀ r ∩ range J).indicator (components (pullVectorField c X) p 0))
        ((ball y₀ r ∩ range J).indicator (D 0 0)) (axis 0) := by
  let q := c.emb ((extChartAt J p).symm y₀)
  let e' := extChartAt J q
  obtain ⟨O', hO', hT'⟩ := chartTarget_relOpen (n := n) q
  have hqO' : e' q ∈ O' := (hT' ▸ mem_extChartAt_target q).1
  obtain ⟨Φ, r, hr, hs, ht, hΦ, hiΦ, hdom, hEq, hder, hneg⟩ :=
    exists_pullField_trace_chart c p hy₀ hO' hqO'
  let O := ball y₀ r
  let B := O ∩ range J
  let B' := O' ∩ range J
  let u := components (pullVectorField c X) p
  let u' := components X q
  let W' := fun y => (WithLp.toLp 2 (fun a => B'.indicator (u' a) y) : En)
  let W := fun y => (WithLp.toLp 2 (fun a => B.indicator (u a) y) : En)
  let weight := fun y => |(fderiv ℝ Φ y).det|
  have hb : B ⊆ (extChartAt J p).target := hdom.trans inter_subset_left
  obtain ⟨D', hU', hD', hB', -⟩ := hX q
  change (∀ a, LocalL2 e'.target (u' a)) at hU'
  change (∀ i a, WeakPartial e'.target i (u' a) (D' i a)) at hD'
  change ByParts e'.target 0 (u' 0) (D' 0 0) at hB'
  rw [hT'] at hU' hD' hB'
  let rhs' := fun y => ∑ i, B'.indicator (D' i i) y
  have hdiv' : DivTest (ghostOpen hO') W' rhs' := divTest_zeroExtended hO' hU' hD' hB'
  have hMap : MapsTo Φ Φ.source (ghostOpen hO') :=
    fun y hy => Or.inl (ht (Φ.map_source hy))
  have hdiv := weakDivergence_piola Φ hΦ hiΦ hMap hdiv'
  dsimp only at hdiv
  have hopen : (⟨Φ.source, Φ.open_source⟩ : Opens En) = ⟨O, isOpen_ball⟩ := SetLike.coe_injective hs
  rw [hopen] at hdiv
  have hdet (y : En) (hy : y ∈ Φ.source) :
      (fderiv ℝ Φ y).det ≠ 0 := Φ.det_fderiv_ne_zero_of_contDiffOn hΦ hiΦ (by simp) hy
  have hwt : ContDiffOn ℝ ∞ weight O := by
    change ContDiffOn ℝ ∞ weight (ball y₀ r)
    rw [← hs]
    exact Φ.contDiffOn_abs_det_fderiv_of_contDiffOn (m := ⊤) (by simp) hΦ hiΦ
  have hW : (fun y => weight y • fderiv ℝ Φ.symm (Φ y) (W' (Φ y))) =ᵐ[volume.restrict O]
      fun y => weight y • W y := by
    have hface : ∀ᵐ z ∂(volume : Measure En), z 0 ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp volume_face_eq_zero
    have hsmooth : ContDiffOn ℝ ∞ Φ (ball y₀ r) := hs ▸ hΦ
    have hface' := ae_restrict_comp_of_differentiableOn volume isOpen_ball
      (hsmooth.differentiableOn (by simp)) (hs ▸ Φ.injOn)
      (fun y hy => hdet y (hs.symm ▸ hy)) (mapsTo_univ Φ O) (by rwa [Measure.restrict_univ])
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hface'] with y hy hyF
    apply congrArg (weight y • ·)
    by_cases hyH : y ∈ range J
    · have hyB : y ∈ B := ⟨hy, hyH⟩
      have hyB' : Φ y ∈ B' := by
        change Φ y ∈ O' ∩ range J
        rw [← hT', hEq hyB]
        exact mapsTo_chartRep c.emb q p (hdom hyB)
      have hW₀ : W y = WithLp.toLp 2 (fun a => u a y) := by simp [W, hyB]
      have hW₁ : W' (Φ y) = WithLp.toLp 2 (fun a => u' a (Φ y)) := by simp [W', hyB']
      rw [hW₀, hW₁]
      exact pullField_trace_coord c X p q hΦ hiΦ (hs.symm ▸ hy) (hdom hyB) (hEq hyB) (hder y hyB)
    · have hyB : y ∉ B := fun h => hyH h.2
      have hW₀ : W y = 0 := by
        apply WithLp.ofLp_injective
        funext a
        exact indicator_of_notMem hyB (u a)
      have hW₁ : W' (Φ y) = 0 := by
        apply WithLp.ofLp_injective
        funext a
        by_cases hyB' : Φ y ∈ B'
        · have hyT' : Φ y ∈ e'.target := hT'.symm ▸ hyB'
          have hpos : 0 < Φ y 0 := lt_of_le_of_ne (mem_range_iff.mp hyB'.2) hyF.symm
          have hyI' : e'.symm (Φ y) ∈ (J).interior M := by
            refine (isInteriorPoint_iff_chart q (e'.map_target hyT')).2 ?_
            change 0 < e' (e'.symm (Φ y)) 0
            rwa [e'.right_inv hyT']
          have hyE : e'.symm (Φ y) ∈ c.E :=
            hc.symm ▸ ⟨hyI', hneg y hy hyH hyT'⟩
          rw [show (W' (Φ y)) a = B'.indicator (u' a) (Φ y) from rfl,
            indicator_of_mem hyB']
          have hzero := hXE _ hyE
          change (show En from mfderiv J 𝓘(ℝ, En) e' (e'.symm (Φ y)) (X (e'.symm (Φ y)))) a = 0
          rw [hzero, map_zero]
          rfl
        · exact indicator_of_notMem hyB' (u' a)
      rw [hW₀, hW₁, map_zero]
  have hGLoc : LocallyIntegrableOn rhs' (ghostOpen hO') volume :=
    locallyIntegrableOn_finsetSum _ (fun i _ => locallyIntegrableOn_ghost hO' (hD' i i).1)
  have hLoc := hGLoc.comp_contDiffOn_diffeo Φ.open_source (hΦ.of_le (by simp)) hdet hMap
  have hRhs : LocallyIntegrableOn (fun y => weight y * rhs' (Φ y)) O volume := by
    have hf := (hs ▸ hLoc : LocallyIntegrableOn (fun y => rhs' (Φ y)) (ball y₀ r) volume)
    exact hf.continuousOn_smul_of_isOpen isOpen_ball hwt.continuousOn
  have hLocU (a : Fin n) := G9.LocalL2.mono_set (hU a) hb
  have hLocD (i a : Fin n) : WeakPartial B i (u a) (D i a) :=
    ⟨G9.LocalL2.mono_set (hD i a).1 hb, (hD i a).2.mono (interior_mono hb)⟩
  refine ⟨r, hr, hb, weakNormalGhost_of_weightedDiv isOpen_ball hLocU hLocD hwt
    (fun y hy => abs_ne_zero.mpr (hdet y (hs.symm ▸ hy))) hRhs ?_⟩
  exact DivTest.congr_ae hdiv hW

end LocalCalderon.Global.Cap
