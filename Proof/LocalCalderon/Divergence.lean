module

public import Proof.LocalCalderon.Volume
public import Proof.LocalCalderon.Frames
public import Proof.LocalCalderon.Tensor
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import Mathlib
import TauCeti.Geometry.Manifold.Riemannian.Boundary.Flux
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Filter Matrix
open scoped ContDiff Manifold Topology ENNReal

section Setup

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- The Riemannian bundle structure on the tangent bundle determined by `g`. -/
def Metric.rb (g : Metric (m + 1) M) :
    RiemannianBundle (fun x : M => TangentSpace (𝓡∂ (m + 1)) x) := ⟨g.toRiemannianMetric⟩

theorem Metric.isContinuousRiemannianBundle (g : Metric (m + 1) M) :
    letI := g.rb
    IsContinuousRiemannianBundle (E (m + 1)) (fun x : M => TangentSpace (𝓡∂ (m + 1)) x) :=
  by
  letI := g.rb
  exact ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩

theorem Metric.isContMDiffRiemannianBundle (g : Metric (m + 1) M) :
    letI := g.rb
    IsContMDiffRiemannianBundle (𝓡∂ (m + 1)) ∞ (E (m + 1))
      (fun x : M => TangentSpace (𝓡∂ (m + 1)) x) :=
  by
  letI := g.rb
  exact ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩

theorem Metric.isContMDiffRiemannianBundle_one (g : Metric (m + 1) M) :
    letI := g.rb
    IsContMDiffRiemannianBundle (𝓡∂ (m + 1)) 1 (E (m + 1))
      (fun x : M => TangentSpace (𝓡∂ (m + 1)) x) := by
  letI := g.rb
  haveI := g.isContMDiffRiemannianBundle
  exact IsContMDiffRiemannianBundle.of_le (n := ∞) (by norm_cast)

theorem Metric.rb_inner (g : Metric (m + 1) M) (x : M) (v w : TangentSpace (𝓡∂ (m + 1)) x) :
    letI := g.rb
    inner ℝ v w = g.inner x v w := rfl

end Setup

section Chart

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

theorem stdDensity_eq_sqrt_det_coeff (g : Metric (m + 1) M) (p : M) {y : E (m + 1)}
    (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) p).target) :
    letI := g.rb
    TauCeti.stdChartVolumeDensity (I := 𝓡∂ (m + 1)) p ((extChartAt (𝓡∂ (m + 1)) p).symm y) =
      Real.sqrt (coeff g p y).det := by
  let := g.rb
  have hx : (extChartAt (𝓡∂ (m + 1)) p).symm y ∈
      (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡∂ (m + 1)) p]
    exact (extChartAt (𝓡∂ (m + 1)) p).map_target hy
  rw [TauCeti.stdChartVolumeDensity_eq_sqrt_det_gram p hx]
  congr 2
  ext i j
  have hs : (extChartAt (𝓡∂ (m + 1)) p).symm y ∈ (chartAt (EuclideanHalfSpace (m + 1)) p).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ (m + 1)) p).map_target hy
  have hb : ∀ i : Fin (m + 1),
      (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).basisAt
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis hx i = frame p y i := by
    intro i
    rw [TauCeti.Manifold.basisAt_apply, TangentBundle.symmL_trivializationAt hs,
      (extChartAt (𝓡∂ (m + 1)) p).right_inv hy]
    simp [frame, axis]
    rfl
  simp only [Matrix.gram_apply, coeff, hb]
  rfl


theorem setLIntegral_addHaar_congr_measurableSpace
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (b : Module.Basis ι ℝ V) (s : Set V) (f : V → ℝ≥0∞)
    (ms₁ ms₂ : MeasurableSpace V) (hb₁ : @BorelSpace V _ ms₁) (hb₂ : @BorelSpace V _ ms₂) :
    ∫⁻ v in s, f v ∂(@Module.Basis.addHaar _ _ _ _ _ ms₁ hb₁ b) =
      ∫⁻ v in s, f v ∂(@Module.Basis.addHaar _ _ _ _ _ ms₂ hb₂ b) := by
  obtain rfl : ms₁ = ms₂ := hb₁.measurable_eq.trans hb₂.measurable_eq.symm
  rfl

end Chart

section TauCetiVolume

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Tau Ceti's Riemannian volume measure of the metric `g`. -/
def tauCetiVolume (g : Metric (m + 1) M) : Measure M :=
  let := g.rb
  have := g.isContinuousRiemannianBundle
  TauCeti.riemannianVolume (𝓡∂ (m + 1)) M

theorem MetricVolume.eq_tauCetiVolume {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) : μ = tauCetiVolume g := by
  let := g.rb
  have := g.isContinuousRiemannianBundle
  show μ = TauCeti.riemannianVolume (𝓡∂ (m + 1)) M
  rw [TauCeti.eq_riemannianVolume_iff]
  intro p
  have hS := measurableSet_extChartAt_source (n := m + 1) p
  have hT := measurableSet_extChartAt_target (n := m + 1) p
  have hsrc : (chartAt (EuclideanHalfSpace (m + 1)) p).source = (extChartAt (𝓡∂ (m + 1)) p).source :=
    (extChartAt_source (𝓡∂ (m + 1)) p).symm
  ext s hs
  have hs' : MeasurableSet (s ∩ (extChartAt (𝓡∂ (m + 1)) p).source) := hs.inter hS
  have hA : MeasurableSet ((extChartAt (𝓡∂ (m + 1)) p) '' (s ∩ (extChartAt (𝓡∂ (m + 1)) p).source)) :=
    hs'.image_extChartAt p inter_subset_right
  have hAT : (extChartAt (𝓡∂ (m + 1)) p) '' (s ∩ (extChartAt (𝓡∂ (m + 1)) p).source) ⊆
      (extChartAt (𝓡∂ (m + 1)) p).target :=
    (extChartAt (𝓡∂ (m + 1)) p).image_source_eq_target.subset.trans'
      (Set.image_mono inter_subset_right)
  rw [Measure.restrict_apply hs, hsrc, hμ.measure_eq_chartMeasure p inter_subset_right, chartMeasure,
    withDensity_apply _ hA, Measure.restrict_restrict hA, inter_eq_left.2 hAT,
    TauCeti.chartRiemannianVolume_apply p hs, ← hsrc,
    setLIntegral_addHaar_congr_measurableSpace (Module.finBasis ℝ (E (m + 1))) _ _
      TauCeti.extChartAtMeasurableSpaceE inferInstance TauCeti.extChartAtBorelSpaceE inferInstance,
    TauCeti.EuclideanSpace.finBasis_addHaar_eq_smul_volume, Measure.restrict_smul,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hsrc]
  refine setLIntegral_congr_fun hA fun y hy => ?_
  have hyT := hAT hy
  have := stdDensity_eq_sqrt_det_coeff g p hyT
  rw [TauCeti.stdChartVolumeDensity_def] at this
  rw [← this, ENNReal.ofReal_mul (TauCeti.EuclideanSpace.finBasisAddHaarFactor_pos _).le]

end TauCetiVolume

section Gradient

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

theorem inner_grad_left (g : Metric (m + 1) M) (u : M → ℝ) (x : M) (w : TangentSpace (𝓡∂ (m + 1)) x) :
    g.inner x (grad g u x) w = (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) u x w) := by
  set G := gram g x with hG
  set a : Fin (m + 1) → ℝ := fun j => (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) u x (basisAt x j)) with ha
  have hU : IsUnit G.det := isUnit_det_gram g x
  have hw : w = ∑ k, (toE w) k • basisAt x k := eq_sum_basisAt x w
  have h1 : g.inner x (grad g u x) w = ∑ i, ∑ k, (∑ j, G⁻¹ i j * a j) * (toE w) k * G i k := by
    conv_lhs => rw [hw]
    unfold grad
    exact inner_sum_basisAt g x (fun i => ∑ j, G⁻¹ i j * a j) (toE w)
  have h2 : (∑ i, ∑ k, (∑ j, G⁻¹ i j * a j) * (toE w) k * G i k) =
      (G⁻¹ *ᵥ a) ⬝ᵥ (G *ᵥ (toE w)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hsym : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, gram_symm]
  have h3 : (G⁻¹ *ᵥ a) ⬝ᵥ (G *ᵥ (toE w)) = a ⬝ᵥ (toE w) := by
    have hsymG : Gᵀ = G := gram_symm g x
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymG, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hU, Matrix.one_mulVec]
  rw [h1, h2, h3]
  conv_rhs => rw [hw]
  simp only [map_sum, map_smul, dotProduct, ha]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _


/-- Our coordinate gradient is Tau Ceti's Riemannian gradient. -/
theorem grad_eq_mgradient (g : Metric (m + 1) M) (u : M → ℝ) (x : M) :
    letI := g.rb
    grad g u x = TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) u x := by
  letI := g.rb
  set d := grad g u x - TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) u x with hd
  have h : ∀ w : TangentSpace (𝓡∂ (m + 1)) x, g.inner x d w = 0 := by
    intro w
    have h1 := inner_grad_left g u x w
    have h2 := TauCeti.Manifold.inner_mgradient (I := 𝓡∂ (m + 1)) (f := u) (x := x) w
    rw [hd, map_sub]
    simp only [_root_.sub_apply]
    rw [Metric.rb_inner] at h2
    rw [h1, h2]
    rw [sub_eq_zero]; rfl
  by_contra hne
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne
  have := g.pos x d hd0
  rw [h d] at this
  exact lt_irrefl _ this

end Gradient

section Integration

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **Divergence theorem with boundary flux** for `C¹` vector fields on `M`, in terms of any
measure `μ` with `MetricVolume g μ`; the boundary term uses Tau Ceti's boundary measure and
outward unit normal. -/
theorem integral_divergence_eq_boundary (g : Metric (m + 1) M) {μ : Measure M}
    (hμ : MetricVolume g μ) {X : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hX : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 1 (T% X)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    (∫ x, TauCeti.Manifold.divergence (𝓡∂ (m + 1)) X x ∂μ) =
      ∫ x : (𝓡∂ (m + 1)).boundary M,
        inner ℝ (X (x : M)) (TauCeti.outwardUnitNormal x)
          ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  rw [hμ.eq_tauCetiVolume]
  exact TauCeti.Manifold.integral_divergence_eq_boundaryFlux hX (.of_compactSpace _)

/-- **Green's first identity** for real functions, `u` of class `C¹` and `v` of class `C²`:
`∫ u Δv = -∫ g(∇u, ∇v) + ∫_{∂M} u ∂_N v` with Tau Ceti's boundary measure and outward unit
normal `N`. -/
theorem integral_green_first_real (g : Metric (m + 1) M) {μ : Measure M}
    (hμ : MetricVolume g μ) {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 2 v) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    (∫ x, u x * TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) v x ∂μ) =
      -(∫ x, g.inner x (grad g u x) (grad g v x) ∂μ) +
        ∫ x : (𝓡∂ (m + 1)).boundary M,
          u (x : M) * g.inner (x : M) (grad g v (x : M)) (TauCeti.outwardUnitNormal x)
            ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  rw [hμ.eq_tauCetiVolume]
  have h := TauCeti.Manifold.integral_mul_laplaceBeltrami_eq_boundaryFlux hu (.of_compactSpace _) hv
  simp only [grad_eq_mgradient]
  exact h

end Integration

section OutwardNormal

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

theorem symmL_axis_eq_frame (p : M) {y : E (m + 1)}
    (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) p).target) (i : Fin (m + 1)) :
    (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).symmL ℝ
        ((extChartAt (𝓡∂ (m + 1)) p).symm y) (axis i) = frame p y i := by
  have hs : (extChartAt (𝓡∂ (m + 1)) p).symm y ∈
      (chartAt (EuclideanHalfSpace (m + 1)) p).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ (m + 1)) p).map_target hy
  rw [TangentBundle.symmL_trivializationAt hs, (extChartAt (𝓡∂ (m + 1)) p).right_inv hy]
  rfl

theorem symmL_eq_tangentCoordChange (p : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡∂ (m + 1)) p).source) (w : E (m + 1)) :
    ((trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).symmL ℝ x w :
        E (m + 1)) = tangentCoordChange (𝓡∂ (m + 1)) p x x w := by
  have hxc : x ∈ (chartAt (EuclideanHalfSpace (m + 1)) p).source := by
    simpa only [extChartAt_source] using hx
  exact congrArg (· w) (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓡∂ (m + 1)) hxc)

theorem symmL_tangentCoordChange (p : M) {x : M} (hx : x ∈ (extChartAt (𝓡∂ (m + 1)) p).source)
    (v : TangentSpace (𝓡∂ (m + 1)) x) :
    (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).symmL ℝ x
      (tangentCoordChange (𝓡∂ (m + 1)) x p x v) = v := by
  refine (symmL_eq_tangentCoordChange p hx _).trans ?_
  exact (tangentCoordChange_comp (w := x) (x := p) (y := x) (z := x) (v := (show E (m + 1) from v))
    ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source x))

theorem tangentCoordChange_symmL (p : M) {x : M} (hx : x ∈ (extChartAt (𝓡∂ (m + 1)) p).source)
    (w : E (m + 1)) :
    tangentCoordChange (𝓡∂ (m + 1)) x p x
      ((trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).symmL ℝ x w) = w := by
  rw [symmL_eq_tangentCoordChange p hx,
    tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source x⟩, hx⟩, tangentCoordChange_self hx]

/-- A vector `symmL w` at a boundary point points outward iff `w 0 < 0`. -/
theorem isOutwardPointing_symmL_iff (p : M) {x : M} (hxb : x ∈ (𝓡∂ (m + 1)).boundary M)
    (hx : x ∈ (extChartAt (𝓡∂ (m + 1)) p).source) (w : E (m + 1)) :
    TauCeti.IsOutwardPointing x
      ((trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).symmL ℝ x w) ↔ w 0 < 0 := by
  rw [TauCeti.isOutwardPointing_iff_tangentCoordChange hxb hx, tangentCoordChange_symmL p hx]


/-- **The outward unit normal in a boundary chart.** For `y` in the chart target (the point
`x = e.symm y` lying on the boundary, i.e. on the face `{y 0 = 0}`), the Tau Ceti outward unit
normal is
`-(g^{00})^{-1/2} ∑ⱼ g^{0j} ∂ⱼ`, where `∂ⱼ = frame p y j` is the coordinate frame and
`g^{ij}` the inverse of the coefficient matrix `coeff g p y`. Our coordinate `0` is the inward
transverse coordinate (half-space `{y 0 ≥ 0}`). -/
theorem outwardUnitNormal_chart (g : Metric (m + 1) M) (p : M) {y : E (m + 1)}
    (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) p).target)
    (hb : (extChartAt (𝓡∂ (m + 1)) p).symm y ∈ (𝓡∂ (m + 1)).boundary M) :
    letI := g.rb
    (TauCeti.outwardUnitNormal (⟨_, hb⟩ : (𝓡∂ (m + 1)).boundary M) :
        TangentSpace (𝓡∂ (m + 1)) ((extChartAt (𝓡∂ (m + 1)) p).symm y)) =
      -((Real.sqrt ((coeff g p y)⁻¹ 0 0))⁻¹) • ∑ j, (coeff g p y)⁻¹ 0 j • frame p y j := by
  letI := g.rb
  set e := extChartAt (𝓡∂ (m + 1)) p with he
  set x := e.symm y with hxdef
  have hxs : x ∈ e.source := e.map_target hy
  set G := coeff g p y with hGdef
  have hGdet : IsUnit G.det := isUnit_iff_ne_zero.mpr (coeff_det_pos g p hy).ne'
  have hGG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hGdet
  set b : Fin (m + 1) → TangentSpace (𝓡∂ (m + 1)) x := fun j => frame p y j with hbdef
  set W : TangentSpace (𝓡∂ (m + 1)) x := ∑ j, G⁻¹ 0 j • b j with hWdef
  have hbb : ∀ i j, g.inner x (b i) (b j) = G i j := fun i j => rfl
  have hWb : ∀ k, g.inner x W (b k) = if (0 : Fin (m + 1)) = k then 1 else 0 := by
    intro k
    have h1 : g.inner x W (b k) = ∑ j, G⁻¹ 0 j * G j k := by
      simp only [hWdef, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hbb]
    rw [h1]
    have := congrFun (congrFun hGG 0) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hWW : g.inner x W W = G⁻¹ 0 0 := by
    show g.inner x W (∑ j, G⁻¹ 0 j • b j) = _
    simp only [map_sum, map_smul, smul_eq_mul, hWb]
    simp
  have hW0 : W ≠ 0 := by
    intro h
    have := hWb 0
    rw [h] at this
    simp at this
  have hpos : 0 < G⁻¹ 0 0 := hWW ▸ g.pos x W hW0
  set c : ℝ := (Real.sqrt (G⁻¹ 0 0))⁻¹ with hcdef
  have hcpos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hcc : c * c * G⁻¹ 0 0 = 1 := by
    have : Real.sqrt (G⁻¹ 0 0) * Real.sqrt (G⁻¹ 0 0) = G⁻¹ 0 0 := Real.mul_self_sqrt hpos.le
    have hs : Real.sqrt (G⁻¹ 0 0) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [hcdef]
    nth_rewrite 3 [← this]
    field_simp
  show (TauCeti.outwardUnitNormal (⟨x, hb⟩ : (𝓡∂ (m + 1)).boundary M) :
      TangentSpace (𝓡∂ (m + 1)) x) = -c • W
  have hax : ∀ j, (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).symmL ℝ x
        (axis j) = b j := fun j => symmL_axis_eq_frame p hy j
  refine ((TauCeti.eq_outwardUnitNormal_iff (n := m) (M := M)).mpr ⟨?_, ?_, ?_⟩).symm
  · have h1 : g.inner x (-c • W) (-c • W) = 1 := by
      simp only [map_smul, _root_.smul_apply, smul_eq_mul, hWW, neg_mul, mul_neg, neg_neg]
      nlinarith [hcc]
    have h2 : ‖(-c • W : TangentSpace (𝓡∂ (m + 1)) x)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; exact h1
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h2, one_pow])
  · have hN : (-c • W : TangentSpace (𝓡∂ (m + 1)) x) =
        (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).symmL ℝ x
          (-c • ∑ j, G⁻¹ 0 j • axis j) := by
      rw [map_smul, map_sum]
      simp only [map_smul, hax]
      rfl
    rw [hN, isOutwardPointing_symmL_iff p hb hxs]
    have h0 : (-c • ∑ j, G⁻¹ 0 j • axis j : E (m + 1)) 0 = -(c * G⁻¹ 0 0) := by
      simp [axis, Pi.single_apply]
    rw [h0]
    linarith [mul_pos hcpos hpos]
  · intro w'
    set v := mfderiv 𝓘(ℝ, E m) (𝓡∂ (m + 1))
      (Subtype.val : (𝓡∂ (m + 1)).boundary M → M) ⟨x, hb⟩ w' with hvdef
    have h0 : (tangentCoordChange (𝓡∂ (m + 1)) x p x v) 0 = 0 :=
      TauCeti.tangentCoordChange_mfderiv_subtypeVal_apply_zero (x := ⟨x, hb⟩) hxs w'
    have hsymm := symmL_tangentCoordChange p hxs v
    set c' := tangentCoordChange (𝓡∂ (m + 1)) x p x v with hc'
    have hc'sum : c' = ∑ k, c' k • axis k := by ext i; simp [axis, Pi.single_apply]
    have hvsum : v = ∑ k, c' k • b k := by
      rw [← hsymm]
      conv_lhs => rw [hc'sum]
      rw [map_sum]
      simp only [map_smul, hax]
    show g.inner x (-c • W) v = 0
    rw [hvsum]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, map_sum, _root_.sum_apply, hWb]
    simp [h0]


/-- **Outward normal derivative in a boundary chart.** For any function `u` into a real normed
space `F`, on the face (`x = e.symm y ∈ ∂M`),
`du(N) = -(g^{00})^{-1/2} ∑ⱼ g^{0j} du(∂ⱼ)`, where `∂ⱼ = frame p y j`, so that
`du(∂ⱼ) = ∂ⱼ(u ∘ e.symm)(y)`; `g^{ij}` is the inverse of `coeff g p y`. -/
theorem outwardNormal_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : Metric (m + 1) M) (p : M) {y : E (m + 1)}
    (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) p).target)
    (hb : (extChartAt (𝓡∂ (m + 1)) p).symm y ∈ (𝓡∂ (m + 1)).boundary M) (u : M → F) :
    letI := g.rb
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, F) u ((extChartAt (𝓡∂ (m + 1)) p).symm y)
        (TauCeti.outwardUnitNormal (⟨_, hb⟩ : (𝓡∂ (m + 1)).boundary M) :
          TangentSpace (𝓡∂ (m + 1)) ((extChartAt (𝓡∂ (m + 1)) p).symm y)) =
      -((Real.sqrt ((coeff g p y)⁻¹ 0 0))⁻¹) • ∑ j, (coeff g p y)⁻¹ 0 j •
        mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, F) u ((extChartAt (𝓡∂ (m + 1)) p).symm y) (frame p y j) := by
  letI := g.rb
  rw [outwardUnitNormal_chart g p hy hb, map_smul, map_sum]
  simp only [map_smul]

end OutwardNormal


section Complex

theorem sum_mul_complex {ι : Type*} [Fintype ι] (K : ι → ι → ℝ) (p q : ι → ℂ) :
    ∑ i, ∑ j, (K i j : ℂ) * p i * q j =
      ((∑ i, ∑ j, K i j * (p i).re * (q j).re - ∑ i, ∑ j, K i j * (p i).im * (q j).im : ℝ) : ℂ)
      + Complex.I * ((∑ i, ∑ j, K i j * (p i).re * (q j).im +
          ∑ i, ∑ j, K i j * (p i).im * (q j).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im, Complex.im_sum, Complex.mul_im]
    simp [Finset.sum_sub_distrib, mul_sub]
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.re_sum, Complex.mul_re]
    simp [Finset.sum_add_distrib, mul_add]

end Complex


section ComplexGreen

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- The Laplace–Beltrami operator of a complex function, applied to real and imaginary parts. -/
def laplaceC (g : Metric (m + 1) M) (v : M → ℂ) (x : M) : ℂ :=
  letI := g.rb
  haveI := g.isContMDiffRiemannianBundle_one
  ((TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) (fun y => (v y).re) x : ℝ) : ℂ) +
    Complex.I * ((TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) (fun y => (v y).im) x : ℝ) : ℂ)

theorem mfderiv_re_apply {u : M → ℂ} (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) 1 u) (x : M)
    (w : TangentSpace (𝓡∂ (m + 1)) x) :
    (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => (u y).re) x w) =
      (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) u x w).re := by
  have := ContinuousLinearMap.mvfderiv_comp_apply Complex.reCLM
    (hu.mdifferentiableAt (by norm_num) (x := x)) w
  exact this

theorem mfderiv_im_apply {u : M → ℂ} (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) 1 u) (x : M)
    (w : TangentSpace (𝓡∂ (m + 1)) x) :
    (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => (u y).im) x w) =
      (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) u x w).im := by
  have := ContinuousLinearMap.mvfderiv_comp_apply Complex.imCLM
    (hu.mdifferentiableAt (by norm_num) (x := x)) w
  exact this

end ComplexGreen


section MulSplit
variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

theorem mfderiv_mul_split (g : Metric (m + 1) M) {v : M → ℂ} (hv1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) 1 v)
    (x : M) (w : TangentSpace (𝓡∂ (m + 1)) x) (z : ℂ) :
    z * (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x w) =
      ((z.re * g.inner x (grad g (fun y => (v y).re) x) w -
        z.im * g.inner x (grad g (fun y => (v y).im) x) w : ℝ) : ℂ) +
      Complex.I * ((z.re * g.inner x (grad g (fun y => (v y).im) x) w +
        z.im * g.inner x (grad g (fun y => (v y).re) x) w : ℝ) : ℂ) := by
  obtain ⟨q, hq⟩ : ∃ q : ℂ, q = (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x w) := ⟨_, rfl⟩
  have e1 : (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => (v y).re) x w) = q.re := by
    rw [hq]; exact mfderiv_re_apply hv1 x w
  have e2 : (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => (v y).im) x w) = q.im := by
    rw [hq]; exact mfderiv_im_apply hv1 x w
  rw [← hq]
  simp only [inner_grad_left, e1, e2]
  apply Complex.ext <;> simp <;> ring
end MulSplit

section ComplexGreen2

theorem integral_ofReal_add_I {α : Type*} [MeasurableSpace α] {ν : Measure α} {f₁ f₂ : α → ℝ}
    (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν) :
    ∫ x, ((f₁ x : ℂ) + Complex.I * (f₂ x : ℂ)) ∂ν =
      ((∫ x, f₁ x ∂ν : ℝ) : ℂ) + Complex.I * ((∫ x, f₂ x ∂ν : ℝ) : ℂ) := by
  refine (integral_add (h₁.ofReal (𝕜 := ℂ)) ((h₂.ofReal (𝕜 := ℂ)).const_mul Complex.I)).trans ?_
  rw [integral_ofReal, integral_const_mul, integral_ofReal]
  rfl

theorem integral_combo {α : Type*} [MeasurableSpace α] {ν : Measure α} {F₁ F₂ G₁ G₂ : α → ℝ}
    (h₁ : Integrable F₁ ν) (h₂ : Integrable F₂ ν) (h₃ : Integrable G₁ ν)
    (h₄ : Integrable G₂ ν) :
    ∫ x, ((F₁ x - F₂ x : ℝ) : ℂ) + Complex.I * ((G₁ x + G₂ x : ℝ) : ℂ) ∂ν =
      ((∫ x, F₁ x ∂ν - ∫ x, F₂ x ∂ν : ℝ) : ℂ) +
        Complex.I * ((∫ x, G₁ x ∂ν + ∫ x, G₂ x ∂ν : ℝ) : ℂ) := by
  rw [integral_ofReal_add_I (f₁ := fun x => F₁ x - F₂ x) (f₂ := fun x => G₁ x + G₂ x)
    (h₁.sub h₂) (h₃.add h₄), integral_sub h₁ h₂, integral_add h₃ h₄]


variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **Green's first identity** for complex-valued functions (`u` of class `C¹`, `v` of class `C²`),
with the complex-bilinear (unconjugated) pairing of differentials, the componentwise Laplacian
`laplaceC`, and the boundary term `∫_{∂M} u ∂_N v` in Tau Ceti's boundary measure. -/
theorem integral_green_first (g : Metric (m + 1) M) {μ : Measure M}
    (hμ : MetricVolume g μ) {u v : M → ℂ}
    (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) 1 u) (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) 2 v) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    (∫ x, u x * laplaceC g v x ∂μ) =
      -(∫ x, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
          (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) u x (basisAt x i)) *
          (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x (basisAt x j)) ∂μ) +
        ∫ x : (𝓡∂ (m + 1)).boundary M,
          u (x : M) * (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v (x : M)
            (TauCeti.outwardUnitNormal x))
            ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  haveI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let S := TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)
  let Nn := fun x : (𝓡∂ (m + 1)).boundary M => (TauCeti.outwardUnitNormal x :
    TangentSpace (𝓡∂ (m + 1)) (x : M))
  have Gr : ∀ f h : M → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 f → ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 2 h →
      (∫ x, f x * TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) h x ∂μ) =
        -(∫ x, g.inner x (grad g f x) (grad g h x) ∂μ) +
          ∫ x : (𝓡∂ (m + 1)).boundary M, f (x : M) * g.inner (x : M) (grad g h (x : M)) (Nn x) ∂S :=
    fun f h hf hh => integral_green_first_real g hμ hf hh
  have IL : ∀ f h : M → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 f → ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 2 h →
      Integrable (fun x => f x * TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) h x) μ :=
    fun f h hf hh => (hf.continuous.mul (TauCeti.Manifold.continuous_laplaceBeltrami hh)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  haveI : IsManifold (𝓡∂ (m + 1)) (0 + 1) M := by rw [zero_add]; infer_instance
  haveI : IsManifold (𝓡∂ (m + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have IP : ∀ f h : M → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 f → ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 h →
      Integrable (fun x => g.inner x (grad g f x) (grad g h x)) μ := by
    intro f h hf hh
    have hc : Continuous (fun x => inner ℝ (TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) f x)
        (TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) h x)) :=
      (TauCeti.Manifold.contMDiff_inner_mgradient (n := 0) (by simpa using hf)
        (by simpa using hh)).continuous
    refine (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [grad_eq_mgradient]
    rfl
  have IB : ∀ f h : M → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 f → ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 2 h →
      Integrable (fun x : (𝓡∂ (m + 1)).boundary M =>
        f (x : M) * g.inner (x : M) (grad g h (x : M)) (Nn x)) S := by
    intro f h hf hh
    have h1 := TauCeti.integrable_boundaryFlux (n := m) (M := M)
      (X := fun x => f x • TauCeti.Manifold.mgradient (𝓡∂ (m + 1)) h x)
      (hf.smul_section (TauCeti.Manifold.contMDiff_mgradient (n := 1)
        (by rwa [one_add_one_eq_two]))).continuous (HasCompactSupport.of_compactSpace _)
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [grad_eq_mgradient, real_inner_smul_left]
    rfl
  have hRe : ∀ (w : M → ℂ) (k : ℕ∞ω), ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) k w →
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) k (fun x => (w x).re) :=
    fun w k hw => Complex.reCLM.contMDiff.comp hw
  have hIm : ∀ (w : M → ℂ) (k : ℕ∞ω), ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) k w →
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) k (fun x => (w x).im) :=
    fun w k hw => Complex.imCLM.contMDiff.comp hw
  have ha := hRe u 1 hu
  have hb := hIm u 1 hu
  have hc := hRe v 2 hv
  have hd := hIm v 2 hv
  have hc1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 (fun x => (v x).re) := hc.of_le (by norm_num)
  have hd1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 (fun x => (v x).im) := hd.of_le (by norm_num)
  have hv1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) 1 v := hv.of_le (by norm_num)
  have E1 := Gr _ _ ha hc
  have E2 := Gr _ _ hb hd
  have E3 := Gr _ _ ha hd
  have E4 := Gr _ _ hb hc
  have I1 := IL _ _ ha hc
  have I2 := IL _ _ hb hd
  have I3 := IL _ _ ha hd
  have I4 := IL _ _ hb hc
  have P1 := IP _ _ ha hc1
  have P2 := IP _ _ hb hd1
  have P3 := IP _ _ ha hd1
  have P4 := IP _ _ hb hc1
  have B1 := IB _ _ ha hc
  have B2 := IB _ _ hb hd
  have B3 := IB _ _ ha hd
  have B4 := IB _ _ hb hc
  have pw1 : ∀ x, u x * laplaceC g v x =
      (((u x).re * TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) (fun y => (v y).re) x -
        (u x).im * TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) (fun y => (v y).im) x : ℝ) : ℂ) +
      Complex.I * (((u x).re * TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) (fun y => (v y).im) x +
        (u x).im * TauCeti.Manifold.laplaceBeltrami (𝓡∂ (m + 1)) (fun y => (v y).re) x : ℝ) : ℂ) := by
    intro x
    simp only [laplaceC]
    apply Complex.ext <;> simp <;> ring
  have pw2 : ∀ x, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((gram g x)⁻¹ i j : ℝ) : ℂ) *
          (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) u x (basisAt x i)) *
          (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x (basisAt x j)) =
      ((g.inner x (grad g (fun y => (u y).re) x) (grad g (fun y => (v y).re) x) -
        g.inner x (grad g (fun y => (u y).im) x) (grad g (fun y => (v y).im) x) : ℝ) : ℂ) +
      Complex.I * ((g.inner x (grad g (fun y => (u y).re) x) (grad g (fun y => (v y).im) x) +
        g.inner x (grad g (fun y => (u y).im) x) (grad g (fun y => (v y).re) x) : ℝ) : ℂ) := by
    intro x
    rw [sum_mul_complex (fun i j => (gram g x)⁻¹ i j)
      (fun i => (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) u x (basisAt x i)))
      (fun j => (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v x (basisAt x j)))]
    simp only [inner_grad_eq, ← mfderiv_re_apply hu, ← mfderiv_im_apply hu,
      ← mfderiv_re_apply hv1, ← mfderiv_im_apply hv1]
  have pw3 : ∀ x : (𝓡∂ (m + 1)).boundary M, u (x : M) * (show ℂ from
        mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v (x : M) (Nn x)) =
      (((u (x : M)).re * g.inner (x : M) (grad g (fun y => (v y).re) (x : M)) (Nn x) -
        (u (x : M)).im * g.inner (x : M) (grad g (fun y => (v y).im) (x : M)) (Nn x) : ℝ) : ℂ) +
      Complex.I * (((u (x : M)).re * g.inner (x : M) (grad g (fun y => (v y).im) (x : M)) (Nn x) +
        (u (x : M)).im * g.inner (x : M) (grad g (fun y => (v y).re) (x : M)) (Nn x) : ℝ) : ℂ) := by
    intro x
    exact mfderiv_mul_split g hv1 (x : M) (Nn x) (u (x : M))
  rw [integral_congr_ae (Filter.Eventually.of_forall pw1),
    integral_congr_ae (Filter.Eventually.of_forall pw2),
    integral_congr_ae (Filter.Eventually.of_forall pw3)]
  rw [integral_combo I1 I2 I3 I4, integral_combo P1 P2 P3 P4, integral_combo B1 B2 B3 B4]
  have c1 := congrArg (fun r : ℝ => (r : ℂ)) E1
  have c2 := congrArg (fun r : ℝ => (r : ℂ)) E2
  have c3 := congrArg (fun r : ℝ => (r : ℂ)) E3
  have c4 := congrArg (fun r : ℝ => (r : ℂ)) E4
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg] at c1 c2 c3 c4 ⊢
  linear_combination c1 - c2 + Complex.I * c3 + Complex.I * c4

end ComplexGreen2


end LocalCalderon
