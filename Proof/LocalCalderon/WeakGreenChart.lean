module

public import Proof.LocalCalderon.Divergence
public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.WeakGreenHalf
import Mathlib
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
public import TauCeti.Geometry.Manifold.VectorField.Chart.Flux

/-! Chart reduction for the weak divergence formula: for a smooth vector field `Y` supported in
one chart, the integral of `Dw(Y) + w div Y` becomes a sum of half-space integrals
`∫ (Ψₖ dwₖ + ∂ₖΨₖ w)` against the (extended) chart fluxes `Ψₖ` of `Y`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

section Chart

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

/-- The standard basis of the model space as a `Module.Basis`. -/
abbrev stdB (m : ℕ) : Module.Basis (Fin (m + 1)) ℝ (E (m + 1)) :=
  (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis

theorem stdB_apply (k : Fin (m + 1)) : stdB m k = axis k := by
  simp [stdB, axis]

/-- The density-weighted chart flux of `Y` at `p`, for Tau Ceti's standard chart volume density
of `g`. -/
def metricFlux (g : Metric (m + 1) M) (p : M) (Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x)
    (k : Fin (m + 1)) : E (m + 1) → ℝ :=
  letI := g.rb
  (stdB m).chartFlux (TauCeti.stdChartVolumeDensity (I := 𝓡∂ (m + 1)) p) p Y k

theorem localFrame_stdB (p : M) {z : E (m + 1)} (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target)
    (k : Fin (m + 1)) :
    (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).localFrame (stdB m) k
      ((extChartAt (𝓡∂ (m + 1)) p).symm z) = frame p z k := by
  have hx : (extChartAt (𝓡∂ (m + 1)) p).symm z ∈
      (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡∂ (m + 1)) p]
    exact (extChartAt (𝓡∂ (m + 1)) p).map_target hz
  rw [Bundle.Trivialization.localFrame_apply_of_mem_baseSet _ _ hx, TauCeti.Manifold.basisAt_apply,
    stdB_apply]
  exact symmL_axis_eq_frame p hz k

theorem sum_fderivWithin_metricFlux (g : Metric (m + 1) M) (p : M)
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% Y))
    {z : E (m + 1)} (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    ∑ k, fderivWithin ℝ (metricFlux g p Y k) (range (𝓡∂ (m + 1))) z (axis k) =
      Real.sqrt (coeff g p z).det *
        TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y ((extChartAt (𝓡∂ (m + 1)) p).symm z) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have hy : (extChartAt (𝓡∂ (m + 1)) p).symm z ∈
      (chartAt (EuclideanHalfSpace (m + 1)) p).source := by
    rw [← extChartAt_source (𝓡∂ (m + 1))]
    exact (extChartAt (𝓡∂ (m + 1)) p).map_target hz
  have hy' : (extChartAt (𝓡∂ (m + 1)) p).symm z ∈
      (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).baseSet := by
    simpa using hy
  rw [← stdDensity_eq_sqrt_det_coeff g p hz,
    TauCeti.stdChartVolumeDensity_mul_divergence p hy' ((hY _).mdifferentiableAt (by simp))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (stdB m).fderivWithin_chartFlux_apply_eq_mvfderiv
    (TauCeti.stdChartVolumeDensity (I := 𝓡∂ (m + 1)) p) (X := Y) k hz
  simp only [stdB_apply] at this
  unfold metricFlux
  rw [this]

/-- The coordinate function of a vector field in the chart frame. -/
def frameCoeff (p : M) (Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x) (k : Fin (m + 1)) (x : M) : ℝ :=
  (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).localFrameCoeff (𝓡∂ (m + 1))
    (stdB m) k x (Y x)

/-- Coordinates of the pairing of a form with a vector in the chart frame. -/
theorem form_apply_eq_sum_coeff (p : M)
    (Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x)
    {z : E (m + 1)} (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target) (Dw : Form (m + 1) M) :
    Dw ((extChartAt (𝓡∂ (m + 1)) p).symm z) (Y ((extChartAt (𝓡∂ (m + 1)) p).symm z)) =
      ∑ k, ((frameCoeff p Y k ((extChartAt (𝓡∂ (m + 1)) p).symm z) : ℝ) : ℂ) *
        Dw ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k) := by
  have hy' : (extChartAt (𝓡∂ (m + 1)) p).symm z ∈
      (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (𝓡∂ (m + 1)) p]
    exact (extChartAt (𝓡∂ (m + 1)) p).map_target hz
  have hsum := (trivializationAt (E (m + 1)) (TangentSpace (𝓡∂ (m + 1))) p).eq_sum_localFrameCoeff_smul
    (I := 𝓡∂ (m + 1)) (b := stdB m) (s := Y) hy'
  conv_lhs => rw [hsum]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [localFrame_stdB p hz k]
  simp [frameCoeff, Complex.real_smul]

theorem form_apply_eq_sum (g : Metric (m + 1) M) (p : M)
    (Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x)
    {z : E (m + 1)} (hz : z ∈ (extChartAt (𝓡∂ (m + 1)) p).target) (Dw : Form (m + 1) M) :
    letI := g.rb
    (Real.sqrt (coeff g p z).det : ℂ) * Dw ((extChartAt (𝓡∂ (m + 1)) p).symm z)
        (Y ((extChartAt (𝓡∂ (m + 1)) p).symm z)) =
      ∑ k, ((metricFlux g p Y k z : ℝ) : ℂ) * Dw ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k) := by
  letI := g.rb
  rw [form_apply_eq_sum_coeff p Y hz Dw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold metricFlux
  rw [Module.Basis.chartFlux_apply_of_mem _ _ _ hz, stdDensity_eq_sqrt_det_coeff g p hz]
  simp only [frameCoeff, Complex.ofReal_mul]
  ring

theorem extChartAt_target_eq_inter (p : M) :
    ∃ O, IsOpen O ∧ (extChartAt (𝓡∂ (m + 1)) p).target = O ∩ range (𝓡∂ (m + 1)) :=
  ⟨((𝓡∂ (m + 1)).symm) ⁻¹' (chartAt (EuclideanHalfSpace (m + 1)) p).target,
    (chartAt (EuclideanHalfSpace (m + 1)) p).open_target.preimage (𝓡∂ (m + 1)).continuous_symm,
    extChartAt_target (𝓡∂ (m + 1)) p⟩

/-- **Chart weak divergence identity.** In one chart, for a smooth vector field `Y` supported in
the chart, `∫ (Dw(Y) + w div Y) dμ = 0` whenever `w` has coordinate derivatives `dwₖ` (the
values of `Dw` on the chart frame) with the integration-by-parts identity against test
functions touching the face, in every direction. -/
theorem integral_form_add_div_eq_zero [MeasurableSpace M] [BorelSpace M] (g : Metric (m + 1) M)
    {μ : Measure M} (hμ : MetricVolume g μ) (p : M)
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% Y))
    (hc : HasCompactSupport (β := E (m + 1)) Y)
    (hs : tsupport (α := E (m + 1)) Y ⊆ (chartAt (EuclideanHalfSpace (m + 1)) p).source)
    {w : M → ℂ} {Dw : Form (m + 1) M} {dw : Fin (m + 1) → E (m + 1) → ℂ}
    (hDw : ∀ z ∈ (extChartAt (𝓡∂ (m + 1)) p).target, ∀ k,
      Dw ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k) = dw k z)
    (hL : LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun y => w ((extChartAt (𝓡∂ (m + 1)) p).symm y)))
    (hdw : ∀ k, LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target (dw k))
    (hby : ∀ k, ByParts (extChartAt (𝓡∂ (m + 1)) p).target k
      (fun y => w ((extChartAt (𝓡∂ (m + 1)) p).symm y)) (dw k)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    (∫ x, (Dw x (Y x) + w x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) ∂μ) = 0 := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  haveI := g.isContMDiffRiemannianBundle
  haveI : IsManifold (𝓡∂ (m + 1)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ (m + 1)) ∞ M)
  set e := extChartAt (𝓡∂ (m + 1)) p with he
  obtain ⟨O, hO, hOT⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have hsrc : tsupport (α := E (m + 1)) Y ⊆ e.source := by rwa [he, extChartAt_source]
  have hvan : ∀ x, x ∉ e.source →
      Dw x (Y x) + w x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ) = 0 := by
    intro x hx
    have hxs : x ∉ tsupport (α := E (m + 1)) Y := fun h => hx (hsrc h)
    have h0 : Y x = (0 : TangentSpace (𝓡∂ (m + 1)) x) := image_eq_zero_of_notMem_tsupport hxs
    rw [h0, ContinuousLinearMap.map_zero,
      TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport _ hxs]
    simp
  rw [hμ.integral_chart p hvan]
  have hTm : MeasurableSet e.target := measurableSet_extChartAt_target p
  have hdata : ∀ k, ContDiffOn ℝ ∞ (metricFlux g p Y k) (range (𝓡∂ (m + 1))) ∧
      HasCompactSupport (metricFlux g p Y k) ∧
      tsupport (metricFlux g p Y k) ⊆ e '' tsupport (α := E (m + 1)) Y := fun k =>
    (stdB m).contDiffOn_hasCompactSupport_chartFlux (k := ∞)
      (TauCeti.contMDiffOn_stdChartVolumeDensity (n := ∞) p) hY.contMDiffOn hc hs k
  have himg : e '' tsupport (α := E (m + 1)) Y ⊆ e.target :=
    (e.mapsTo.mono_left hsrc).image_subset
  have hTO : e.target ⊆ O := hOT ▸ inter_subset_left
  choose Ψ hΨ using fun k => exists_test_of_contDiffOn hO (hdata k).1 (hdata k).2.1
    (((hdata k).2.2.trans himg).trans hTO)
  have hΨs : ∀ k, tsupport (Ψ k) ∩ range (𝓡∂ (m + 1)) ⊆ e.target := fun k =>
    (inter_subset_inter_left _ (hΨ k).2.2.1).trans (by rw [hOT])
  have hpt : ∀ z ∈ e.target,
      Real.sqrt (coeff g p z).det • (Dw (e.symm z) (Y (e.symm z)) +
          w (e.symm z) * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y (e.symm z) : ℂ)) =
        ∑ k, (metricFlux g p Y k z • dw k z +
          fderivWithin ℝ (metricFlux g p Y k) (range (𝓡∂ (m + 1))) z (axis k) • w (e.symm z)) := by
    intro z hz
    have h1 := form_apply_eq_sum g p Y hz Dw
    have h2 := sum_fderivWithin_metricFlux g p hY hz
    have h2' : ((Real.sqrt (coeff g p z).det *
        TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y (e.symm z) : ℝ) : ℂ) =
        ∑ k, ((fderivWithin ℝ (metricFlux g p Y k) (range (𝓡∂ (m + 1))) z (axis k) : ℝ) : ℂ) := by
      rw [← h2]; push_cast; rfl
    simp only [Complex.real_smul, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hDw z hz k]
    · push_cast at h2'
      rw [mul_left_comm, h2', Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hae := ae_pos_of_subset_range hTm (extChartAt_target_subset_range p)
  have hTD : ∃ O, IsOpen O ∧ e.target = O ∩ range (𝓡∂ (m + 1)) := ⟨O, hO, hOT⟩
  calc ∫ z in e.target, Real.sqrt (coeff g p z).det • (Dw (e.symm z) (Y (e.symm z)) +
          w (e.symm z) * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y (e.symm z) : ℂ))
      = ∫ z in e.target, ∑ k, (Ψ k z • dw k z +
          partialD k (Ψ k) z • w (e.symm z)) := by
        refine integral_congr_ae ?_
        filter_upwards [hae, ae_restrict_mem hTm] with z hz0 hzT
        rw [hpt z hzT]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hzH : z ∈ range (𝓡∂ (m + 1)) := extChartAt_target_subset_range p hzT
        rw [← (hΨ k).2.2.2 hzH, fderivWithin_eq_fderiv_of_eqOn (hΨ k).2.2.2 hz0]
        rfl
    _ = ∑ k, ∫ z in e.target, (Ψ k z • dw k z + partialD k (Ψ k) z • w (e.symm z)) :=
        integral_finsetSum _ fun k _ =>
          integrableOn_testPair hTD k hL (hdw k) (hΨ k).1 (hΨ k).2.1 (hΨs k)
    _ = 0 := Finset.sum_eq_zero fun k _ =>
        integral_testPair_eq_zero hTD hL (hdw k) (hby k) (hΨ k).1 (hΨ k).2.1 (hΨs k)

end Chart

end LocalCalderon
