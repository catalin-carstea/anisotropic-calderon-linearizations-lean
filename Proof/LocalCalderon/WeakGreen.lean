module

public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.Divergence
public import Proof.LocalCalderon.WeakGreenHalf
public import Proof.LocalCalderon.WeakGreenChart
public import Proof.LocalCalderon.WeakGreenLp
public import Proof.LocalCalderon.WeakGreenData
import Mathlib
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Boundary.Flux

/-! # The weak divergence formula for `H²` functions with trace

For `u` with `H2Trace u Du h`, a smooth function `φ` and a smooth vector field `X`,
`∫ (φ Du(X) + u (dφ(X) + φ div X)) = ∫_{∂M} h φ ⟨X, N⟩`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology

section HPartIntegral

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- Real divergence identity for the smooth part, with integrability. -/
theorem integral_hpart_real (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ f)
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% Y)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    Integrable (fun x => (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (Y x)) +
        f x * TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x) μ ∧
      Integrable (fun x : (𝓡∂ (m + 1)).boundary M =>
        f (x : M) * inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x))
        (TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)) ∧
      (∫ x, ((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (Y x)) +
        f x * TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x) ∂μ) =
      ∫ x : (𝓡∂ (m + 1)).boundary M,
        f (x : M) * inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x)
          ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  haveI := hμ.isFiniteMeasure
  have hY1 : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 1 (T% Y) := hY.of_le (by simp)
  have hf1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) 1 f := hf.of_le (by simp)
  have hfY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 1 (T% (fun x => f x • Y x)) :=
    hf1.smul_section hY1
  have hpt : ∀ x, TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => f x • Y x) x =
      (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (Y x)) +
        f x * TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x := fun x => by
    have := TauCeti.Manifold.divergence_smul_function (I := 𝓡∂ (m + 1)) f Y x
      ((hf1.mdifferentiableAt (by simp)) : MDifferentiableAt _ _ f x)
      ((hY1 x).mdifferentiableAt (by simp))
    exact this.trans (add_comm _ _)
  have hI1 : Integrable (fun x => (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (Y x)) +
        f x * TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x) μ := by
    have hc := TauCeti.Manifold.continuous_divergence hfY
    refine (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr ?_
    exact Eventually.of_forall hpt
  have hbd := TauCeti.integrable_boundaryFlux (n := m) (M := M) (X := fun x => f x • Y x)
    hfY.continuous (HasCompactSupport.of_compactSpace _)
  have hbd' : (fun x : (𝓡∂ (m + 1)).boundary M =>
      inner ℝ (f (x : M) • Y (x : M)) (TauCeti.outwardUnitNormal x)) =
      fun x : (𝓡∂ (m + 1)).boundary M => f (x : M) * inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) := by
    funext x; exact real_inner_smul_left _ _ _
  rw [hbd'] at hbd
  refine ⟨hI1, hbd, ?_⟩
  have h := integral_divergence_eq_boundary g hμ hfY
  rw [integral_congr_ae (Eventually.of_forall hpt)] at h
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun x : (𝓡∂ (m + 1)).boundary M => by
    simp only [real_inner_smul_left])

/-- Complex divergence identity for the smooth part, with integrability. -/
theorem integral_hpart (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {h : M → ℂ} (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h)
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% Y)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    Integrable (fun x => (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h x (Y x)) +
        h x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) μ ∧
      Integrable (fun x : (𝓡∂ (m + 1)).boundary M =>
        h (x : M) * ((inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ))
        (TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)) ∧
      (∫ x, ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h x (Y x)) +
        h x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) ∂μ) =
      ∫ x : (𝓡∂ (m + 1)).boundary M,
        h (x : M) * ((inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ)
          ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have hre : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ (fun x => (h x).re) :=
    Complex.reCLM.contDiff.comp_contMDiff hh
  have him : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ (fun x => (h x).im) :=
    Complex.imCLM.contDiff.comp_contMDiff hh
  obtain ⟨hA, hAb, hAe⟩ := integral_hpart_real g hμ hre hY
  obtain ⟨hB, hBb, hBe⟩ := integral_hpart_real g hμ him hY
  have hh1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) 1 h := hh.of_le (by simp)
  have pw : ∀ x, ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h x (Y x)) +
        h x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) =
      ((((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => (h y).re) x (Y x)) +
        (h x).re * TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℝ)) : ℂ) +
      Complex.I * ((((show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (fun y => (h y).im) x (Y x)) +
        (h x).im * TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℝ)) : ℂ) := by
    intro x
    rw [mfderiv_re_apply hh1 x (Y x), mfderiv_im_apply hh1 x (Y x)]
    generalize (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h x (Y x)) = q
    apply Complex.ext <;> simp
  have pb : ∀ x : (𝓡∂ (m + 1)).boundary M,
      h (x : M) * ((inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ) =
      (((h (x : M)).re * inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ) +
      Complex.I * (((h (x : M)).im * inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ) := by
    intro x
    apply Complex.ext <;> simp
  have hint : Integrable (fun x => (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h x (Y x)) +
        h x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) μ := by
    refine Integrable.congr ((hA.ofReal (𝕜 := ℂ)).add ((hB.ofReal (𝕜 := ℂ)).const_mul Complex.I)) ?_
    exact Eventually.of_forall fun x => (pw x).symm
  have hbint : Integrable (fun x : (𝓡∂ (m + 1)).boundary M =>
      h (x : M) * ((inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ))
      (TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)) := by
    refine Integrable.congr ((hAb.ofReal (𝕜 := ℂ)).add ((hBb.ofReal (𝕜 := ℂ)).const_mul Complex.I)) ?_
    exact Eventually.of_forall fun x => (pb x).symm
  refine ⟨hint, hbint, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall pw),
    integral_congr_ae (Eventually.of_forall pb), integral_ofReal_add_I hA hB,
    integral_ofReal_add_I hAb hBb, hAe, hBe]

end HPartIntegral

section ZeroTrace

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- The form `Du - dh`. -/
def zeroForm (Du : Form (m + 1) M) (h : M → ℂ) : Form (m + 1) M := fun x =>
  let L : TangentSpace (𝓡∂ (m + 1)) x →L[ℝ] ℂ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h x
  Du x - L

theorem zeroForm_apply (Du : Form (m + 1) M) (h : M → ℂ) (x : M)
    (v : TangentSpace (𝓡∂ (m + 1)) x) :
    zeroForm Du h x v = Du x v - (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h x v) := rfl

theorem integrable_mul_divergence (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {w : M → ℂ} (hw : Integrable w μ) {Z : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hZ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 1 (T% Z)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    Integrable (fun x => w x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Z x : ℂ)) μ := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have hc : Continuous (fun x => (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Z x : ℂ)) :=
    Complex.continuous_ofReal.comp (TauCeti.Manifold.continuous_divergence hZ)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact hw.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall fun x => hC x (mem_univ x))

/-- **The zero-trace part.** For `H2Trace u Du h`, the weak divergence formula for `u - h` has
no boundary term. -/
theorem integral_zeroTrace (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (hu : H2Trace u Du h)
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% Y)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    (∫ x, (zeroForm Du h x (Y x) +
        (u x - h x) * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) ∂μ) = 0 := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  haveI := g.isContMDiffRiemannianBundle
  haveI := hμ.isFiniteMeasure
  haveI : IsManifold (𝓡∂ (m + 1)) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ (m + 1)) ∞ M)
  have hm1 : IsManifold (𝓡∂ (m + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ι, _, c, Z, hZ, hK, hsub, hsum⟩ :=
    (show HasCompactSupport (β := E (m + 1)) Y from HasCompactSupport.of_compactSpace _).exists_subordinate_vectorField_sum
      (𝓡∂ (m + 1)) hY
      (U := fun x => (chartAt (EuclideanHalfSpace (m + 1)) x).source)
      (fun x _ => chart_source_mem_nhds (EuclideanHalfSpace (m + 1)) x)
  have hZ1 : ∀ j, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 1 (T% (Z j)) :=
    fun j => (hZ j).of_le (by simp)
  have hZ0 : ∀ j, ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent 0 (T% (Z j)) :=
    fun j => (hZ j).of_le (by simp)
  have hdiv : ∀ x, TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x =
      ∑ j, TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (Z j) x := fun x => by
    rw [← TauCeti.Manifold.divergence_finsetSum (𝓡∂ (m + 1)) Finset.univ Z x fun j _ =>
      ((hZ1 j) x).mdifferentiableAt one_ne_zero]
    exact congrArg (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) · x) (funext hsum)
  have hpt : ∀ x, zeroForm Du h x (Y x) +
        (u x - h x) * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ) =
      ∑ j, (zeroForm Du h x (Z j x) +
        (u x - h x) * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (Z j) x : ℂ)) := fun x => by
    rw [hsum x, map_sum, Finset.sum_add_distrib, hdiv x]
    simp [Finset.mul_sum, ← hsum x]
  have hwint : Integrable (fun x => u x - h x) μ :=
    ((hu.memLp_two hμ).integrable one_le_two).sub
      (hh.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hDL : ∀ p : M, ∀ k : Fin (m + 1), LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun z => zeroForm Du h ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k)) :=
    fun p k => ((H2Trace.zeroTrace_data hh hu p).2.1 k).congr fun z _ => rfl
  have hint : ∀ j, Integrable (fun x => zeroForm Du h x (Z j x) +
        (u x - h x) * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (Z j) x : ℂ)) μ := fun j =>
    (((hμ.memLp_form_of_localL2 hDL (hZ0 j)).integrable one_le_two)).add
      (integrable_mul_divergence g hμ hwint (hZ1 j))
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ fun j _ => hint j]
  refine Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨hL, hdw, hby⟩ := H2Trace.zeroTrace_data hh hu (c j)
  exact integral_form_add_div_eq_zero g hμ (c j) (hZ j) (hK j) (hsub j)
    (w := fun x => u x - h x) (Dw := zeroForm Du h)
    (dw := fun k z => Du ((extChartAt (𝓡∂ (m + 1)) (c j)).symm z) (frame (c j) z k) - dhk h (c j) k z)
    (fun z _ k => rfl) hL hdw hby

/-- Integrability of the zero-trace integrand. -/
theorem integrable_zeroTrace_term (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (hu : H2Trace u Du h)
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% Y)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    Integrable (fun x => zeroForm Du h x (Y x) +
        (u x - h x) * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) μ := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  haveI := hμ.isFiniteMeasure
  have hwint : Integrable (fun x => u x - h x) μ :=
    ((hu.memLp_two hμ).integrable one_le_two).sub
      (hh.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hDL : ∀ p : M, ∀ k : Fin (m + 1), LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun z => zeroForm Du h ((extChartAt (𝓡∂ (m + 1)) p).symm z) (frame p z k)) :=
    fun p k => ((H2Trace.zeroTrace_data hh hu p).2.1 k).congr fun z _ => rfl
  exact (((hμ.memLp_form_of_localL2 hDL (hY.of_le (by simp))).integrable one_le_two)).add
    (integrable_mul_divergence g hμ hwint (hY.of_le (by simp)))

/-- **The weak divergence formula for real vector fields.** -/
theorem integral_weak_real (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (hu : H2Trace u Du h)
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% Y)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    Integrable (fun x => Du x (Y x) +
        u x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) μ ∧
      Integrable (fun x : (𝓡∂ (m + 1)).boundary M =>
        h (x : M) * ((inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ))
        (TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)) ∧
      (∫ x, (Du x (Y x) + u x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) ∂μ) =
      ∫ x : (𝓡∂ (m + 1)).boundary M,
        h (x : M) * ((inner ℝ (Y (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ)
          ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  obtain ⟨hHi, hHb, hHe⟩ := integral_hpart g hμ hh hY
  have hZi := integrable_zeroTrace_term g hμ hh hu hY
  have hpt : ∀ x, Du x (Y x) + u x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ) =
      (zeroForm Du h x (Y x) +
        (u x - h x) * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) +
      ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) h x (Y x)) +
        h x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x : ℂ)) := fun x => by
    rw [zeroForm_apply]; ring
  refine ⟨(hZi.add hHi).congr (Eventually.of_forall fun x => (hpt x).symm), hHb, ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hZi hHi,
    integral_zeroTrace g hμ hh hu hY, hHe, zero_add]

end ZeroTrace

section Final

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem divergence_smul_real (g : Metric (m + 1) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ f)
    {Y : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hY : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% Y)) (x : M) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => f x • Y x) x =
      (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x (Y x)) +
        f x * TauCeti.Manifold.divergence (𝓡∂ (m + 1)) Y x := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have := TauCeti.Manifold.divergence_smul_function (I := 𝓡∂ (m + 1)) f Y x
    ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mdifferentiableAt (by simp) : MDifferentiableAt _ _ f x)
    (((hY.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) x).mdifferentiableAt (by simp))
  exact this.trans (add_comm _ _)

/-- **The weak divergence formula.** -/
theorem integral_weak_divergence (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (hu : H2Trace u Du h)
    {φ : M → ℂ} (hφ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ φ)
    {X : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hX : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% X)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    (∫ x, (φ x * Du x (X x) + u x * ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) φ x (X x)) +
        φ x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) X x : ℂ))) ∂μ) =
      ∫ x : (𝓡∂ (m + 1)).boundary M, h x * φ x *
        ((inner ℝ (X (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ)
          ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have hre : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ (fun x => (φ x).re) :=
    Complex.reCLM.contDiff.comp_contMDiff hφ
  have him : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ) ∞ (fun x => (φ x).im) :=
    Complex.imCLM.contDiff.comp_contMDiff hφ
  have hφ1 : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) 1 φ := hφ.of_le (by simp)
  have hY₁ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% (fun x => (φ x).re • X x)) :=
    hre.smul_section hX
  have hY₂ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% (fun x => (φ x).im • X x)) :=
    him.smul_section hX
  obtain ⟨hi₁, hb₁, he₁⟩ := integral_weak_real g hμ hh hu hY₁
  obtain ⟨hi₂, hb₂, he₂⟩ := integral_weak_real g hμ hh hu hY₂
  have pw : ∀ x, φ x * Du x (X x) + u x * ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) φ x (X x)) +
        φ x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) X x : ℂ)) =
      (Du x ((φ x).re • X x) + u x *
        (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => (φ x).re • X x) x : ℂ)) +
      Complex.I * (Du x ((φ x).im • X x) + u x *
        (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => (φ x).im • X x) x : ℂ)) := by
    intro x
    rw [divergence_smul_real g hre hX x, divergence_smul_real g him hX x,
      mfderiv_re_apply hφ1 x (X x), mfderiv_im_apply hφ1 x (X x), map_smul, map_smul]
    generalize (show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) φ x (X x)) = q
    have hφx : φ x = ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ) := by
      apply Complex.ext <;> simp
    have hq : q = (q.re : ℂ) + Complex.I * (q.im : ℂ) := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hφx, hq]
    simp only [Complex.real_smul]
    push_cast
    ring
  have pb : ∀ x : (𝓡∂ (m + 1)).boundary M,
      h (x : M) * φ (x : M) * ((inner ℝ (X (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ) =
      h (x : M) * ((inner ℝ ((φ (x : M)).re • X (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ) +
      Complex.I * (h (x : M) *
        ((inner ℝ ((φ (x : M)).im • X (x : M)) (TauCeti.outwardUnitNormal x) : ℝ) : ℂ)) := by
    intro x
    rw [real_inner_smul_left, real_inner_smul_left]
    conv_lhs => rw [show φ (x : M) = ((φ (x : M)).re : ℂ) + Complex.I * ((φ (x : M)).im : ℂ) from
      Complex.ext (by simp) (by simp)]
    push_cast
    ring
  rw [integral_congr_ae (Eventually.of_forall pw), integral_add hi₁ (hi₂.const_mul Complex.I),
    integral_const_mul, he₁, he₂,
    integral_congr_ae (Eventually.of_forall pb), integral_add hb₁ (hb₂.const_mul Complex.I),
    integral_const_mul]

end Final

end LocalCalderon
