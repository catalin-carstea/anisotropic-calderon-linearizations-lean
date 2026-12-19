module

public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.Divergence
public import Proof.LocalCalderon.WeakGreen
public import Proof.LocalCalderon.GaugeSufficiencyLaplace
public import Proof.LocalCalderon.GaugeSufficiencyPoint
import Mathlib

/-! # The weak divergence term for the gradient of the conformal factor -/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Matrix
open scoped ContDiff Manifold Topology

section Bdry

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

theorem contMDiff_grad (g : Metric (m + 1) M) {c : M → ℝ}
    (hc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ c) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% (fun x => grad g c x)) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  haveI hinfty := g.isContMDiffRiemannianBundle
  have := TauCeti.Manifold.contMDiff_mgradient_infty (I := 𝓡∂ (m + 1)) hc
  simpa only [grad_eq_mgradient] using this

theorem normal_deriv_zero_aux (g : Metric (m + 1) M) (p : M) {y : E (m + 1)}
    (hy : y ∈ (extChartAt (𝓡∂ (m + 1)) p).target) (c : M → ℝ)
    (hb : (extChartAt (𝓡∂ (m + 1)) p).symm y ∈ (𝓡∂ (m + 1)).boundary M)
    (hflux : flux g c p 0 y = 0) :
    letI := g.rb
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c ((extChartAt (𝓡∂ (m + 1)) p).symm y)
      (TauCeti.outwardUnitNormal (⟨_, hb⟩ : (𝓡∂ (m + 1)).boundary M) :
        TangentSpace (𝓡∂ (m + 1)) ((extChartAt (𝓡∂ (m + 1)) p).symm y)) = 0 := by
  letI := g.rb
  rw [outwardNormal_chart g p hy hb c]
  unfold flux at hflux
  have hdet : 0 < Real.sqrt (coeff g p y).det := Real.sqrt_pos.2 (coeff_det_pos g p hy)
  have hs : ∑ j, (coeff g p y)⁻¹ 0 j *
      (show ℝ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c ((extChartAt (𝓡∂ (m + 1)) p).symm y)
        (frame p y j)) = 0 := by
    have := (mul_eq_zero.mp hflux).resolve_left hdet.ne'
    exact this
  exact (congrArg (fun t : ℝ => -((Real.sqrt ((coeff g p y)⁻¹ 0 0))⁻¹) * t) hs).trans (mul_zero _)

theorem normal_deriv_zero (g : Metric (m + 1) M) (c : M → ℝ) (x : M)
    (hb : x ∈ (𝓡∂ (m + 1)).boundary M)
    (hflux : flux g c x 0 (extChartAt (𝓡∂ (m + 1)) x x) = 0) :
    letI := g.rb
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x
      (TauCeti.outwardUnitNormal (⟨x, hb⟩ : (𝓡∂ (m + 1)).boundary M) :
        TangentSpace (𝓡∂ (m + 1)) x) = 0 := by
  have hy := mem_extChartAt_target (I := 𝓡∂ (m + 1)) x
  have key : ∀ x' : M, (extChartAt (𝓡∂ (m + 1)) x).symm (extChartAt (𝓡∂ (m + 1)) x x) = x' →
      ∀ hb' : x' ∈ (𝓡∂ (m + 1)).boundary M,
      letI := g.rb
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) c x'
        (TauCeti.outwardUnitNormal (⟨x', hb'⟩ : (𝓡∂ (m + 1)).boundary M) :
          TangentSpace (𝓡∂ (m + 1)) x') = 0 := by
    intro x' hx' hb'
    subst hx'
    exact normal_deriv_zero_aux g x hy c hb' hflux
  exact key x (extChartAt_to_inv (I := 𝓡∂ (m + 1)) x) hb

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- Integrability of the weak divergence integrand. -/
theorem integrable_weakE (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (hu : H2Trace u Du h)
    {φ : M → ℂ} (hφ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ φ)
    {X : (x : M) → TangentSpace (𝓡∂ (m + 1)) x}
    (hX : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)).tangent ∞ (T% X)) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    Integrable (fun x => (φ x * Du x (X x) + u x * ((show ℂ from
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) φ x (X x)) +
        φ x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) X x : ℂ)))) μ := by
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
  obtain ⟨hi₁, -, -⟩ := integral_weak_real g hμ hh hu hY₁
  obtain ⟨hi₂, -, -⟩ := integral_weak_real g hμ hh hu hY₂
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
  exact (hi₁.add (hi₂.const_mul Complex.I)).congr (Filter.Eventually.of_forall fun x => (pw x).symm)

/-- With the gradient of `c` as the vector field and `∂_N c = 0` on the part `Γ` of the boundary
where the trace is supported, the weak divergence integral vanishes. -/
theorem integral_weakE_zero (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ} {Γ : Set M}
    (hh : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ h) (hsupp : Supported (n := m + 1) Γ h)
    (hu : H2Trace u Du h) {c : M → ℝ} (hc : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ c)
    (hflux : ∀ x ∈ Γ, flux g c x 0 (extChartAt (𝓡∂ (m + 1)) x x) = 0)
    {φ : M → ℂ} (hφ : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ φ) :
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    (∫ x, (φ x * Du x (grad g c x) + u x * ((show ℂ from
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) φ x (grad g c x)) +
        φ x * (TauCeti.Manifold.divergence (𝓡∂ (m + 1)) (fun x => grad g c x) x : ℂ))) ∂μ) = 0 := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  rw [integral_weak_divergence g hμ hh hu hφ (contMDiff_grad g hc)]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Pi.zero_apply]
  by_cases hx : (x : M) ∈ Γ
  · have h0 := normal_deriv_zero g c (x : M) x.2 (hflux _ hx)
    have : (inner ℝ (grad g c (x : M)) (TauCeti.outwardUnitNormal x :
        TangentSpace (𝓡∂ (m + 1)) (x : M)) : ℝ) = 0 := by
      rw [Metric.rb_inner, inner_grad_left]
      exact h0
    simp only [this]
    simp
  · have : h (x : M) = 0 := by
      have hn : x ∉ tsupport (fun x : (𝓡∂ (m + 1)).boundary M => h x) := fun hxt => hx (hsupp hxt)
      exact image_eq_zero_of_notMem_tsupport (f := fun x : (𝓡∂ (m + 1)).boundary M => h x) hn
    simp [this]

end Bdry
end LocalCalderon
