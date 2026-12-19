module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalT5
public import Proof.LocalCalderon.GlobalCapVolume
public import Proof.LocalCalderon.GlobalG2
public import Proof.LocalCalderon.Divergence
import Mathlib
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry

/-! # T6: restrictions of enlarged solutions with sources in the cap are harmonic tests -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.T6
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon



section Lap

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓡∂ (m + 1)

/-- Laplace-Beltrami operator for the metric `g`. -/
def lap (g : Metric (m + 1) M) (v : M → ℝ) (x : M) : ℝ :=
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  TauCeti.Manifold.laplaceBeltrami J v x

theorem continuous_lap (g : Metric (m + 1) M) {v : M → ℝ} (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v) :
    Continuous (lap g v) := by
  letI := g.rb
  have := g.isContinuousRiemannianBundle
  have := g.isContMDiffRiemannianBundle_one
  exact TauCeti.Manifold.continuous_laplaceBeltrami (hv.of_le (by simp))

theorem green_bdry_zero (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {u v : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (hv : ContMDiff J 𝓘(ℝ, ℝ) ∞ v)
    (hb : EqOn u 0 ((J).boundary M)) :
    (∫ x, u x * lap g v x ∂μ) = -(∫ x, g.inner x (grad g u x) (grad g v x) ∂μ) := by
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have h := integral_green_first_real g hμ (hu.of_le (by simp)) (hv.of_le (by simp))
  have h0 : (∫ x : (J).boundary M,
      u (x : M) * g.inner (x : M) (grad g v (x : M)) (TauCeti.outwardUnitNormal x)
        ∂TauCeti.halfSpaceBoundaryVolume (n := m) (M := M)) = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [hb x.2]
  rw [h0, add_zero] at h
  exact h

/-- Interior equation of a Laplace solution. -/
theorem lap_eq_neg (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {η w : M → ℝ} (hη : ContMDiff J 𝓘(ℝ, ℝ) ∞ η) (hw : LaplaceSol g μ η w)
    {x₀ : M} (hx₀ : x₀ ∈ (J).interior M) : lap g w x₀ = -η x₀ := by
  haveI := hμ.isFiniteMeasure
  haveI : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  obtain ⟨hws, hwb, hweak⟩ := hw
  set F : M → ℝ := fun x => lap g w x + η x with hF
  have hFc : Continuous F := (continuous_lap g hws).add hη.continuous
  have key : ∀ φ : M → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ φ → EqOn φ 0 ((J).boundary M) →
      ∫ x, φ x * F x ∂μ = 0 := by
    intro φ hφ hφb
    have h1 := green_bdry_zero g hμ hφ hws hφb
    have h2 := hweak φ hφ hφb
    have hsymm : ∀ x, g.inner x (grad g φ x) (grad g w x) = g.inner x (grad g w x) (grad g φ x) :=
      fun x => g.symm x _ _
    have hi1 : Integrable (fun x => φ x * lap g w x) μ :=
      (hφ.continuous.mul (continuous_lap g hws)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x => φ x * η x) μ :=
      (hφ.continuous.mul hη.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [hF, mul_add]
    rw [integral_add hi1 hi2, h1]
    simp only [hsymm]
    rw [h2]
    simp only [mul_comm (φ _) (η _)]
    ring
  by_contra hne
  have hFne : F x₀ ≠ 0 := by
    intro h; apply hne; simp only [hF] at h; linarith
  set U : Set M := {x | 0 < F x * F x₀} ∩ (J).interior M with hU
  have hUo : IsOpen U := by
    refine (isOpen_lt continuous_const (hFc.mul continuous_const)).inter ?_
    exact ModelWithCorners.isOpen_interior (I := J) (M := M) (n := ∞) (by simp)
  have hx₀U : x₀ ∈ U := ⟨by simpa using mul_self_pos.2 hFne, hx₀⟩
  obtain ⟨f, hfs, hfr, hf0, hf1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed J
    (n := (⊤ : ℕ∞)) hUo.isClosed_compl (isClosed_singleton (x := x₀))
    (disjoint_singleton_right.2 (by simpa using hx₀U))
  have hfb : EqOn f 0 ((J).boundary M) := by
    intro x hx
    have : x ∈ Uᶜ := fun hxU => ((J).isInteriorPoint_iff_not_isBoundaryPoint x).1 hxU.2 hx
    exact (hf0 x).1 this
  have hz := key f hfs hfb
  have hnn : ∀ x, 0 ≤ f x * (F x * F x₀) := by
    intro x
    by_cases hx : x ∈ U
    · exact mul_nonneg (hfr ⟨x, rfl⟩).1 hx.1.le
    · simp [(hf0 x).1 hx]
  have hint : ∫ x, f x * (F x * F x₀) ∂μ = 0 := by
    have : ∀ x, f x * (F x * F x₀) = (f x * F x) * F x₀ := fun x => by ring
    simp only [this]
    rw [integral_mul_const, hz, zero_mul]
  have hcont : Continuous fun x => f x * (F x * F x₀) :=
    hfs.continuous.mul (hFc.mul continuous_const)
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 hint
  have h0 : (fun x => f x * (F x * F x₀)) = 0 :=
    (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 hae
  have := congrFun h0 x₀
  simp only [(hf1 x₀).1 rfl, one_mul, Pi.zero_apply] at this
  exact hFne (mul_self_eq_zero.1 this)

end Lap


section Iso

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓡∂ (m + 1)

theorem lap_ofWM (g : Metric (m + 1) M) {f : M → ℝ} (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (y : TauCeti.WithMetric g) :
    TauCeti.Manifold.laplaceBeltrami J (f ∘ TauCeti.WithMetric.ofWithMetric) y =
      lap g f (TauCeti.WithMetric.ofWithMetric y) := by
  letI := g.rb
  have := g.isContinuousRiemannianBundle
  have h1 := g.isContMDiffRiemannianBundle_one
  have hiso := (TauCeti.WithMetric.riemannianIsometry g).isLocalRiemannianIsometry
  have hc := TauCeti.WithMetric.coe_riemannianIsometry g
  have := hiso.laplaceBeltrami_comp (u := f) (x := y) (hf.contMDiffAt.of_le (by simp))
  simp only [hc] at this
  unfold lap
  convert this
  rfl



theorem lap_comp (g g' : Metric (m + 1) M) {emb : M → M}
    (hs : ContMDiff J J ∞ emb)
    (hinner : ∀ x (v w : TangentSpace J x),
      g'.inner (emb x) (mfderiv J J emb x v) (mfderiv J J emb x w) = g.inner x v w)
    {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    lap g (u ∘ emb) x = lap g' u (emb x) := by
  let Φ : TauCeti.WithMetric g → TauCeti.WithMetric g' :=
    fun x => TauCeti.WithMetric.toWithMetric g' (emb x.ofWithMetric)
  have hmd : ∀ x : TauCeti.WithMetric g, ∀ v : TangentSpace J x,
      mfderiv J J Φ x v = mfderiv J J emb x.ofWithMetric v := by
    intro x v
    have hA := (TauCeti.WithMetric.hasMFDerivAt_ofWithMetric (g := g) x)
    have hB := ((hs.mdifferentiable (by simp)) x.ofWithMetric).hasMFDerivAt
    have hC := TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := g') (emb x.ofWithMetric)
    have h1 := (HasMFDerivAt.comp x hC (HasMFDerivAt.comp x hB hA)).mfderiv
    change mfderiv J J Φ x v = _
    have : mfderiv J J Φ x = _ := h1
    rw [this]
    rfl
  have hΦinner : ∀ x (v w : TangentSpace J x),
      inner ℝ (mfderiv J J Φ x v) (mfderiv J J Φ x w) = inner ℝ v w := by
    intro x v w
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.inner_def, hmd, hmd]
    simp only [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    have e1 : ∀ u : TangentSpace J (Φ x).ofWithMetric,
        mfderiv J J (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → M) (Φ x) u = u :=
      fun u => TauCeti.WithMetric.mfderiv_ofWithMetric_apply (Φ x) u
    erw [e1, e1]
    exact hinner _ v w
  have hΦs : ContMDiff J J ∞ Φ :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp
      (hs.comp TauCeti.WithMetric.contMDiff_ofWithMetric)
  have hiso : TauCeti.IsLocalRiemannianIsometry J J Φ := by
    refine ⟨hΦs, fun y => ?_, hΦinner⟩
    have hinj : Function.Injective (mfderiv J J Φ y) := by
      intro a b hab
      have h0 : mfderiv J J Φ y (a - b) = 0 := by
        rw [map_sub, hab, sub_self]
      have := hΦinner y (a - b) (a - b)
      rw [h0, inner_zero_left] at this
      have h2 : inner ℝ (a - b) (a - b) = (0 : ℝ) := this.symm
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
    have hsurj : Function.Surjective (mfderiv J J Φ y) := by
      have := LinearMap.injective_iff_surjective
        (f := (mfderiv J J Φ y : E (m + 1) →L[ℝ] E (m + 1)).toLinearMap)
      exact this.1 hinj
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj), rfl⟩
  have hu' : ContMDiff J 𝓘(ℝ, ℝ) ∞ (u ∘ TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → ℝ) :=
    hu.comp TauCeti.WithMetric.contMDiff_ofWithMetric
  have key := hiso.laplaceBeltrami_comp (u := u ∘ TauCeti.WithMetric.ofWithMetric)
    (x := TauCeti.WithMetric.toWithMetric g x) (hu'.contMDiffAt.of_le (by simp))
  have e2 := lap_ofWM g' hu (Φ (TauCeti.WithMetric.toWithMetric g x))
  have e3 := lap_ofWM g (hu.comp hs) (TauCeti.WithMetric.toWithMetric g x)
  have hcomp : (u ∘ emb) ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g → M) =
      (u ∘ (TauCeti.WithMetric.ofWithMetric : TauCeti.WithMetric g' → M)) ∘ Φ := by
    funext y; simp [Φ]
  rw [hcomp] at e3
  rw [key, e2] at e3
  simpa [Φ] using e3.symm

end Iso


end LocalCalderon.Global.T6

namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- T6. Restrictions of enlarged solutions with sources in the cap are harmonic tests. -/
theorem harmonicTest_of_source : harmonicTest_of_sourceStmt n M := by
  intro _ _ _ _ _ _ Γ c g g' μ μ' hμ hμ' hg η w hη hηE hw
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  obtain ⟨hws, hwb, hweak⟩ := hw
  refine ⟨hws.comp c.smooth, ?_, ?_⟩
  · -- support
    intro x hx
    have hcl : IsClosed (((↑) : (𝓡∂ (m + 1)).boundary M → M) ⁻¹' c.Γ₀) :=
      c.isCompact_Γ₀.isClosed.preimage continuous_subtype_val
    have hsub : {x : (𝓡∂ (m + 1)).boundary M | (w ∘ c.emb) x ≠ 0} ⊆
        ((↑) : (𝓡∂ (m + 1)).boundary M → M) ⁻¹' c.Γ₀ := by
      intro y hy
      by_contra hyn
      have hyS : (y : M) ∉ c.Γstar := fun h => hyn (c.Γstar_sub h)
      apply hy
      simp only [Function.comp]
      rw [c.fixed y y.2 hyS]
      exact hwb y.2
    have : x ∈ closure {x : (𝓡∂ (m + 1)).boundary M | (w ∘ c.emb) x ≠ 0} := hx
    exact c.Γ₀_sub (closure_minimal hsub hcl this)
  · intro v hv hvb
    have hvs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ v := hv
    have hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ (w ∘ c.emb) := hws.comp c.smooth
    have hgr := T6.green_bdry_zero g hμ hvs hu hvb
    have hsymm : ∀ x, g.inner x (grad g (w ∘ c.emb) x) (grad g v x) =
        g.inner x (grad g v x) (grad g (w ∘ c.emb) x) := fun x => g.symm x _ _
    simp only [hsymm]
    have hnull := G2.boundary_null hμ
    have hae : ∀ᵐ x ∂μ, x ∉ (𝓡∂ (m + 1)).boundary M := by
      exact measure_eq_zero_iff_ae_notMem.1 hnull
    have hz : (∫ x, v x * T6.lap g (w ∘ c.emb) x ∂μ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with x hx
      have hxi : x ∈ (𝓡∂ (m + 1)).interior M :=
        ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).2 hx
      have hex : c.emb x ∈ (𝓡∂ (m + 1)).interior M \ closure c.E := by
        rw [← c.range_interior]; exact ⟨x, hxi, rfl⟩
      rw [T6.lap_comp g g' c.smooth hg hws, T6.lap_eq_neg g' hμ' hη ⟨hws, hwb, hweak⟩ hex.1]
      have : η (c.emb x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hex.2 (subset_closure (hηE h)))
      simp [this]
    rw [hz] at hgr
    linarith

end LocalCalderon.Global
