module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalG11Sol
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GlobalG7Main
import Proof.LocalCalderon.GlobalG11Local
import Proof.LocalCalderon.GlobalG11K0Patch
import Proof.LocalCalderon.GlobalPatchG5Ucp
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.GreenBdSmoothWeak
import Proof.LocalCalderon.GlobalG11Interior
import Proof.LocalCalderon.GlobalPatchMetric
import Proof.LocalCalderon.GlobalPatchG5Patch
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.Thm21CrossOps
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
public import Proof.LocalCalderon.GlobalG11Patch
public import Proof.LocalCalderon.Thm21LeavesMag
import Proof.LocalCalderon.H10Smooth
import Mathlib
public import TauCeti.Analysis.Distribution.TestFunction.Frechet

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory
open scoped ContDiff Manifold Topology

variable {n : ℕ}
local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

variable (n) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M]

/-- The interior part of L1 in the preferred chart. -/
def InteriorJetEvaluation : Prop :=
  ∀ [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q) {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hE₀i : closure E₀ ⊆ (J).interior M)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M)
    (val : M → ℂ) (dval : M → Fin n → ℂ),
    ∃ F w : M → ℂ, ContMDiff J Cc ∞ F ∧ tsupport F ⊆ E₀ ∧ ContMDiff J Cc ∞ w ∧
      WeakDirichlet g μ A q w (dform (n := n) w) F ∧
      ∀ p ∈ s, w p = val p ∧ ∀ i, pd p w i (extChartAt J p p) = dval p i

variable {n M}

theorem InteriorJetEvaluation.of_evaluation {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (h : lem_evaluationStmt n M) : InteriorJetEvaluation n M := by
  intro _ _ _ _ _ _ hn g μ hμ A hA q hq hinj E₀ hE₀ hne hE₀i s hs val dval
  obtain ⟨F, w, hF, hFE, hw, hW, hj, _⟩ :=
    h hn hμ hA hq hinj hE₀ hne hE₀i s hs ∅ (by simp) val dval 0 0
  exact ⟨F, w, hF, hFE, hw, hW, hj⟩

end LocalCalderon.Global

namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Distributions Manifold Topology ENNReal NNReal

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

variable (n M) in
/-- The complex vector space of globally smooth functions. -/
def smoothScalars : Submodule ℂ (M → ℂ) where
  carrier := {f | ContMDiff J Cc ∞ f}
  zero_mem' := contMDiff_const
  add_mem' hf hg := hf.add hg
  smul_mem' c f hf := ((ContinuousLinearMap.mul ℝ ℂ c).contDiff.contMDiff).comp hf

variable (n M) in
/-- Smooth functions whose topological supports are contained in the source set. -/
def supportedSmoothScalars (V : Set M) : Submodule ℂ (smoothScalars n M) where
  carrier := {f | tsupport (f : M → ℂ) ⊆ V}
  zero_mem' := by change tsupport (0 : M → ℂ) ⊆ V; simp
  add_mem' hf hg := (tsupport_add _ _).trans (union_subset hf hg)
  smul_mem' c f hf := by
    change tsupport (fun x => c * (f : M → ℂ) x) ⊆ V
    exact (tsupport_mul_subset_right (f := fun _ : M => c) (g := (f : M → ℂ))).trans hf

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- G7 and G10 produce smooth responses, and ae-linearity from G11 becomes pointwise
linearity upon passing to continuous representatives. -/
theorem exists_smoothDirichletResponse {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q) :
    ∃ R : smoothScalars n M →ₗ[ℂ] smoothScalars n M,
      ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨-, hsolv, -⟩ := dirichlet_solvable n M hμ hA hqLp hinj
  have lin := (G11.sol_main hμ hA hqLp hinj hsolv).2
  have memLp (F : smoothScalars n M) : MemLp (F : M → ℂ) 2 μ :=
    (show ContMDiff J Cc ∞ (F : M → ℂ) from F.2).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have solv (F : smoothScalars n M) :
      ∃ w : smoothScalars n M, WeakDirichlet g μ A q (w : M → ℂ)
        (dform (n := n) (w : M → ℂ)) F := by
    obtain ⟨u, Du, hu⟩ := hsolv F (memLp F)
    obtain ⟨w, hw, hw0, heq, hD⟩ :=
      smooth_of_weakDirichlet (n := n) (M := M) hμ hA hq F.2 hu
    refine ⟨⟨w, hw⟩, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      exact h1Zero_of_smooth hw hw0
    · intro v hv hv0
      rw [← hu.2 v hv hv0]
      unfold greenPair
      apply integral_congr_ae
      filter_upwards [heq, hD] with x e₁ e₂
      rw [e₁, e₂]
  choose R hR using solv
  have map_comb (F₁ F₂ : smoothScalars n M) (a b : ℂ) :
      R (a • F₁ + b • F₂) = a • R F₁ + b • R F₂ := by
    let F := a • F₁ + b • F₂
    have e := lin F₁ F₂ F (memLp F₁) (memLp F₂) (memLp F) a b
      (Eventually.of_forall fun _ => rfl) _ _ _ _ _ _ (hR F₁) (hR F₂) (hR F)
    apply Subtype.ext
    exact ((show ContMDiff J Cc ∞ (R F : M → ℂ) from (R F).2).continuous.ae_eq_iff_eq μ
      ((continuous_const.mul (show ContMDiff J Cc ∞ (R F₁ : M → ℂ) from (R F₁).2).continuous).add
        (continuous_const.mul (show ContMDiff J Cc ∞ (R F₂ : M → ℂ) from (R F₂).2).continuous))).1 e
  refine ⟨{ toFun := R, map_add' := ?_, map_smul' := ?_ }, hR⟩
  · intro F₁ F₂
    simpa using map_comb F₁ F₂ 1 1
  · intro a F
    simpa using map_comb F F a 0


/-- A value and its preferred-chart coordinate derivatives at each selected point. -/
abbrev InteriorJetData (s : Finset M) := {p // p ∈ s} → ℂ × (Fin n → ℂ)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Finite first jets give a complex-linear map on smooth functions. -/
def interiorJetMap (s : Finset M) : smoothScalars n M →ₗ[ℂ] InteriorJetData (n := n) s where
  toFun f p := ⟨(f : M → ℂ) p, fun i => dform (n := n) (f : M → ℂ) p (basisAt p.val i)⟩
  map_add' f h := by
    funext p
    refine Prod.ext rfl ?_
    funext i
    exact DFunLike.congr_fun (dform_add f.2 h.2 p.val) _
  map_smul' c f := by
    funext p
    refine Prod.ext rfl ?_
    funext i
    exact dform_const_mul f.2 c p.val _

omit [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Algebraic separation of the range by the annihilator of a linear map. -/
theorem surjective_of_trivial_annihilator {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (h : ∀ T : W →ₗ[ℂ] ℂ, (∀ v, T (f v) = 0) → T = 0) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro T hT
  rw [Submodule.mem_bot]
  apply h T
  intro v
  exact (Submodule.mem_dualAnnihilator T).1 hT _ (LinearMap.mem_range_self f v)

omit [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The analytic premise in the annihilator proof of L1. The response is the actual
smooth Dirichlet inverse and the test space consists of sources supported in `E₀`. -/
def InteriorJetAnnihilatorTrivial : Prop :=
    ∀ [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [MeasurableSpace M] [BorelSpace M],
    ∀ (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}, MetricVolume g μ →
      ∀ {A : Form n M}, SmoothForm A → ∀ {q : M → ℂ}, ContMDiff J Cc ∞ q →
      DirichletInjective g μ A q →
      ∀ (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M),
        (∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F) →
        ∀ {E₀ : Set M}, IsOpen E₀ → E₀.Nonempty → closure E₀ ⊆ (J).interior M →
          ∀ (s : Finset M), (∀ p ∈ s, p ∈ (J).interior M) →
            ∀ T : InteriorJetData (n := n) s →ₗ[ℂ] ℂ,
              (∀ F : supportedSmoothScalars n M E₀, T (interiorJetMap s (R F)) = 0) → T = 0

omit [IsManifold J ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] in
/-- L1 follows from the vanishing of the finite jet annihilator. -/
theorem interior_jet_evaluation_of_annihilator
    (h : InteriorJetAnnihilatorTrivial (n := n) (M := M)) :
    InteriorJetEvaluation n M := by
  intro _ _ _ _ _ _ hn g μ hμ A hA q hq hinj E₀ hE₀ hne hE₀i s hs val dval
  obtain ⟨R, hR⟩ := exists_smoothDirichletResponse hμ hA hq hinj
  let L := (interiorJetMap s).comp (R.comp (supportedSmoothScalars n M E₀).subtype)
  have hL : Function.Surjective L :=
    by
    apply surjective_of_trivial_annihilator (V := supportedSmoothScalars n M E₀) (W := InteriorJetData (n := n) s) L
    exact h hn hμ hA hq hinj R hR hE₀ hne hE₀i s hs
  obtain ⟨F, e⟩ := hL fun p => ⟨val p, dval p⟩
  refine ⟨(F.val : M → ℂ), (R F.val : M → ℂ), F.val.2, F.2, (R F.val).2, hR F.val, ?_⟩
  intro p hp
  have ep := congrFun e ⟨p, hp⟩
  refine ⟨congrArg Prod.fst ep, fun i => ?_⟩
  have eD := congrFun (congrArg Prod.snd ep) i
  change dform (n := n) (R F.val : M → ℂ) p (basisAt p i) = dval p i at eD
  rw [← eD, dform, mfderiv, if_pos ((show ContMDiff J Cc ∞ (R F.val : M → ℂ)
    from (R F.val).2).mdifferentiableAt (by simp))]
  rfl


section PointEvaluation

open scoped InnerProductSpace

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]
  [TopologicalSpace Y] [FirstCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {ν : Measure Y} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]

private def meanCLM (V : Set Y) (hV : MeasurableSet V) : Lp ℂ 2 ν →L[ℂ] ℂ :=
  ((ν.real V : ℂ)⁻¹) •
    innerSL ℂ ((memLp_const (1 : ℂ)).indicator hV.nullMeasurableSet |>.toLp _)

private theorem meanCLM_apply (V : Set Y) (hV : MeasurableSet V) (g : Lp ℂ 2 ν)
    {f : Y → ℂ} (hf : (g : Y → ℂ) =ᵐ[ν] f) :
    meanCLM V hV g = (ν.real V : ℂ)⁻¹ * ∫ y in V, f y ∂ν := by
  change (ν.real V : ℂ)⁻¹ * _ = _
  congr 1
  change ⟪_, g⟫_ℂ = _
  rw [L2.inner_def, ← integral_indicator hV]
  apply integral_congr_ae
  filter_upwards [hf,
    ((memLp_const (p := 2) (μ := ν) (1 : ℂ)).indicator hV.nullMeasurableSet).coeFn_toLp]
      with y hy hI
  rw [hy, hI]
  by_cases h : y ∈ V <;> simp [h, RCLike.inner_apply]

/-- Point evaluation of continuous representatives of a continuous `L²`-valued response
is continuous on a barrelled source space. This is Banach–Steinhaus applied to shrinking
neighborhood averages, so it needs no uniform pointwise PDE estimate. -/
theorem continuous_pointValue_of_continuousLp (S : X →L[ℂ] Lp ℂ 2 ν)
    (f : X → Y → ℂ) (hf : ∀ x, Continuous (f x)) (hae : ∀ x, (S x : Y → ℂ) =ᵐ[ν] f x)
    (p : Y) : Continuous (fun x => f x p) := by
  obtain ⟨B, hB⟩ := (𝓝 p).exists_antitone_basis
  choose V hVB hV hp using fun j => mem_nhds_iff.mp (hB.mem j)
  let Λ (j : ℕ) := (meanCLM (V j) (hV j).measurableSet).comp S
  have hΛ : Tendsto (fun j x => Λ j x) atTop (𝓝 (fun x => f x p)) := by
    rw [tendsto_pi_nhds]
    intro x
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hlocal : {y | dist (f x y) (f x p) < ε / 2} ∈ 𝓝 p :=
      (hf x).continuousAt.preimage_mem_nhds
        (_root_.Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
    obtain ⟨N, _, hN⟩ := hB.toHasBasis.mem_iff.mp hlocal
    refine ⟨N, fun j hj => ?_⟩
    have hpos : 0 < ν.real (V j) :=
      ENNReal.toReal_pos ((hV j).measure_pos ν ⟨p, hp j⟩).ne' (measure_ne_top _ _)
    have hnorm : ‖∫ y in V j, (f x y - f x p) ∂ν‖ ≤ (ε / 2) * ν.real (V j) :=
      norm_setIntegral_le_of_norm_le_const (measure_ne_top _ _).lt_top
        (fun y hy => by
          have h := hN (hB.antitone hj (hVB j hy))
          change dist (f x y) (f x p) < ε / 2 at h
          rw [dist_eq_norm] at h
          exact h.le)
    have hInt : Integrable (f x) ν := ((Lp.memLp (S x)).integrable (by norm_num)).congr (hae x)
    have hEq : (ν.real (V j) : ℂ)⁻¹ * (∫ y in V j, (f x y - f x p) ∂ν) = Λ j x - f x p := by
      change _ = meanCLM (V j) (hV j).measurableSet (S x) - _
      rw [meanCLM_apply _ _ _ (hae x), integral_sub hInt.integrableOn (integrable_const _),
        integral_const]
      simp only [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      change _ * (_ - ((ν (V j)).toReal : ℂ) * f x p) = _
      have hcast : ((ν (V j)).toReal : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hpos.ne'
      field_simp
    rw [dist_eq_norm, ← hEq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      _ ≤ (ν.real (V j))⁻¹ * ((ε / 2) * ν.real (V j)) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  exact (continuousLinearMapOfTendsto Λ hΛ).continuous

/-- Apply Banach–Steinhaus a second time to difference quotients. If every point value
is a continuous functional of the source, then so is the derivative along a curve. -/
theorem continuous_curveDerivative_of_continuous_pointValue
    (f : X →ₗ[ℂ] (Y → ℂ)) (hf : ∀ y, Continuous (fun x => f x y))
    (γ : ℝ → Y) (D : X → ℂ) (hD : ∀ x, HasDerivAt (fun t => f x (γ t)) (D x) 0) :
    Continuous D := by
  let ev (y : Y) : X →L[ℂ] ℂ := ⟨(LinearMap.proj y).comp f, hf y⟩
  let Λ (t : ℝ) : X →L[ℂ] ℂ := ((t : ℂ)⁻¹) • (ev (γ t) - ev (γ 0))
  have hΛ : Tendsto (fun t x => Λ t x) (𝓝[≠] 0) (𝓝 D) := by
    rw [tendsto_pi_nhds]
    intro x
    have h := (hD x).tendsto_slope_zero
    change Tendsto (fun t : ℝ => ((t : ℂ)⁻¹) * (f x (γ t) - f x (γ 0))) (𝓝[≠] 0) (𝓝 (D x))
    simpa [Complex.real_smul, Pi.inv_apply, Complex.ofReal_inv] using h
  exact (continuousLinearMapOfTendsto Λ hΛ).continuous

end PointEvaluation


/-- A smooth response composed with a continuous `L²`-valued source map is itself continuous
as an `L²`-valued linear map. -/
theorem exists_responseLpCLM {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [IsTopologicalAddGroup X]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (F : X →ₗ[ℂ] smoothScalars n M) (V : X →L[ℂ] Lp ℂ 2 μ)
    (hV : ∀ x, (V x : M → ℂ) =ᵐ[μ] (F x : M → ℂ)) :
    ∃ S : X →L[ℂ] Lp ℂ 2 μ, ∀ x, (S x : M → ℂ) =ᵐ[μ] (R (F x) : M → ℂ) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨-, hsolv, -⟩ := dirichlet_solvable n M hμ hA hqLp hinj
  obtain ⟨⟨C, hC⟩, _⟩ := G11.sol_main hμ hA hqLp hinj hsolv
  have memLp (f : smoothScalars n M) : MemLp (f : M → ℂ) 2 μ :=
    (show ContMDiff J Cc ∞ (f : M → ℂ) from f.2).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let H : smoothScalars n M →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (memLp f).toLp _
      map_add' := fun f h => MemLp.toLp_add (memLp f) (memLp h)
      map_smul' := fun c f => MemLp.toLp_const_smul c (memLp f) }
  let S := H.comp (R.comp F)
  have hS (x : X) : (S x : M → ℂ) =ᵐ[μ] (R (F x) : M → ℂ) :=
    (memLp (R (F x))).coeFn_toLp
  have hbound (x : X) : ‖S x‖ ≤ max C 0 * ‖V x‖ := by
    have h := hC _ (memLp (F x)) _ _ (hR (F x))
    have h' : ‖S x‖ ≤ (ENNReal.ofReal C).toReal * ‖V x‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hS x), eLpNorm_congr_ae (hV x),
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp (F x)).eLpNorm_ne_top) h
    simpa only [ENNReal.toReal_ofReal'] using h'
  have hcont : Continuous S := by
    apply WithSeminorms.continuous_of_continuous_comp (norm_withSeminorms ℂ (Lp ℂ 2 μ))
    intro i
    let p : Seminorm ℂ X := ‖C‖₊ • (normSeminorm ℂ (Lp ℂ 2 μ)).comp V.toLinearMap
    apply Seminorm.continuous_of_le (q := p)
    · exact ((norm_withSeminorms ℂ (Lp ℂ 2 μ)).continuous_seminorm i |>.comp V.continuous).const_smul _
    · intro x
      exact (hbound x).trans (mul_le_mul_of_nonneg_right (max_le (le_abs_self C) (abs_nonneg C)) (norm_nonneg _))
  exact ⟨⟨S, hcont⟩, hS⟩


/-- On an interior chart line, the ordinary derivative gives the corresponding coordinate
component of the manifold differential. -/
theorem hasDerivAt_chart_line {w : M → ℂ} (hw : ContMDiff J Cc ∞ w)
    {p : M} (hp : p ∈ (J).interior M) (i : Fin n) :
    HasDerivAt (fun t : ℝ => w ((extChartAt J p).symm (extChartAt J p p + t • axis i)))
      (dform (n := n) w p (basisAt p i)) 0 := by
  let e := extChartAt J p
  let y := e p
  have hy : y ∈ interior e.target :=
    ((J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p)
      (mem_chart_source _ p)).mp hp
  have hlocal : ContDiffAt ℝ ∞ (w ∘ e.symm) y := by
    have hc : ContMDiffOn 𝓘(ℝ, E n) Cc ∞ (w ∘ e.symm) (interior e.target) :=
      ((hw.contMDiffOn) : ContMDiffOn J Cc ∞ w univ).comp ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) p).mono interior_subset)
        (fun _ _ => mem_univ _)
    exact (hc.contMDiffAt (isOpen_interior.mem_nhds hy)).contDiffAt
  have hrange : range J ∈ 𝓝 y :=
    mem_interior_iff_mem_nhds.1 (interior_mono (extChartAt_target_subset_range p) hy)
  have hd : dform (n := n) w p (basisAt p i) = fderiv ℝ (w ∘ e.symm) y (axis i) := by
    unfold dform mfderiv
    rw [if_pos (hw.mdifferentiableAt (by simp))]
    change fderivWithin ℝ (w ∘ e.symm) (range J) y (axis i) = _
    rw [fderivWithin_of_mem_nhds hrange]
  have ht : HasDerivAt (fun t : ℝ => y + t • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis i : E n)).const_add y
  have h := (hlocal.differentiableAt (by simp)).hasFDerivAt
  rw [hd]
  exact (show HasFDerivAt (w ∘ e.symm) (fderiv ℝ (w ∘ e.symm) y)
    ((fun t : ℝ => y + t • axis i) 0) by simpa using h).comp_hasDerivAt 0 ht

/-- On a barrelled parameter space, specifying finitely many interior jets of smooth
representatives is a continuous operation whenever the response is continuous in `L²`. -/
theorem continuous_interiorJet_of_continuousLp
    {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [IsUniformAddGroup X] [ContinuousSMul ℂ X] [BarrelledSpace ℂ X]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (R : X →ₗ[ℂ] smoothScalars n M) (S : X →L[ℂ] Lp ℂ 2 μ)
    (hS : ∀ x, (S x : M → ℂ) =ᵐ[μ] (R x : M → ℂ))
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M) :
    Continuous (fun x => interiorJetMap s (R x)) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  have : SecondCountableTopology (EuclideanHalfSpace n) := by
    unfold EuclideanHalfSpace; infer_instance
  letI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M
  have hev (p : M) : Continuous (fun x => (R x : M → ℂ) p) :=
    continuous_pointValue_of_continuousLp S (fun x => (R x : M → ℂ))
      (fun x => (show ContMDiff J Cc ∞ (R x : M → ℂ) from (R x).2).continuous) hS p
  apply continuous_pi
  intro p
  apply Continuous.prodMk (hev (p : M))
  apply continuous_pi
  intro i
  exact continuous_curveDerivative_of_continuous_pointValue ((smoothScalars n M).subtype.comp R) hev
    (fun t : ℝ => (extChartAt J p.val).symm (extChartAt J p.val p.val + t • axis i))
    (fun x => dform (n := n) (R x : M → ℂ) p.val (basisAt p.val i))
    (fun x => hasDerivAt_chart_line (R x).2 (hs p.val p.2) i)



/-- Transfer a compact coordinate test to the manifold by extending it by zero. -/
theorem smooth_patchExt (c : CoordPatch n M) {K : Compacts (E n)}
    (hK : (K : Set (E n)) ⊆ (c.U : Set (E n))) {φ : E n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ ⊆ K) :
    ContMDiff J Cc ∞ (G11.patchExt c φ) := by
  let B := c.φ '' (c.U : Set (E n))
  have hcompact : IsCompact (c.φ '' (K : Set (E n))) :=
    K.isCompact.image_of_continuousOn (c.smooth.continuousOn.mono hK)
  intro x
  by_cases hx : x ∈ B
  · have hloc : ContMDiffAt J 𝓘(ℝ, E n) ∞ c.ψ x :=
      (c.inv_smooth x hx).contMDiffAt (c.isOpen_image.mem_nhds hx)
    apply (hφ.contMDiff.contMDiffAt.comp x hloc).congr_of_eventuallyEq
    filter_upwards [c.isOpen_image.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  · have hxo : x ∉ c.φ '' (K : Set (E n)) := fun h => hx (image_mono hK h)
    apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds hxo] with y hy
    by_cases hys : y ∈ B
    · obtain ⟨z, hz, rfl⟩ := hys
      rw [G11.patchExt_apply c φ hz]
      exact image_eq_zero_of_notMem_tsupport (fun ht => hy ⟨z, hφK ht, rfl⟩)
    · exact indicator_of_notMem hys _

/-- Chart test extension, linear in the compactly supported test. -/
def pushPatchChart (c : CoordPatch n M) {K : Compacts (E n)}
    (hK : (K : Set (E n)) ⊆ (c.U : Set (E n))) :
    𝓓_{K}(E n, ℂ) →ₗ[ℂ] smoothScalars n M where
  toFun φ := ⟨_, smooth_patchExt c hK φ.contDiff φ.tsupport_subset⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    change G11.patchExt c (⇑φ + ⇑ψ) x = G11.patchExt c φ x + G11.patchExt c ψ x
    unfold G11.patchExt
    by_cases h : x ∈ c.φ '' (c.U : Set (E n))
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
      rfl
    · simp only [indicator_of_notMem h, add_zero]
  map_smul' z φ := by
    apply Subtype.ext
    funext x
    change G11.patchExt c (z • ⇑φ) x = z * G11.patchExt c φ x
    unfold G11.patchExt
    by_cases h : x ∈ c.φ '' (c.U : Set (E n))
    · rw [indicator_of_mem h, indicator_of_mem h]
      rfl
    · simp only [indicator_of_notMem h, mul_zero]

/-- Extension of compact chart tests is a continuous map into the global load space. -/
theorem exists_pushPatchChartLp {μ : Measure M} [IsFiniteMeasure μ] (c : CoordPatch n M)
    {K : Compacts (E n)} (hK : (K : Set (E n)) ⊆ (c.U : Set (E n))) :
    ∃ V : 𝓓_{K}(E n, ℂ) →L[ℂ] Lp ℂ 2 μ,
      ∀ f, (V f : M → ℂ) =ᵐ[μ] (pushPatchChart c hK f : M → ℂ) := by
  let F := pushPatchChart c hK
  let f0 (f : 𝓓_{K}(E n, ℂ)) := (F f : M → ℂ)
  have hf (f) : MemLp (f0 f) 2 μ :=
    (show ContMDiff J Cc ∞ (f0 f) from (F f).2).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let V : 𝓓_{K}(E n, ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hf f).toLp _
      map_add' := fun f g => by simp only [f0, map_add]; exact MemLp.toLp_add (hf f) (hf g)
      map_smul' := fun c f => by
        simp only [f0, map_smul, RingHom.id_apply]; exact MemLp.toLp_const_smul c (hf f) }
  let p0 := ContDiffMapSupportedIn.seminorm ℂ (E n) ℂ ⊤ K 0
  let C : ℝ≥0 := ((μ univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹).toNNReal
  have hbound (f : 𝓓_{K}(E n, ℂ)) : ‖V f‖ ≤ (C : ℝ) * p0 f := by
    have hb (x : M) : ‖f0 f x‖ ≤ p0 f := by
      change ‖G11.patchExt c f x‖ ≤ _
      unfold G11.patchExt
      by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
      · rw [indicator_of_mem hx]
        exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
      · rw [indicator_of_notMem hx, norm_zero]
        exact apply_nonneg p0 f
    have h := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) (hf f).aestronglyMeasurable
      (Eventually.of_forall hb)
    change ‖(hf f).toLp (f0 f)‖ ≤ _
    dsimp only [C]
    rw [Lp.norm_toLp, ← ENNReal.toReal_ofReal (apply_nonneg p0 f), ENNReal.coe_toNNReal_eq_toReal,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top) h
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hcont : Continuous V := by
    apply WithSeminorms.continuous_of_continuous_comp (norm_withSeminorms ℂ (Lp ℂ 2 μ))
    intro i
    apply Seminorm.continuous_of_le (q := C • p0)
    · exact ((ContDiffMapSupportedIn.withSeminorms ℂ (E n) ℂ ⊤ K).continuous_seminorm 0).const_smul _
    · exact hbound
  exact ⟨⟨V, hcont⟩, fun f => (hf f).coeFn_toLp⟩


/-- Extend a test on an open subchart to the manifold. -/
def pushPatchTest (c : CoordPatch n M) {Ω : Opens (E n)} (hΩ : (Ω : Set (E n)) ⊆ (c.U : Set (E n))) :
    𝓓(Ω, ℂ) →ₗ[ℂ] smoothScalars n M where
  toFun φ := ⟨_, smooth_patchExt c (K := ⟨tsupport φ, φ.hasCompactSupport⟩)
    (φ.tsupport_subset.trans hΩ) φ.contDiff Subset.rfl⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext x
    change G11.patchExt c (⇑φ + ⇑ψ) x = G11.patchExt c φ x + G11.patchExt c ψ x
    unfold G11.patchExt
    by_cases h : x ∈ c.φ '' (c.U : Set (E n))
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
      rfl
    · simp only [indicator_of_notMem h, add_zero]
  map_smul' z φ := by
    apply Subtype.ext
    funext x
    change G11.patchExt c (z • ⇑φ) x = z * G11.patchExt c φ x
    unfold G11.patchExt
    by_cases h : x ∈ c.φ '' (c.U : Set (E n))
    · rw [indicator_of_mem h, indicator_of_mem h]
      rfl
    · simp only [indicator_of_notMem h, mul_zero]

/-- The annihilating jet functional composed with the smooth Dirichlet inverse is an
actual distribution on each interior subchart. -/
def chartJetResponseCLM
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M)
    (T : InteriorJetData (n := n) s →ₗ[ℂ] ℂ) (c : CoordPatch n M) {Ω : Opens (E n)}
    (hΩ : (Ω : Set (E n)) ⊆ (c.U : Set (E n))) :
    𝓓(Ω, ℂ) →L[ℂ] ℂ := by
  classical
  let L := T.comp ((interiorJetMap s).comp (R.comp (pushPatchTest c hΩ)))
  refine ⟨L, TestFunction.continuous_iff_continuous_comp L |>.2 fun K hK => ?_⟩
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : BaireSpace 𝓓_{K}(E n, ℂ) := ContDiffMapSupportedIn.instBaireSpace
  have : BarrelledSpace ℂ 𝓓_{K}(E n, ℂ) := BaireSpace.instBarrelledSpace
  let F := pushPatchChart c (hK.trans hΩ)
  obtain ⟨V, hV⟩ := exists_pushPatchChartLp (μ := μ) c (hK.trans hΩ)
  obtain ⟨S, hS⟩ := exists_responseLpCLM hμ hA hq hinj R hR F V hV
  refine (T.continuous_of_finiteDimensional.comp
    (continuous_interiorJet_of_continuousLp hμ (R.comp F) S hS s hs)).congr ?_
  intro φ
  apply congrArg (fun u => T (interiorJetMap s (R u)))
  exact Subtype.ext rfl


/-- The result of applying the chart operator to a test is again a test. -/
def chartAppTest {Ω : Opens (E n)} (L : Thm21.Op n)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => L.a y i j) Ω)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y => L.b y i) Ω)
    (hC : ContDiffOn ℝ ∞ L.c Ω) (φ : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) := by
  have hD := φ.contDiff.fderiv_right (m := ∞) (by simp)
  have hD2 := hD.fderiv_right (m := ∞) (by simp)
  have hzero {y : E n} (hy : y ∉ tsupport φ) : L.app φ y = 0 :=
    Thm21.Cross.app_local L (Thm21.Cross.ev_zero_of_notMem hy)
  have hs : tsupport (L.app φ) ⊆ tsupport φ :=
    closure_minimal (fun y hy => by
      by_contra hz
      exact hy (hzero hz)) (isClosed_tsupport _)
  have hlocal : ContDiffOn ℝ ∞ (L.app φ) Ω := by
    exact ((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hA i j).mul ((hD2.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const)).neg.add
      (ContDiffOn.sum fun i _ => (hB i).mul (hD.contDiffOn.clm_apply contDiffOn_const))).add
      (hC.mul φ.contDiff.contDiffOn)
  have hall : ContDiff ℝ ∞ (L.app φ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (Ω : Set (E n))
    · exact (hlocal y hy).contDiffAt (Ω.isOpen.mem_nhds hy)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 (fun hz => hy (φ.tsupport_subset (hs hz))))
  exact ⟨L.app φ, hall, φ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans φ.tsupport_subset⟩

/-- Real scalar normalization of coordinate loads by the chart volume density. -/
def volumeTestCLM (g : Metric n M) (c : CoordPatch n M) {Ω : Opens (E n)}
    (hΩ : (Ω : Set (E n)) ⊆ (c.U : Set (E n))) : 𝓓(Ω, ℂ) →L[ℝ] 𝓓(Ω, ℂ) :=
  TestFunction.smulLeftCLMOfContDiffOn
    (((Thm21.contDiffOn_Jg (pullMetric_smoothElliptic g c)).inv
      (fun _ hy => (GP.jg_pos g c hy).ne')).mono hΩ)

/-- The formal transposition (w(Lφ)=T(φ)) inside a chart. The density appearing in
`Fsrc` is built into `volumeTestCLM`. -/
theorem chartJetResponse_transpose {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M)
    (T : InteriorJetData (n := n) s →ₗ[ℂ] ℂ)
    (c : CoordPatch n M) {Ω : Opens (E n)} (hΩ : (Ω : Set (E n)) ⊆ (c.U : Set (E n)))
    (φ χ : 𝓓(Ω, ℂ)) (hχ : (χ : E n → ℂ) = (patchOp c g A q).app φ) :
    chartJetResponseCLM hμ hA hq hinj R hR s hs T c hΩ (volumeTestCLM g c hΩ χ) =
      T (interiorJetMap s (pushPatchTest c hΩ φ)) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have : μ.IsOpenPosMeasure := ⟨fun s hs hne => (hμ.pos_of_isOpen hs hne).ne'⟩
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨-, hsolv, -⟩ := dirichlet_solvable n M hμ hA hqLp hinj
  have lin := (G11.sol_main hμ hA hqLp hinj hsolv).2
  obtain ⟨hF, D, hW⟩ :=
    G11.greenConverse hμ hA hqLp c φ (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ))
      (Thm21.GK.h2Loc_smooth c.U φ.contDiff φ.hasCompactSupport)
      φ.hasCompactSupport (φ.tsupport_subset.trans hΩ)
  have hjet : (patchOp c g A q).jet φ ((tsupport φ).indicator (fderiv ℝ φ))
      ((tsupport φ).indicator (fderiv ℝ (fderiv ℝ φ))) = χ := by
    rw [hχ]
    have hD : (tsupport φ).indicator (fderiv ℝ (φ : E n → ℂ)) = fderiv ℝ (φ : E n → ℂ) :=
      indicator_eq_self.2 ((subset_tsupport _).trans (tsupport_fderiv_subset ℝ (f := (φ : E n → ℂ))))
    have hD2 : (tsupport φ).indicator (fderiv ℝ (fderiv ℝ (φ : E n → ℂ))) =
        fderiv ℝ (fderiv ℝ (φ : E n → ℂ)) :=
      indicator_eq_self.2 ((subset_tsupport _).trans ((tsupport_fderiv_subset ℝ (f := fderiv ℝ (φ : E n → ℂ))).trans
        (tsupport_fderiv_subset ℝ (f := (φ : E n → ℂ)))))
    rw [hD, hD2]
    rfl
  rw [hjet] at hF hW
  let F := pushPatchTest c hΩ (volumeTestCLM g c hΩ χ)
  let v := pushPatchTest c hΩ φ
  have hsrc : (F : M → ℂ) = G11.Fsrc g c χ := by
    funext x
    change G11.patchExt c (volumeTestCLM g c hΩ χ) x = _
    unfold G11.patchExt G11.Fsrc
    by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      unfold volumeTestCLM
      rw [TestFunction.smulLeftCLMOfContDiffOn_apply, Complex.real_smul, Pi.inv_apply, Complex.ofReal_inv, div_eq_mul_inv]
      ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  have hw' : WeakDirichlet g μ A q (v : M → ℂ) D F := hsrc.symm ▸ hW
  have hFLp : MemLp (F : M → ℂ) 2 μ := hsrc.symm ▸ hF
  have he : (R F : M → ℂ) =ᵐ[μ] (v : M → ℂ) := by
    have he := lin F F F hFLp hFLp hFLp 1 0
      (Eventually.of_forall (fun x => by simp)) _ _ _ _ _ _ hw' hw' (hR F)
    simpa using he
  have hv : (R F : M → ℂ) = (v : M → ℂ) :=
    ((show ContMDiff J Cc ∞ (R F : M → ℂ) from (R F).2).continuous.ae_eq_iff_eq μ
      (show ContMDiff J Cc ∞ (v : M → ℂ) from v.2).continuous).1 he
  exact congrArg (fun z => T (interiorJetMap s z)) (Subtype.ext hv)


/-- The zero-order coefficient of the chart magnetic operator is smooth for smooth data. -/
theorem patchOp_contDiffOn_c (c : CoordPatch n M) (g : Metric n M) {A : Form n M}
    (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q) :
    ContDiffOn ℝ ∞ (patchOp c g A q).c c.U := by
  let γ := pullMetric g c.φ
  let a := pullForm A c.φ
  have hg := pullMetric_smoothElliptic g c
  have ha (i : Fin n) := GP.pullForm_contDiffOn c hA i
  have hD := fun i j => Thm21.contDiffOn_Dg_cplx hg i j
  have hJ := Complex.ofRealCLM.contDiff.comp_contDiffOn (Thm21.contDiffOn_Jg hg)
  have hQ : ContDiffOn ℝ ∞ (q ∘ c.φ) c.U :=
    (hq.comp_contMDiffOn c.smooth).contDiffOn
  change ContDiffOn ℝ ∞
    (fun x => -(Complex.I * ∑ j, ∑ k, Thm21.d1 (fun z => (Thm21.Dg γ z j k : ℂ) * a z k) j x) +
      (∑ j, ∑ k, (Thm21.Dg γ x j k : ℂ) * a x j * a x k) +
      (Thm21.Jg γ x : ℂ) * q (c.φ x)) c.U
  exact ((contDiffOn_const.mul (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
    Thm21.PU.contDiffOn_d1 c.U.isOpen ((hD j k).mul (ha k)) j)).neg.add
    (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
      ((hD j k).mul (ha j)).mul (ha k))).add (hJ.mul hQ)

/-- A smooth very weak homogeneous solution has uniformly bounded coordinate jets at
the origin in terms of its local `L²` norm. -/
theorem homogeneous_chart_jet_bound (hn : 2 ≤ n) {L : Thm21.Op n} {U : Opens (E n)}
    (hL : L.Admissible U) (hC : ContDiffOn ℝ ∞ L.c U) (h0 : (0 : E n) ∈ U) (k : ℕ) :
    ∃ K : Set (E n), IsCompact K ∧ K ⊆ U ∧ ∃ B ≥ (0 : ℝ),
      ∀ u : E n → ℂ, ContDiffOn ℝ ∞ u U → Thm21.VeryWeakSol L U u 0 →
        ‖iteratedFDeriv ℝ k u 0‖ ≤ B * (eLpNorm u 2 (volume.restrict K)).toReal := by
  obtain ⟨R, hR, C, hC0, hest⟩ := Thm21.GB.veryWeak_compact_jet hn hL hC isCompact_singleton
    (singleton_subset_iff.mpr h0) k
  obtain ⟨d, hd, hball⟩ := _root_.Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds h0)
  let r := min (d / 2) (R / 2)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrR : r < R := (min_le_right _ _).trans_lt (by linarith)
  have hrd : r < d := (min_le_left _ _).trans_lt (by linarith)
  let K := _root_.Metric.closedBall (0 : E n) r
  have hKU : K ⊆ U := (_root_.Metric.closedBall_subset_ball hrd).trans hball
  refine ⟨K, ProperSpace.isCompact_closedBall _ _, hKU, C * r ^ (-(n : ℝ) / 2 - k), by positivity, ?_⟩
  intro u hu hW
  let p : ℝ≥0 := (n + 1 : ℕ)
  have hp : 2 ≤ p := by dsimp [p]; exact_mod_cast (show 2 ≤ n + 1 by omega)
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast ((by norm_num : (1 : ℝ≥0) ≤ 2).trans hp)⟩
  have hnp : (n : ℝ≥0∞) < p := by dsimp [p]; exact_mod_cast Nat.lt_succ_self n
  obtain ⟨hprepDiff, hprep⟩ := Thm21.GB.prep_contDiffOn hn hL hW (fun _ _ _ => MemLp.zero)
    (W := U) Subset.rfl hp hnp (fun _ _ _ => MemLp.zero)
  have heq := Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (E n))) hprep
    U.isOpen hu.continuousOn hprepDiff.continuousOn
  have hGerm : Thm21.GK0.prep u =ᶠ[𝓝 (0 : E n)] u := by
    filter_upwards [U.isOpen.mem_nhds h0] with y hy
    exact (heq hy).symm
  have hE := hest 0 (mem_singleton 0) r ⟨hr, hrR⟩ (V := U) le_rfl hKU hW
  rw [(hGerm.iteratedFDeriv ℝ k).eq_of_nhds] at hE
  refine hE.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt ?_).trans_eq
    (Real.sqrt_sq (ENNReal.toReal_nonneg))) (by positivity))
  have hLp := hW.1 K hKU (ProperSpace.isCompact_closedBall _ _)
  have hint : Integrable (fun x => ‖u x‖ ^ 2) (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm hLp.aestronglyMeasurable).1 hLp
  have hle := setIntegral_mono_set hint (Eventually.of_forall fun y => sq_nonneg ‖u y‖)
    (Eventually.of_forall (fun y hy => _root_.Metric.ball_subset_closedBall hy)
      : ∀ᵐ y ∂volume, y ∈ _root_.Metric.ball (0 : E n) r → y ∈ K)
  have he : (∫ y in K, ‖u y‖ ^ 2) = ((eLpNorm u 2 (volume.restrict K)).toReal) ^ 2 := by
    rw [← Lp.norm_toLp u hLp, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hLp.coeFn_toLp.symm.mono fun _ hy => congrArg (fun z : ℂ => ‖z‖ ^ 2) hy)
  exact hle.trans_eq he


/-- A homogeneous neighborhood of an interior point gives a global `L²` bound
for its value and differential of a smooth Dirichlet response. -/
theorem homogeneous_dirichlet_jet_bound (hn : 2 ≤ n)
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (c : CoordPatch n M) :
    ∃ B ≥ (0 : ℝ), ∀ (w : smoothScalars n M) (F : M → ℂ),
      WeakDirichlet g μ A q w (dform (n := n) (w : M → ℂ)) F →
      F =ᵐ[μ.restrict (c.φ '' (c.U : Set (E n)))] 0 →
      ‖(w : M → ℂ) (c.φ 0)‖ ≤ B * (eLpNorm (w : M → ℂ) 2 μ).toReal ∧
      ∀ i, ‖dform (n := n) (w : M → ℂ) (c.φ 0) (basisAt (c.φ 0) i)‖ ≤
        B * (eLpNorm (w : M → ℂ) 2 μ).toReal := by
  classical
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL := G11.patchOp_admissible hμ c hA hqLp
  have hc := patchOp_contDiffOn_c c g hA hq
  have hjet (k : ℕ) : ∃ B ≥ (0 : ℝ), ∀ (w : smoothScalars n M) (F : M → ℂ),
      WeakDirichlet g μ A q w (dform (n := n) (w : M → ℂ)) F →
      F =ᵐ[μ.restrict (c.φ '' (c.U : Set (E n)))] 0 →
      ‖iteratedFDeriv ℝ k ((w : M → ℂ) ∘ c.φ) 0‖ ≤ B * (eLpNorm (w : M → ℂ) 2 μ).toReal := by
    obtain ⟨K, hK, hKU, B, hB, hest⟩ :=
      homogeneous_chart_jet_bound hn hL hc c.zero_mem k
    obtain ⟨b, hb, hcomp⟩ := G11.comp_bound hμ c hK hKU
    refine ⟨B * b, mul_nonneg hB hb, fun w F hW hF => ?_⟩
    have hw : ContMDiff J Cc ∞ (w : M → ℂ) := w.2
    have hwLp := hw.continuous.memLp_of_hasCompactSupport (p := 2) (μ := μ)
      (HasCompactSupport.of_compactSpace _)
    have hwc : ContDiffOn ℝ ∞ ((w : M → ℂ) ∘ c.φ) c.U :=
      (hw.comp_contMDiffOn c.smooth).contDiffOn
    have hWu := G11.patch_eq_zero_of_source_zero hμ hA hqLp c hW hF
    refine (hest _ hwc hWu).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hwLp.eLpNorm_ne_top)
      (hcomp w hwLp.aestronglyMeasurable)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at h
  obtain ⟨B₀, hB₀, hjet₀⟩ := hjet 0
  obtain ⟨B₁, hB₁, hjet₁⟩ := hjet 1
  let D : E n →L[ℝ] TangentSpace J (c.φ 0) := mfderiv 𝓘(ℝ, E n) J c.φ 0
  have hsurj : Function.Surjective D :=
    (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp (GP.mfderiv_injective c c.zero_mem)
  choose v hv using fun i : Fin n => hsurj (basisAt (c.φ 0) i)
  let B := B₀ + ∑ i, (B₁ * ‖v i‖)
  have hBi (i : Fin n) : B₁ * ‖v i‖ ≤ B :=
    (Finset.single_le_sum (fun j _ => mul_nonneg hB₁ (norm_nonneg (v j))) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left hB₀)
  refine ⟨B, add_nonneg hB₀ (Finset.sum_nonneg fun i _ => mul_nonneg hB₁ (norm_nonneg _)), ?_⟩
  intro w F hW hF
  have hx := hjet₀ w F hW hF
  rw [norm_iteratedFDeriv_zero] at hx
  refine ⟨hx.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg hB₁ (norm_nonneg _)))
      ENNReal.toReal_nonneg), fun i => ?_⟩
  have hφd : MDifferentiableAt 𝓘(ℝ, E n) J c.φ 0 :=
    ((c.smooth _ c.zero_mem).contMDiffAt (c.U.isOpen.mem_nhds c.zero_mem)).mdifferentiableAt (by simp)
  have hwd : MDifferentiableAt J Cc (w : M → ℂ) (c.φ 0) :=
    (show ContMDiff J Cc ∞ (w : M → ℂ) from w.2).mdifferentiableAt (by simp)
  have hd := mfderiv_comp 0 hwd hφd
  rw [mfderiv_eq_fderiv] at hd
  have he : fderiv ℝ ((w : M → ℂ) ∘ c.φ) 0 (v i) =
      dform (n := n) (w : M → ℂ) (c.φ 0) (basisAt (c.φ 0) i) := by
    change _ = mfderiv J Cc (w : M → ℂ) (c.φ 0) (basisAt (c.φ 0) i)
    rw [← hv i]
    exact DFunLike.congr_fun hd (v i)
  rw [← he]
  have hz := hjet₁ w F hW hF
  rw [norm_iteratedFDeriv_one] at hz
  calc
    _ ≤ ‖fderiv ℝ ((w : M → ℂ) ∘ c.φ) 0‖ * ‖v i‖ :=
      (fderiv ℝ ((w : M → ℂ) ∘ c.φ) 0).le_opNorm (v i)
    _ ≤ (B₁ * (eLpNorm (w : M → ℂ) 2 μ).toReal) * ‖v i‖ :=
      mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = (B₁ * ‖v i‖) * (eLpNorm (w : M → ℂ) 2 μ).toReal := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hBi i) ENNReal.toReal_nonneg


/-- The finite jet of a smooth Dirichlet response is bounded in terms of the load norm
when the support of the load stays away from the selected points. -/
theorem separated_dirichlet_jet_bound (hn : 2 ≤ n)
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M) {V : Set M}
    (hsep : Disjoint (s : Set M) (closure V)) :
    ∃ B ≥ (0 : ℝ), ∀ F : supportedSmoothScalars n M V,
      ‖interiorJetMap s (R F)‖ ≤ B * (eLpNorm (F.val : M → ℂ) 2 μ).toReal := by
  classical
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨-, hsolv, -⟩ := dirichlet_solvable n M hμ hA hqLp hinj
  obtain ⟨⟨C, hC⟩, _⟩ := G11.sol_main hμ hA hqLp hinj hsolv
  have hC' (F : smoothScalars n M) :
      (eLpNorm (R F : M → ℂ) 2 μ).toReal ≤ max C 0 * (eLpNorm (F : M → ℂ) 2 μ).toReal := by
    have hF : MemLp (F : M → ℂ) 2 μ :=
      (show ContMDiff J Cc ∞ (F : M → ℂ) from F.2).continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF.eLpNorm_ne_top) (hC F hF _ _ (hR F))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal'] at h
  choose c hcp hccon hci using fun p : {p // p ∈ s} =>
    GP.exists_patch (hs p.val p.2) (isClosed_closure (s := V)).isOpen_compl
      (fun h => Set.disjoint_left.mp hsep p.2 h)
  choose B hB hBjet using fun p : {p // p ∈ s} =>
    homogeneous_dirichlet_jet_bound hn hμ hA hq (c p)
  let B' := ∑ p, B p
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun _ _ => hB _
  refine ⟨B' * max C 0, mul_nonneg hB' (le_max_right _ _), fun F => ?_⟩
  have hglobal :
      ‖interiorJetMap s (R F)‖ ≤ B' * (eLpNorm (R F : M → ℂ) 2 μ).toReal := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB' ENNReal.toReal_nonneg)).mpr
    intro p
    have hzero : (F.val : M → ℂ) =ᵐ[μ.restrict ((c p).φ '' ((c p).U : Set (E n)))] 0 :=
      ae_restrict_of_forall_mem (c p).isOpen_image.measurableSet fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => (hci p hx) (subset_closure (F.2 h))
    have hj := hBjet p (R F) F (hR F) hzero
    rw [hcp p] at hj
    have hpB : B p ≤ B' :=
      Finset.single_le_sum (fun p _ => hB p) (Finset.mem_univ p)
    have hle := mul_le_mul_of_nonneg_right hpB
      (ENNReal.toReal_nonneg (a := eLpNorm (R F : M → ℂ) 2 μ))
    change ‖((R F : M → ℂ) p.val, fun i => dform (n := n) (R F : M → ℂ) p.val
      (basisAt p.val i))‖ ≤ _
    rw [Prod.norm_def, max_le_iff]
    exact ⟨hj.1.trans hle, (pi_norm_le_iff_of_nonneg (mul_nonneg hB' ENNReal.toReal_nonneg)).mpr
      (fun i => (hj.2 i).trans hle)⟩
  simpa only [mul_assoc] using hglobal.trans (mul_le_mul_of_nonneg_left (hC' F) hB')

section Riesz

open scoped InnerProductSpace

/-- Hahn–Banach on the load range followed by the Hilbert-space representation theorem. -/
theorem exists_inner_rep_of_norm_le {X H : Type*} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : X →ₗ[ℂ] H) (T : X →ₗ[ℂ] ℂ) (B : ℝ) (hB : ∀ x, ‖T x‖ ≤ B * ‖F x‖) :
    ∃ y : H, ∀ x, T x = ⟪y, F x⟫_ℂ := by
  have hker : F.ker ≤ T.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply norm_le_zero_iff.mp
    simpa only [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] using hB x
  let Q := F.ker.liftQ T hker
  let L : F.range →ₗ[ℂ] ℂ := Q.comp (LinearMap.quotKerEquivRange F).symm.toLinearMap
  have hL (x : X) : L (F.rangeRestrict x) = T x := by
    show Q ((LinearMap.quotKerEquivRange F).symm (F.rangeRestrict x)) = T x
    have he : (LinearMap.quotKerEquivRange F).symm (F.rangeRestrict x) = F.ker.mkQ x := by
      apply (LinearMap.quotKerEquivRange F).injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [he]
    rfl
  have hLc (z : F.range) : ‖L z‖ ≤ B * ‖z‖ := by
    obtain ⟨x, hx⟩ := z.2
    have hz : F.rangeRestrict x = z := Subtype.ext hx
    rw [← hz, hL]
    exact hB x
  obtain ⟨Λ, hΛ, -⟩ := exists_extension_norm_eq F.range (L.mkContinuous B hLc)
  refine ⟨(InnerProductSpace.toDual ℂ H).symm Λ, fun x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, ← hL x]
  exact (hΛ (F.rangeRestrict x)).symm

/-- On every separated source region, the jet functional of the response has a global
`L²` representative for loads supported in that region. -/
theorem exists_separated_jet_integral (hn : 2 ≤ n)
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M) {V : Set M}
    (hsep : Disjoint (s : Set M) (closure V)) (T : InteriorJetData (n := n) s →ₗ[ℂ] ℂ) :
    ∃ w : M → ℂ, MemLp w 2 μ ∧
      ∀ F : supportedSmoothScalars n M V,
        T (interiorJetMap s (R F)) = ∫ y, w y * (F.val : M → ℂ) y ∂μ := by
  classical
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨B, hB, hEst⟩ := separated_dirichlet_jet_bound hn hμ hA hq hinj R hR s hs hsep
  let T' := T.toContinuousLinearMap
  have hLp (f : smoothScalars n M) : MemLp (f : M → ℂ) 2 μ :=
    (show ContMDiff J Cc ∞ (f : M → ℂ) from f.2).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let F : smoothScalars n M →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hLp f).toLp f
      map_add' := fun f h => MemLp.toLp_add (hLp f) (hLp h)
      map_smul' := fun c f => MemLp.toLp_const_smul c (hLp f) }
  let S := supportedSmoothScalars n M V
  let L := T.comp ((interiorJetMap s).comp (R.comp S.subtype))
  have hBd (f : S) : ‖L f‖ ≤ (‖T'‖ * B) * ‖F.comp S.subtype f‖ := by
    change ‖T' (interiorJetMap s (R f.val))‖ ≤ _ * ‖(hLp f.val).toLp (f.val : M → ℂ)‖
    rw [Lp.norm_toLp, mul_assoc]
    exact (T'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hEst f) (norm_nonneg _))
  obtain ⟨w, hw⟩ := exists_inner_rep_of_norm_le (X := S) (H := Lp ℂ 2 μ) (F.comp S.subtype) L _ hBd
  refine ⟨fun y => star (w y), (Lp.memLp w).star, fun f => ?_⟩
  change L f = _
  rw [hw, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hLp f.val).coeFn_toLp] with y hy
  change F f.val y = (f.val : M → ℂ) y at hy
  simp only [RCLike.inner_apply]
  change F f.val y * star (w y) = star (w y) * (f.val : M → ℂ) y
  rw [hy, mul_comm]

end Riesz


/-- The support of a compact chart extension stays inside the image of its support. -/
theorem tsupport_patchExt_subset (c : CoordPatch n M) {φ : E n → ℂ}
    (hφ : HasCompactSupport φ) (hφU : tsupport φ ⊆ c.U) :
    tsupport (G11.patchExt c φ) ⊆ c.φ '' tsupport φ := by
  apply closure_minimal _ (hφ.isCompact.image_of_continuousOn (c.smooth.continuousOn.mono hφU)).isClosed
  intro x hx
  by_contra h
  by_cases hxU : x ∈ c.φ '' (c.U : Set (E n))
  · obtain ⟨y, hy, rfl⟩ := hxU
    exact hx ((G11.patchExt_apply c φ hy).trans
      (image_eq_zero_of_notMem_tsupport fun hy' => h ⟨y, hy', rfl⟩))
  · exact hx (indicator_of_notMem hxU _)

/-- The normalized compact test induces exactly the volume-normalized lift used by G11. -/
theorem pushPatchTest_volumeTest (g : Metric n M) (c : CoordPatch n M) {Ω : Opens (E n)}
    (hΩ : (Ω : Set (E n)) ⊆ (c.U : Set (E n))) (χ : 𝓓(Ω, ℂ)) :
    (pushPatchTest c hΩ (volumeTestCLM g c hΩ χ) : M → ℂ) = G11.Fsrc g c χ := by
  funext x
  change G11.patchExt c (volumeTestCLM g c hΩ χ) x = _
  unfold G11.patchExt G11.Fsrc
  by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    unfold volumeTestCLM
    rw [TestFunction.smulLeftCLMOfContDiffOn_apply, Complex.real_smul, Pi.inv_apply,
      Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- The support of the normalized compact test is unchanged by the positive density. -/
theorem tsupport_pushPatchTest_volumeTest_subset (g : Metric n M) (c : CoordPatch n M)
    {Ω : Opens (E n)} (hΩ : (Ω : Set (E n)) ⊆ (c.U : Set (E n))) (φ : 𝓓(Ω, ℂ)) :
    tsupport (pushPatchTest c hΩ (volumeTestCLM g c hΩ φ) : M → ℂ) ⊆ c.φ '' tsupport φ := by
  let ψ := volumeTestCLM g c hΩ φ
  exact (tsupport_patchExt_subset c ψ.hasCompactSupport (ψ.tsupport_subset.trans hΩ)).trans
    (image_mono (TestFunction.tsupport_smulLeftCLMOfContDiffOn_subset _ φ |>.trans inter_subset_right))

/-- The open set where a linear functional vanishes locally on smooth supported functions. -/
def localJetZeroSet (Λ : smoothScalars n M →ₗ[ℂ] ℂ) : Set M :=
  {p | ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ ∀ f : supportedSmoothScalars n M V, Λ f = 0}

theorem isOpen_localJetZeroSet (Λ : smoothScalars n M →ₗ[ℂ] ℂ) : IsOpen (localJetZeroSet Λ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨V, hV, hp, hf⟩
  exact mem_of_superset (hV.mem_nhds hp) fun x hx => ⟨V, hV, hx, hf⟩

/-- Propagate local vanishing across a connected coordinate patch with a separated
`L²` representative of the annihilator. -/
theorem localJetZeroSet_contains_patch (hn : 2 ≤ n)
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q)
    (R : smoothScalars n M →ₗ[ℂ] smoothScalars n M)
    (hR : ∀ F, WeakDirichlet g μ A q (R F : M → ℂ) (dform (n := n) (R F : M → ℂ)) F)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M)
    (T : InteriorJetData (n := n) s →ₗ[ℂ] ℂ) (c : CoordPatch n M)
    (hconn : IsConnected (c.U : Set (E n)))
    (hsep : Disjoint (s : Set M) (closure (c.φ '' (c.U : Set (E n)))))
    (hmeet : ((c.φ '' (c.U : Set (E n))) ∩ localJetZeroSet (T.comp ((interiorJetMap s).comp R))).Nonempty) :
    (c.φ '' (c.U : Set (E n))) ⊆ localJetZeroSet (T.comp ((interiorJetMap s).comp R)) := by
  let U := c.φ '' (c.U : Set (E n))
  let Λ := T.comp ((interiorJetMap s).comp R)
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hqLp : MemLp q ⊤ μ :=
    hq.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨w, hw, hrep⟩ := exists_separated_jet_integral hn hμ hA hq hinj R hR s hs hsep T
  let u := w ∘ c.φ
  have hwloc : L2Loc (c.U : Set (E n)) u := by
    intro K hK hKc
    change MemLp (fun y => w (c.φ y)) 2 (volume.restrict K)
    obtain ⟨b, hb, hcomp⟩ := G11.comp_bound hμ c hKc hK
    rw [memLp_iff, inhmgELpNorm_eq_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≤ 2)]
    exact (hcomp w hw.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.eLpNorm_lt_top)
  have hChart (φ : 𝓓(c.U, ℂ)) :
      Λ (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ)) = ∫ y, u y * φ y := by
    let F : supportedSmoothScalars n M U :=
      ⟨pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ),
        (tsupport_pushPatchTest_volumeTest_subset g c Subset.rfl φ).trans
          (image_mono φ.tsupport_subset)⟩
    calc
      _ = ∫ y, w y * (F.val : M → ℂ) y ∂μ := hrep F
      _ = ∫ y in (c.U : Set (E n)), u y * φ y := by
        change (∫ y, w y * (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ) : M → ℂ) y ∂μ) = _
        rw [pushPatchTest_volumeTest, G11.integral_Fsrc hμ]
        rfl
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hy (φ.tsupport_subset h)), mul_zero]
  have hA' : SmoothForm (-A) := fun p i => (hA p i).neg
  have hAdm := G11.patchOp_admissible hμ c hA hqLp
  have hAdj : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (c.U : Set (E n)) → ∫ y, u y * (patchOp c g (-A) q).appT φ y = 0 := by
    intro φ hφ hc hsφ
    let test : 𝓓(c.U, ℂ) := ⟨φ, hφ, hc, hsφ⟩
    let opTest := chartAppTest (patchOp c g A q) hAdm.1 hAdm.2.1 (patchOp_contDiffOn_c c g hA hq) test
    have ht := chartJetResponse_transpose hμ hA hq hinj R hR s hs T c Subset.rfl test opTest rfl
    have hJ : interiorJetMap s (pushPatchTest c Subset.rfl test) = 0 := by
      funext p
      have hS : tsupport (pushPatchTest c Subset.rfl test : M → ℂ) ⊆ U :=
        (tsupport_patchExt_subset c hc hsφ).trans (image_mono hsφ)
      have hpU : p.val ∉ U := fun hp =>
        Set.disjoint_left.mp hsep p.property (subset_closure hp)
      have he := notMem_tsupport_iff_eventuallyEq.1 (fun h => hpU (hS h))
      refine Prod.ext he.eq_of_nhds (funext fun i => ?_)
      change dform (n := n) (pushPatchTest c Subset.rfl test : M → ℂ) p.val
        (basisAt p.val i) = 0
      rw [dform, he.mfderiv_eq]
      have hD0 : mfderiv J Cc (0 : M → ℂ) p.val = 0 :=
        mfderiv_const (I := J) (I' := Cc) (c := (0 : ℂ))
      rw [hD0]
      simp; rfl
    rw [hJ, map_zero] at ht
    change Λ (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl opTest)) = 0 at ht
    rw [hChart opTest] at ht
    convert ht using 1
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ (c.U : Set (E n))
    · change u y * (patchOp c g (-A) q).appT φ y = u y * (patchOp c g A q).app φ y
      simpa only [neg_neg] using congrArg (u y * ·) (G11.patch_appT_eq c hA' q hφ hy)
    · rw [Thm21.appT_eq_zero_of_not_mem_tsupport _ (fun h => hy (hsφ h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (opTest.tsupport_subset h))]
  obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := hmeet
  obtain ⟨V, hV, hyV, hzero⟩ := hx
  let W := (c.U : Set (E n)) ∩ c.φ ⁻¹' V
  have hW : IsOpen W := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hV
  have hw0 : u =ᵐ[volume.restrict W] 0 := by
    apply (ae_restrict_iff' hW.measurableSet).mpr
    apply hW.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · apply (locallyIntegrableOn_iff hW.isLocallyClosed).2
      intro K hK hKc
      have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hKc.measure_lt_top.ne
      exact (hwloc K (hK.trans inter_subset_left) hKc).integrable (by norm_num)
    · intro χ hχ hχc hχW
      have htest := Thm21.Cross.testFn_ofReal hχ hχc (hχW.trans inter_subset_left)
      let φ : 𝓓(c.U, ℂ) := ⟨fun y => (χ y : ℂ), htest.1, htest.2.1, htest.2.2⟩
      have hφ := hChart φ
      have ht : tsupport (φ : E n → ℂ) ⊆ tsupport χ := by
        apply closure_mono
        intro t ht hzt
        exact ht (by change ((χ t : ℝ) : ℂ) = 0; simp [show χ t = 0 from hzt])
      let F : supportedSmoothScalars n M V :=
        ⟨_, (tsupport_pushPatchTest_volumeTest_subset g c Subset.rfl φ).trans
          (fun z ⟨y, hy, hz⟩ => hz ▸ (hχW (ht hy)).2)⟩
      have he : Λ F = 0 := hzero F
      change Λ (pushPatchTest c Subset.rfl (volumeTestCLM g c Subset.rfl φ)) = 0 at he
      rw [hφ] at he
      change (∫ y, u y * (χ y : ℂ)) = 0 at he
      simpa only [Complex.real_smul, mul_comm] using he
  have hzeroU := GP.ucp_op c.U hconn (patchOp c g (-A) q) (G11.patchOp_admissible hμ c hA' hqLp)
    u hwloc hAdj W hW ⟨y, hy, hyV⟩ inter_subset_left hw0
  have hwU : w =ᵐ[μ.restrict U] 0 := (ae_patch n M hμ c (fun x => w x = 0)).2 hzeroU
  intro x hx
  refine ⟨U, c.isOpen_image, hx, fun f => ?_⟩
  change T (interiorJetMap s (R f)) = 0
  rw [hrep f]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (f.2 h)), mul_zero])]
  exact integral_eq_zero_of_ae (hwU.mono fun y hy => by simp [hy])

end LocalCalderon.Global
