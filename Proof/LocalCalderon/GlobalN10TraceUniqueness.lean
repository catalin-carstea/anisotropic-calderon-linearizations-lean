module

public import Proof.LocalCalderon.GlobalN10TraceData
public import Proof.LocalCalderon.GlobalN10BoundaryIntegral
import Proof.LocalCalderon.GlobalT14BoundaryTests
import Proof.LocalCalderon.GlobalPatchG5
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalCapForm
import Proof.LocalCalderon.GlobalT1FormLocal
import TauCeti.Geometry.Manifold.Riemannian.Boundary.OutwardUnitNormal
import Mathlib

/-! # N10: a smooth Dirichlet trace is determined by the Sobolev value -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.N10

open Filter Set MeasureTheory Bundle Cap
open scoped ContDiff Manifold Topology InnerProductSpace ComplexConjugate

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ (m + 1)
local notation "T" => TangentSpace (𝓡∂ (m + 1))
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Cc" => 𝓘(ℝ, ℂ)

theorem first_jet_zero_of_ae_zero {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {u h : M → ℂ} {Du : Form (m + 1) M}
    (hu : H2Trace u Du h) (hz : u =ᵐ[μ] 0) : ∀ᵐ x ∂μ, Du x = 0 := by
  classical
  let f : M → ℂ := fun x => if Du x = 0 then 0 else 1
  haveI : SecondCountableTopology (EuclideanHalfSpace (m + 1)) := by
    unfold EuclideanHalfSpace
    infer_instance
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) M
  have hi : ∀ᵐ x ∂μ, x ∈ (J).interior M := by
    rw [← (J).compl_boundary]
    exact (measure_eq_zero_iff_ae_notMem (μ := μ)).1 (G2.boundary_null hμ)
  have hall : f =ᵐ[μ.restrict (univ : Set M)] 0 := GP.ae_zero_of_local (fun p _ => by
    let e := extChartAt J p
    refine ⟨e.source, isOpen_extChartAt_source p, mem_extChartAt_source p, ?_⟩
    apply (hμ.ae_iff_chart p (fun x => f x = 0)).2
    have huv := (hμ.ae_iff_chart p (fun x => u x = 0)).1 (ae_restrict_of_ae hz)
    have hib := (hμ.ae_iff_chart p (fun x => x ∈ (J).interior M)).1 (ae_restrict_of_ae hi)
    have hInt : ∀ᵐ y ∂volume.restrict e.target, y ∈ interior e.target := by
      filter_upwards [hib, ae_restrict_mem (measurableSet_extChartAt_target p)] with y hy hyT
      have hh := (T1Form.isInteriorPoint_iff_chart p (e.map_target hyT)).1 hy
      rwa [e.right_inv hyT] at hh
    have hu0 : (u ∘ e.symm) =ᵐ[volume.restrict (interior e.target)] 0 :=
      ae_restrict_of_ae_restrict_of_subset interior_subset huv
    have hder (i : Fin (m + 1)) :
        ∀ᵐ y ∂volume.restrict (interior e.target), Du (e.symm y) (frame p y i) = 0 :=
      (((hu p).2.1 i).1.2.congr_ae hu0).ae_eq TauCeti.hasWeakLineDerivOn_zero
    have hder' (i : Fin (m + 1)) : ∀ᵐ y ∂volume.restrict e.target,
        y ∈ interior e.target → Du (e.symm y) (frame p y i) = 0 := by
      exact ae_restrict_of_ae ((ae_restrict_iff' isOpen_interior.measurableSet).1 (hder i))
    filter_upwards [hInt, ae_all_iff.2 hder'] with y hy hd
    have hL : (frameL p y).IsInvertible :=
      isInvertible_mfderivWithin_extChartAt_symm (I := J) (interior_subset hy)
    have h0 : Du (e.symm y) = 0 := by
      ext z
      obtain ⟨t, ht⟩ := hL.surjective (show E (m + 1) from z)
      change Du (e.symm y) (show T (e.symm y) from z) = 0
      rw [← ht]
      exact (Cap.clm_sum_apply (show E (m + 1) →L[ℝ] ℂ from Du (e.symm y))
          (frameL p y) t).trans (Finset.sum_eq_zero fun i _ => by
        change t i • (Du (e.symm y) (frame p y i)) = 0
        exact (congrArg (fun z : ℂ => t i • z) (hd i hy)).trans (smul_zero _))
    change (if Du (e.symm y) = 0 then (0 : ℂ) else 1) = 0
    simp only [h0, ↓reduceIte])
  rw [Measure.restrict_univ] at hall
  filter_upwards [hall] with x hx
  by_contra hne
  simp [f, hne] at hx

theorem exists_normal_test (g : Metric (m + 1) M) (x : (J).boundary M) :
    ∃ c : M → ℝ, ContMDiff J Rr ∞ c ∧ normalDerivative g c x ≠ 0 := by
  let p : M := x
  let e := extChartAt J p
  let y := e p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hy : y ∈ e.target := e.map_source hp
  obtain ⟨O, hO, ht⟩ := extChartAt_target_eq_inter (m := m) (M := M) p
  have hyO : y ∈ O := by rw [ht] at hy; exact hy.1
  obtain ⟨r, hr, hB⟩ := _root_.Metric.isOpen_iff.1 hO y hyO
  have hsub : _root_.Metric.ball y r ∩ range J ⊆ e.target := by
    rw [ht]
    exact inter_subset_inter_left _ hB
  have hS : _root_.Metric.ball y r ∩ range J ⊆ observedChart (m := m) p ((J).boundary M) := by
    intro z hz
    by_cases hz' : z ∈ interior e.target
    · exact Or.inl hz'
    · refine Or.inr ⟨hsub hz, ?_⟩
      rw [← (J).compl_interior]
      intro hzi
      have hh := (T1Form.isInteriorPoint_iff_chart p (e.map_target (hsub hz))).1 hzi
      rw [e.right_inv (hsub hz)] at hh
      exact hz' hh
  obtain ⟨t, ht', _, he⟩ := exists_coordinate_lift (Γ := (J).boundary M) p hr hS 0
  have hen : ContinuousAt e p :=
    (continuousOn_extChartAt p).continuousAt ((isOpen_extChartAt_source p).mem_nhds hp)
  have hb : _root_.Metric.ball y (r / 4) ∈ 𝓝 (e p) :=
    _root_.Metric.isOpen_ball.mem_nhds (_root_.Metric.mem_ball_self (by positivity))
  have hmap : (fun z => e z) ⁻¹' (_root_.Metric.ball y (r / 4)) ∩ e.source ∈ 𝓝 p :=
    inter_mem (hen.preimage_mem_nhds hb) ((isOpen_extChartAt_source p).mem_nhds hp)
  have heq : (-t) =ᶠ[𝓝 p] fun z => -(chartAt (EuclideanHalfSpace (m + 1)) p z).val 0 := by
    filter_upwards [hmap] with z hz
    have h1 := he (show e z ∈ _ from ⟨hz.1, extChartAt_target_subset_range p (e.map_source hz.2)⟩)
    change t (e.symm (e z)) = e z 0 at h1
    rw [e.left_inv hz.2] at h1
    exact congrArg Neg.neg h1
  refine ⟨-t, ht'.neg, ?_⟩
  letI := g.rb
  haveI := g.isContinuousRiemannianBundle
  haveI := g.isContMDiffRiemannianBundle_one
  have hν := TauCeti.outwardUnitNormal_eq_normalize_mgradient
    (IsManifold.chart_mem_maximalAtlas (I := J) (n := 1) p)
    (q := x) (mem_chart_source _ _)
  have hgrad : grad g (-t) p = TauCeti.Manifold.mgradient J
      (fun z => -(chartAt (EuclideanHalfSpace (m + 1)) p z).val 0) p := by
    rw [grad_eq_mgradient, TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def]
    rw [heq.mvfderiv_eq (I := J)]
  change ⟪grad g (-t) p, TauCeti.outwardUnitNormal x⟫_ℝ ≠ 0
  rw [hν, hgrad]
  unfold NormedSpace.normalize
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hn := norm_ne_zero_iff.2
    (TauCeti.mgradient_neg_chartAt_normal_ne_zero x.2 (mem_chart_source _ _))
  exact mul_ne_zero (inv_ne_zero hn) (pow_ne_zero _ hn)

theorem trace_zero_of_ae_zero {g : Metric (m + 1) M} {μ : Measure M}
    (hμ : MetricVolume g μ) {u h : M → ℂ} {Du : Form (m + 1) M}
    (hh : ContMDiff J Cc ∞ h) (hu : H2Trace u Du h) (hz : u =ᵐ[μ] 0) :
    EqOn h 0 ((J).boundary M) := by
  intro p hp
  let x : (J).boundary M := ⟨p, hp⟩
  have hPatch : Patch (m + 1) ((J).boundary M) := ⟨⟨p, hp⟩, Subset.rfl, by
    convert isOpen_univ using 1
    ext y
    simp [y.2]⟩
  have hDj := first_jet_zero_of_ae_zero hμ hu hz
  obtain ⟨c, hc, hc0⟩ := exists_normal_test g x
  let F : (J).boundary M → ℝ := fun y => Complex.normSq (h y) * normalDerivative g c y
  have hF : Continuous F :=
    (Complex.continuous_normSq.comp (hh.continuous.comp continuous_subtypeVal)).mul
      (continuous_normalDerivative g hc)
  have hF0 := boundary_integral_localizes g hPatch hF (fun v hv _ => by
    letI := g.rb
    haveI := g.isContinuousRiemannianBundle
    haveI := g.isContMDiffRiemannianBundle_one
    let φ := fun z => (v z : ℂ) * star (h z)
    have hφ : ContMDiff J Cc ∞ φ := contMDiff_mul_C (contMDiff_ofReal_C hv)
      (Complex.conjCLE.contDiff.comp_contMDiff hh)
    have hE := integral_weak_divergence g hμ hh hu hφ (contMDiff_grad g hc)
    have hL : (∫ z, (φ z * Du z (grad g c z) + u z * ((show ℂ from
        mfderiv J Cc φ z (grad g c z)) + φ z *
        (TauCeti.Manifold.divergence J (fun z => grad g c z) z : ℂ))) ∂μ) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz, hDj] with z huz hdz
      simp [huz, hdz]
    rw [hL] at hE
    have hhF : (fun y : (J).boundary M =>
        h y * φ y * (normalDerivative g c y : ℂ)) =
        fun y : (J).boundary M => ((v y * F y : ℝ) : ℂ) := by
      funext y
      have hs : h y * star (h y) = Complex.normSq (h y) := by
        exact Complex.mul_conj _
      dsimp only [φ, F]
      push_cast
      rw [← hs]
      ring
    change (0 : ℂ) = ∫ y : (J).boundary M,
      h y * φ y * (normalDerivative g c y : ℂ) ∂TauCeti.halfSpaceBoundaryVolume at hE
    rw [hhF, integral_complex_ofReal] at hE
    exact Complex.ofReal_eq_zero.mp hE.symm) x hp
  have h0 : Complex.normSq (h p) = 0 := (mul_eq_zero.mp hF0).resolve_right hc0
  exact Complex.normSq_eq_zero.mp h0

end LocalCalderon.Global.N10
