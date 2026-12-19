module

public import Proof.LocalCalderon.CollarD1FlowEikonalAlg
public import Proof.LocalCalderon.CollarD1CoreHess
import Mathlib

/-! # D1 core: the local characteristic chart (setup)

The cut-off Hamiltonian flow of the metric `exp(-2 ε z_n) g(λ z)` and the characteristic map
`(y, λ) ↦ (position of the flow at time y_n, λ)`, with the local inverse. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

/-- Setup facts about the cut-off Hamiltonian. -/
structure CollarSetup {n : ℕ} (I : Interface n) (g : MetricField n) (ε : ℝ) (vert : Fin n)
    (H φ : CollarPhase n → ℝ) (O : Set (CollarPhase n)) : Prop where
  hH : ContDiff ℝ ∞ H
  hφ : ContDiff ℝ ∞ φ
  hc : HasCompactSupport φ
  hO : IsOpen O
  hq : (0, axis vert, 0) ∈ O
  hM : ContDiffOn ℝ ∞ (collarMetricHamiltonian g ε vert) O
  hEq : ∀ q ∈ O, H q = collarMetricHamiltonian g ε vert q
  hφO : ∀ q ∈ O, φ q = 1
  hOU : ∀ q ∈ O, q.2.2 • q.1 ∈ I.U

theorem collar_setup_exists {n : ℕ} (I : Interface n) (g : MetricField n)
    (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1) (ε : ℝ) (vert : Fin n) :
    ∃ (H φ : CollarPhase n → ℝ) (O : Set (CollarPhase n)),
      CollarSetup I g ε vert H φ O ∧ HasCompactSupport φ := by
  let q₀ : CollarPhase n := (0, axis vert, 0)
  let O₀ : Set (CollarPhase n) := {q | q.2.2 • q.1 ∈ I.U}
  have hdom := collarMetric_smooth_domain I g hg ε vert
  have hO₀ : IsOpen O₀ := hdom.1
  have hq₀ : q₀ ∈ O₀ := hdom.2.1
  have hm : ContDiffOn ℝ ∞ (collarMetricHamiltonian g ε vert) O₀ := hdom.2.2
  obtain ⟨H, hH, he⟩ := exists_contDiff_eventuallyEq hO₀ hm hq₀
  have hb : {q | q ∈ O₀ ∧ H q = collarMetricHamiltonian g ε vert q} ∈ 𝓝 q₀ :=
    Filter.inter_mem (hO₀.mem_nhds hq₀) he
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hb
  let φ : ContDiffBump q₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let O := Metric.ball q₀ (r / 4)
  have hO : IsOpen O := Metric.isOpen_ball
  have hq : q₀ ∈ O := Metric.mem_ball_self (by positivity)
  have hsub : O ⊆ O₀ := fun z hz => (hball ((Metric.ball_subset_ball (by linarith)) hz)).1
  have hEq : ∀ z ∈ O, H z = collarMetricHamiltonian g ε vert z :=
    fun z hz => (hball ((Metric.ball_subset_ball (by linarith)) hz)).2
  have hφO : ∀ z ∈ O, φ z = 1 :=
    fun z hz => φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  exact ⟨H, φ, O, ⟨hH, φ.contDiff, φ.hasCompactSupport, hO, hq, hm.mono hsub, hEq, hφO,
    fun z hz => hsub hz⟩, φ.hasCompactSupport⟩

section base
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}

theorem collar_hamiltonian_smooth_data (hS : CollarSetup I g ε vert H φ O) :
    ContDiff ℝ ∞ (collarHamiltonianField (collarPhaseJ n) H φ) ∧
      (∃ K : ℝ≥0, LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)) :=
  let h := collarHamiltonianField_properties (collarPhaseJ n) (collarPhaseJ_skew n)
    H hS.hH φ hS.hφ hS.hc
  ⟨h.1, h.2.1⟩

variable {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))
include hK

/-- Facts at the base point. -/
theorem collar_base_facts (hS : CollarSetup I g ε vert H φ O) (hg0 : g 0 = 1) (δ : ℝ) :
    ContDiffAt ℝ ∞ (collarInitialPhase g ε δ vert) (0, 0) ∧
    collarInitialPhase g ε δ vert (0, 0) = (0, axis vert, 0) ∧
    ContDiffAt ℝ ∞ (collarCharacteristic g ε δ vert
      (collarHamiltonianField (collarPhaseJ n) H φ) hK) (0, 0) ∧
    fderiv ℝ (collarCharacteristic g ε δ vert
      (collarHamiltonianField (collarPhaseJ n) H φ) hK) (0, 0) = ContinuousLinearMap.id ℝ _ ∧
    collarCharacteristic g ε δ vert (collarHamiltonianField (collarPhaseJ n) H φ) hK (0, 0)
      = (0, 0) := by
  have hW := (collar_hamiltonian_smooth_data hS).1
  have hH0 : ContDiffAt ℝ ∞ (collarMetricHamiltonian g ε vert)
      (collarSurface vert δ (0 : E n), collarConormal vert δ (0 : E n), 0) := by
    simpa [collarSurface, collarConormal, collarTangential] using
      hS.hM.contDiffAt (hS.hO.mem_nhds hS.hq)
  have hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ (0 : E n), collarConormal vert δ (0 : E n), 0) := by
    have h := collarMetricHamiltonian_flat g hg0 ε vert (axis vert)
    have hn : ‖(axis vert : E n)‖ = 1 := by simp [axis]
    have hpos : 0 < collarMetricHamiltonian g ε vert (0, axis vert, 0) := by
      rw [h, hn]; norm_num
    simpa [collarSurface, collarConormal, collarTangential] using hpos
  have hi := collarInitialPhase_smoothAt g ε δ vert (0, 0) hH0 hp
  have hv := collarMetric_base_velocity g hg0 ε δ vert H hS.hH φ O hS.hO hS.hq hS.hEq
    (hS.hφO _ hS.hq)
  have hf := collarCharacteristic_smoothAt g ε δ vert _ hK hW (0, 0) hH0 hp
  refine ⟨hi, collarInitialPhase_zero g hg0 ε δ vert, hf, ?_, ?_⟩
  · exact collarCharacteristic_fderiv_zero g ε δ vert _ hK hW (hi.differentiableAt (by simp))
      hv.1 hv.2
  · simp [collarCharacteristic, collarInitialPhase_zero g hg0 ε δ vert, collarInitialTime,
      collarPhaseProjection]

end base

section good
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))

/-- Conditions making a source point `a` of the characteristic map good: the raw and
normalized initial data lie in the region where the cut-off is inert, and the flow stays there
for times `|t| < η`. -/
def CollarGood (g : MetricField n) (ε δ : ℝ) (vert : Fin n) (H φ : CollarPhase n → ℝ)
    (O : Set (CollarPhase n)) {K : ℝ≥0}
    (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)) (η : ℝ)
    (a : E n × ℝ) : Prop :=
  (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2) ∈ O ∧
  0 < collarMetricHamiltonian g ε vert
    (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2) ∧
  collarInitialPhase g ε δ vert a ∈ O ∧ |collarInitialTime vert a| < η ∧
  ∀ t : ℝ, |t| < η → ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK
    (collarInitialPhase g ε δ vert a) t ∈ O

include hK in
theorem collar_good_eventually (hS : CollarSetup I g ε vert H φ O) (hg0 : g 0 = 1) (δ : ℝ) :
    ∃ η > 0, ∀ᶠ a in 𝓝 ((0 : E n), (0 : ℝ)), CollarGood g ε δ vert H φ O hK η a := by
  obtain ⟨hi, hi0, hf, hfd, hf0⟩ := collar_base_facts hK hS hg0 δ
  have hW := (collar_hamiltonian_smooth_data hS).1
  have hFev := collar_flow_eventually_in _ hK hW hS.hO hS.hq
  obtain ⟨η, hη, hFη⟩ := Metric.eventually_nhds_iff.mp hFev
  refine ⟨η, hη, ?_⟩
  let q₀ : CollarPhase n := (0, axis vert, 0)
  let R : E n × ℝ → CollarPhase n := fun z => (collarSurface vert δ z.1, collarConormal vert δ z.1, z.2)
  have hR : Continuous R :=
    ((collarSurface_smooth vert δ).continuous.comp continuous_fst).prodMk
      (((collarConormal_smooth vert δ).continuous.comp continuous_fst).prodMk continuous_snd)
  have hR0 : R (0, 0) = q₀ := by simp [R, collarSurface, collarConormal, collarTangential, q₀]
  have hRO : ∀ᶠ a in 𝓝 ((0 : E n), (0 : ℝ)), R a ∈ O :=
    hR.continuousAt.eventually (by rw [hR0]; exact hS.hO.mem_nhds hS.hq)
  have hH0 : ContDiffAt ℝ ∞ (collarMetricHamiltonian g ε vert) (R (0, 0)) := by
    rw [hR0]; exact hS.hM.contDiffAt (hS.hO.mem_nhds hS.hq)
  have hpos : 0 < collarMetricHamiltonian g ε vert (R (0, 0)) := by
    rw [hR0]
    have h := collarMetricHamiltonian_flat g hg0 ε vert (axis vert)
    have hn : ‖(axis vert : E n)‖ = 1 := by simp [axis]
    rw [h, hn]; norm_num
  have hHp : ∀ᶠ a in 𝓝 ((0 : E n), (0 : ℝ)), 0 < collarMetricHamiltonian g ε vert (R a) :=
    (hH0.continuousAt.comp (f := R) hR.continuousAt).eventually (lt_mem_nhds hpos)
  have hIO : ∀ᶠ a in 𝓝 ((0 : E n), (0 : ℝ)), collarInitialPhase g ε δ vert a ∈ O :=
    hi.continuousAt.eventually (by rw [hi0]; exact hS.hO.mem_nhds hS.hq)
  have hT : ∀ᶠ a in 𝓝 ((0 : E n), (0 : ℝ)), |collarInitialTime vert a| < η := by
    have hc : Continuous (collarInitialTime vert) := (collarInitialTime vert).continuous
    have h0 : collarInitialTime vert (0, 0) = 0 := by simp [collarInitialTime]
    exact (continuous_abs.comp hc).continuousAt.eventually_lt continuousAt_const (by
      simpa [h0] using hη)
  have hD : ∀ᶠ a in 𝓝 ((0 : E n), (0 : ℝ)), dist (collarInitialPhase g ε δ vert a) q₀ < η :=
    hi.continuousAt.eventually (by rw [hi0]; exact Metric.ball_mem_nhds _ hη)
  filter_upwards [hRO, hHp, hIO, hT, hD] with a h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, h4, fun t ht => ?_⟩
  refine hFη (y := (collarInitialPhase g ε δ vert a, t)) ?_
  rw [Prod.dist_eq]
  refine max_lt h5 ?_
  simpa [Real.dist_eq] using ht

end good

section pointwise
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))

/-- At a good source point the flow endpoint has Hamiltonian energy one half, and the momentum
pairs with the characteristic differential to the vertical coordinate. -/
theorem collar_good_facts (hS : CollarSetup I g ε vert H φ O) (δ η : ℝ) (hη : 0 < η)
    (a : E n × ℝ) (ha : CollarGood g ε δ vert H φ O hK η a) :
    let F : CollarPhase n → CollarPhase n := fun q =>
      ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK q
        (collarInitialTime vert a)
    F (collarInitialPhase g ε δ vert a) ∈ O ∧
    collarMetricHamiltonian g ε vert (F (collarInitialPhase g ε δ vert a)) = 1 / 2 ∧
    ∀ u : E n, inner ℝ (F (collarInitialPhase g ε δ vert a)).2.1
      (fderiv ℝ (collarCharacteristic g ε δ vert
        (collarHamiltonianField (collarPhaseJ n) H φ) hK) a (u, 0)).1 = u vert := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  intro F
  have hpath : ∀ t ∈ Ioo (-η) η, ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK
      (collarInitialPhase g ε δ vert a) t ∈ O := fun t ht => h5 t (abs_lt.mpr ⟨ht.1, ht.2⟩)
  have hmem : collarInitialTime vert a ∈ Ioo (-η) η := ⟨(abs_lt.mp h4).1, (abs_lt.mp h4).2⟩
  refine ⟨hpath _ hmem, ?_, ?_⟩
  · have hflow := collarHamiltonianFlow_energy _ (collarPhaseJ_skew n) H hS.hH φ hS.hφ hS.hc hK
      (collarInitialPhase g ε δ vert a) (collarInitialTime vert a)
    have hen := collarInitialPhase_energy g ε δ vert a h2
    rw [← hS.hEq _ (hpath _ hmem), hflow, hS.hEq _ h3]
    exact hen
  · intro u
    exact collarCharacteristic_momentum_pairing g ε δ vert H hS.hH φ hS.hφ hS.hc hK O hS.hO hS.hM
      hS.hEq hS.hφO a u h1 h3 h2 (Ioo (-η) η) isOpen_Ioo isPreconnected_Ioo ⟨by linarith, hη⟩
      hpath hmem

end pointwise

theorem isInvertible_of_near_id {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (T : X →L[ℝ] X) (h : ‖T - ContinuousLinearMap.id ℝ X‖ < 1) :
    T.IsInvertible := by
  have h1 : ‖-(T - ContinuousLinearMap.id ℝ X)‖ < 1 := by rwa [norm_neg]
  let u := Units.oneSub (-(T - ContinuousLinearMap.id ℝ X)) h1
  refine ⟨ContinuousLinearEquiv.ofUnit u, ?_⟩
  ext x
  have hu : (u : X →L[ℝ] X) = T := by
    simp [u, Units.val_oneSub]
    ext y; simp
  rw [← hu]
  rfl

section homeo
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))

include hK in
theorem collar_local_homeo (hS : CollarSetup I g ε vert H φ O) (hg0 : g 0 = 1) (δ : ℝ) :
    ∃ e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ),
      (e : E n × ℝ → E n × ℝ) = collarCharacteristic g ε δ vert
        (collarHamiltonianField (collarPhaseJ n) H φ) hK ∧
      ((0 : E n), (0 : ℝ)) ∈ e.source ∧ ((0 : E n), (0 : ℝ)) ∈ e.target := by
  have hW := (collar_hamiltonian_smooth_data hS).1
  have hH0 : ContDiffAt ℝ ∞ (collarMetricHamiltonian g ε vert)
      (collarSurface vert δ (0 : E n), collarConormal vert δ (0 : E n), 0) := by
    simpa [collarSurface, collarConormal, collarTangential] using
      hS.hM.contDiffAt (hS.hO.mem_nhds hS.hq)
  have hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ (0 : E n), collarConormal vert δ (0 : E n), 0) := by
    have h := collarMetricHamiltonian_flat g hg0 ε vert (axis vert)
    have hn : ‖(axis vert : E n)‖ = 1 := by simp [axis]
    have hpos : 0 < collarMetricHamiltonian g ε vert (0, axis vert, 0) := by
      rw [h, hn]; norm_num
    simpa [collarSurface, collarConormal, collarTangential] using hpos
  have hv := collarMetric_base_velocity g hg0 ε δ vert H hS.hH φ O hS.hO hS.hq hS.hEq
    (hS.hφO _ hS.hq)
  obtain ⟨e, he, hes, het, -⟩ := collarCharacteristic_localInverse g ε δ vert _ hK hW hH0 hp hv.1 hv.2
  have hf0 := (collar_base_facts hK hS hg0 δ).2.2.2.2
  rw [hf0] at het
  exact ⟨e, he, hes, het⟩

end homeo

/-- The characteristic map of the cut-off Hamiltonian flow. -/
abbrev collarFlowMap {n : ℕ} (g : MetricField n) (ε δ : ℝ) (vert : Fin n)
    (H φ : CollarPhase n → ℝ) {K : ℝ≥0}
    (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)) : E n × ℝ → E n × ℝ :=
  collarCharacteristic g ε δ vert (collarHamiltonianField (collarPhaseJ n) H φ) hK

/-- Neighborhoods on which the characteristic chart is well behaved. -/
structure RawChart {n : ℕ} (g : MetricField n) (ε δ : ℝ) (vert : Fin n)
    (H φ : CollarPhase n → ℝ) (O : Set (CollarPhase n)) {K : ℝ≥0}
    (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))
    (e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)) (ρ η s : ℝ) : Prop where
  ρ_pos : 0 < ρ
  η_pos : 0 < η
  s_pos : 0 < s
  coe_eq : (e : E n × ℝ → E n × ℝ) = collarFlowMap g ε δ vert H φ hK
  good : ∀ a ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ, CollarGood g ε δ vert H φ O hK η a ∧
    a ∈ e.source ∧ ‖fderiv ℝ (collarFlowMap g ε δ vert H φ hK) a - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 4
  target : ∀ b ∈ Metric.ball ((0 : E n), (0 : ℝ)) s, b ∈ e.target ∧
    e.symm b ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ

section raw
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))

include hK in
theorem collar_chart_raw (hS : CollarSetup I g ε vert H φ O) (hg0 : g 0 = 1) (δ : ℝ) :
    ∃ (e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)) (ρ η s : ℝ),
      RawChart g ε δ vert H φ O hK e ρ η s := by
  obtain ⟨hi, hi0, hf, hfd, hf0⟩ := collar_base_facts hK hS hg0 δ
  obtain ⟨e, he, hes, het⟩ := collar_local_homeo hK hS hg0 δ
  obtain ⟨η, hη, hgood⟩ := collar_good_eventually hK hS hg0 δ
  let f := collarFlowMap g ε δ vert H φ hK
  have hfc : ContinuousAt (fderiv ℝ f) ((0 : E n), (0 : ℝ)) :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have hnear : ∀ᶠ a in 𝓝 ((0 : E n), (0 : ℝ)),
      ‖fderiv ℝ f a - ContinuousLinearMap.id ℝ _‖ ≤ 1 / 4 := by
    have hc : ContinuousAt (fun a => ‖fderiv ℝ f a - ContinuousLinearMap.id ℝ (E n × ℝ)‖)
        ((0 : E n), (0 : ℝ)) := (hfc.sub continuousAt_const).norm
    have h0 : ‖fderiv ℝ f ((0 : E n), (0 : ℝ)) - ContinuousLinearMap.id ℝ (E n × ℝ)‖ = 0 := by
      rw [hfd]; simp
    exact (hc.eventually_lt continuousAt_const (by rw [h0]; norm_num)).mono fun a ha => ha.le
  have hsrc : ∀ᶠ a in 𝓝 ((0 : E n), (0 : ℝ)), a ∈ e.source := e.open_source.mem_nhds hes
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hgood.and hnear).and hsrc)
  have hea0 : e ((0 : E n), (0 : ℝ)) = ((0 : E n), (0 : ℝ)) := by
    rw [he]; exact hf0
  have hsa0 : e.symm ((0 : E n), (0 : ℝ)) = ((0 : E n), (0 : ℝ)) := by
    have := e.left_inv hes
    rwa [hea0] at this
  have hT : e.target ∩ e.symm ⁻¹' Metric.ball ((0 : E n), (0 : ℝ)) ρ ∈
      𝓝 ((0 : E n), (0 : ℝ)) := by
    refine Filter.inter_mem (e.open_target.mem_nhds het) ?_
    refine (e.continuousAt_symm het).preimage_mem_nhds ?_
    rw [hsa0]; exact Metric.ball_mem_nhds _ hρ
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨e, ρ, η, s, ⟨hρ, hη, hs, he, fun a ha => ?_, fun b hb => hsub hb⟩⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hball a ha
  exact ⟨h1, h3, h2⟩

end raw

section rawfacts
variable {n : ℕ} {I : Interface n} {g : MetricField n} {ε δ : ℝ} {vert : Fin n}
  {H φ : CollarPhase n → ℝ} {O : Set (CollarPhase n)}
  {K : ℝ≥0} {hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)}
  {e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)} {ρ η s : ℝ}

theorem RawChart.flow_smoothAt (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) {a : E n × ℝ}
    (ha : a ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ) :
    ContDiffAt ℝ ∞ (collarFlowMap g ε δ vert H φ hK) a := by
  obtain ⟨⟨h1, h2, -⟩, -, -⟩ := hR.good a ha
  exact collarCharacteristic_smoothAt g ε δ vert _ hK (collar_hamiltonian_smooth_data hS).1 a
    (hS.hM.contDiffAt (hS.hO.mem_nhds h1)) h2

theorem RawChart.symm_smoothAt (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) {b : E n × ℝ}
    (hb : b ∈ Metric.ball ((0 : E n), (0 : ℝ)) s) :
    ContDiffAt ℝ ∞ e.symm b := by
  obtain ⟨hbt, hba⟩ := hR.target b hb
  have hfs := hR.flow_smoothAt hS hba
  obtain ⟨-, -, hnear⟩ := hR.good _ hba
  have hinv := isInvertible_of_near_id _ (lt_of_le_of_lt hnear (by norm_num))
  obtain ⟨M, hM⟩ := hinv
  have hd : HasFDerivAt e (M : (E n × ℝ) →L[ℝ] (E n × ℝ)) (e.symm b) := by
    rw [hM, hR.coe_eq]
    exact (hfs.differentiableAt (by simp)).hasFDerivAt
  exact e.contDiffAt_symm hbt hd (by rw [hR.coe_eq]; exact hfs)

/-- The eikonal equation for the inverse time of the characteristic chart. -/
theorem RawChart.eikonal_at (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) (hg : SmoothElliptic I.U g) {x : E n} {lam : ℝ}
    (hb : (x, lam) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s) :
    lam • x ∈ I.U ∧
    gInner (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z)) x
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z))
        (fun z => (e.symm (z, lam)).1 vert) x)
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • g (lam • z))
        (fun z => (e.symm (z, lam)).1 vert) x) = 1 := by
  obtain ⟨hbt, hba⟩ := hR.target _ hb
  set a := e.symm (x, lam) with ha
  obtain ⟨hgood, hsrc, hnear⟩ := hR.good a hba
  obtain ⟨hFO, hEn, hpair⟩ := collar_good_facts hK hS δ η hR.η_pos a hgood
  set Fpt := ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK
    (collarInitialPhase g ε δ vert a) (collarInitialTime vert a) with hFpt
  have hfa : collarFlowMap g ε δ vert H φ hK a = (x, lam) := by
    rw [← hR.coe_eq]; exact e.right_inv hbt
  have hproj : collarFlowMap g ε δ vert H φ hK a = (Fpt.1, Fpt.2.2) := rfl
  have hF1 : Fpt.1 = x := by have := hfa; rw [hproj] at this; exact (Prod.mk.inj this).1
  have hF2 : Fpt.2.2 = lam := by have := hfa; rw [hproj] at this; exact (Prod.mk.inj this).2
  have hFeq : Fpt = (x, Fpt.2.1, lam) := by
    rw [← hF1, ← hF2]
  have hU : lam • x ∈ I.U := by
    have := hS.hOU _ hFO
    rwa [hF1, hF2] at this
  refine ⟨hU, ?_⟩
  have hE : collarMetricHamiltonian g ε vert (x, Fpt.2.1, lam) = 1 / 2 := by
    rw [← hFeq]; exact hEn
  have hP : (g (lam • x)).PosDef := hg.2 _ hU
  have hfd : DifferentiableAt ℝ (collarFlowMap g ε δ vert H φ hK) (e.symm (x, lam)) :=
    ((hR.flow_smoothAt hS hba).differentiableAt (by simp))
  have hgd : DifferentiableAt ℝ e.symm (x, lam) :=
    ((hR.symm_smoothAt hS hb).differentiableAt (by simp))
  have hright : (fun z => collarFlowMap g ε δ vert H φ hK (e.symm z)) =ᶠ[𝓝 (x, lam)] id := by
    filter_upwards [e.open_target.mem_nhds hbt] with z hz
    rw [← hR.coe_eq]; exact e.right_inv hz
  have hparam : (fun z => (e.symm z).2) =ᶠ[𝓝 (x, lam)] fun z => z.2 := by
    filter_upwards [hright, e.open_target.mem_nhds hbt] with z hz hzt
    have h1 := collarCharacteristic_parameter g ε δ vert H φ hK (e.symm z)
    have h2 : (collarFlowMap g ε δ vert H φ hK (e.symm z)).2 = z.2 := by rw [hz]; rfl
    exact (h1.symm.trans h2)
  exact collar_inverse_time_eikonal g ε lam vert x Fpt.2.1 (collarFlowMap g ε δ vert H φ hK)
    e.symm hfd hgd hright hparam hpair hP hE

theorem RawChart.symm_base (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) (hg0 : g 0 = 1) :
    e.symm ((0 : E n), (0 : ℝ)) = ((0 : E n), (0 : ℝ)) ∧
    HasFDerivAt e.symm (ContinuousLinearMap.id ℝ (E n × ℝ)) ((0 : E n), (0 : ℝ)) := by
  obtain ⟨hi, hi0, hf, hfd, hf0⟩ := collar_base_facts hK hS hg0 δ
  have h0 : ((0 : E n), (0 : ℝ)) ∈ Metric.ball ((0 : E n), (0 : ℝ)) ρ :=
    Metric.mem_ball_self hR.ρ_pos
  have hs0 : ((0 : E n), (0 : ℝ)) ∈ Metric.ball ((0 : E n), (0 : ℝ)) s :=
    Metric.mem_ball_self hR.s_pos
  obtain ⟨-, hsrc, -⟩ := hR.good _ h0
  obtain ⟨hbt, -⟩ := hR.target _ hs0
  have hea0 : e ((0 : E n), (0 : ℝ)) = ((0 : E n), (0 : ℝ)) := by
    rw [hR.coe_eq]; exact hf0
  have hsa0 : e.symm ((0 : E n), (0 : ℝ)) = ((0 : E n), (0 : ℝ)) := by
    have := e.left_inv hsrc
    rwa [hea0] at this
  refine ⟨hsa0, ?_⟩
  have hdf : HasFDerivAt (collarFlowMap g ε δ vert H φ hK)
      ((ContinuousLinearEquiv.refl ℝ (E n × ℝ) : (E n × ℝ) ≃L[ℝ] (E n × ℝ)) :
        (E n × ℝ) →L[ℝ] (E n × ℝ)) (e.symm ((0 : E n), (0 : ℝ))) := by
    rw [hsa0]
    have := (hf.differentiableAt (by simp)).hasFDerivAt
    rw [hfd] at this
    exact this
  have hright : ∀ᶠ y in 𝓝 ((0 : E n), (0 : ℝ)),
      collarFlowMap g ε δ vert H φ hK (e.symm y) = y := by
    filter_upwards [e.open_target.mem_nhds hbt] with z hz
    rw [← hR.coe_eq]; exact e.right_inv hz
  have := HasFDerivAt.of_local_left_inverse (e.continuousAt_symm hbt) hdf hright
  have hid : ((ContinuousLinearEquiv.refl ℝ (E n × ℝ)).symm : (E n × ℝ) →L[ℝ] (E n × ℝ)) =
      ContinuousLinearMap.id ℝ _ := by ext x <;> rfl
  rw [hid] at this
  exact this

/-- The differential of the inverse time at the base point. -/
theorem RawChart.dpsi_base (hR : RawChart g ε δ vert H φ O hK e ρ η s)
    (hS : CollarSetup I g ε vert H φ O) (hg0 : g 0 = 1) (u : E n) (t : ℝ) :
    fderiv ℝ (fun w : E n × ℝ => (e.symm w).1 vert) ((0 : E n), (0 : ℝ)) (u, t) = u vert := by
  obtain ⟨-, hd⟩ := hR.symm_base hS hg0
  let V : (E n × ℝ) →L[ℝ] ℝ := (EuclideanSpace.proj vert).comp (ContinuousLinearMap.fst ℝ (E n) ℝ)
  have h := V.hasFDerivAt.comp ((0 : E n), (0 : ℝ)) hd
  have h' : HasFDerivAt (fun w : E n × ℝ => (e.symm w).1 vert) (V.comp (ContinuousLinearMap.id ℝ _))
      ((0 : E n), (0 : ℝ)) := h
  rw [h'.fderiv]
  simp [V]

end rawfacts

end LocalCalderon.Thm21.Geom.Construct
