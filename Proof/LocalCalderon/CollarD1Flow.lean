module

public import Proof.LocalCalderon.CollarD1Tools
public import TauCeti.Analysis.ODE.InitialCondition
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct

/-- A first integral is constant along any global integral curve tangent to its level sets. -/
theorem collar_flow_conservation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : E → ℝ) (V : E → E) (γ : ℝ → E)
    (hH : Differentiable ℝ H)
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    (hfirst : ∀ t, fderiv ℝ H (γ t) (V (γ t)) = 0) (t : ℝ) :
    H (γ t) = H (γ 0) := by
  have hd (s : ℝ) : HasDerivAt (fun u => H (γ u)) 0 s := by
    have h := (hH (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
    rw [hfirst s] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0

open Set Filter Topology
open scoped ContDiff NNReal

/-- A smooth field on an open set admits a compactly supported, globally Lipschitz
extension agreeing with it near a chosen point. -/
theorem collar_cutoff_field {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (V : X → X) {O : Set X} (hO : IsOpen O)
    (hV : ContDiffOn ℝ ∞ V O) {a : X} (ha : a ∈ O) :
    ∃ W : X → X, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∃ K : ℝ≥0, LipschitzWith K W) ∧ W =ᶠ[𝓝 a] V := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO a ha
  let φ : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let W : X → X := fun x => φ x • V x
  have hs : tsupport φ ⊆ O := by
    rw [φ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hball
  have hw : ContDiff ℝ ∞ W := contDiff_smul_of_tsupport hO hV φ.contDiff hs
  have hc : HasCompactSupport W := φ.hasCompactSupport.smul_right
  refine ⟨W, hw, hc, ContDiff.lipschitzWith_of_hasCompactSupport hc hw (by simp), ?_⟩
  filter_upwards [Metric.ball_mem_nhds a (show 0 < r / 4 by positivity)] with x hx
  simp [W, φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)]

/-- The global flow of a cut-off field is jointly smooth in time and initial state. -/
theorem collar_cutoff_flow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (W : X → X) {K : ℝ≥0} (hK : LipschitzWith K W)
    (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (fun p : X × ℝ => ODE.globalSolution W hK p.1 p.2) ∧
    (∀ x, ODE.globalSolution W hK x 0 = x) ∧
    (∀ x t, HasDerivAt (ODE.globalSolution W hK x) (W (ODE.globalSolution W hK x t)) t) := by
  refine ⟨?_, ODE.globalSolution_zero W hK, ODE.hasDerivAt_globalSolution W hK⟩
  simpa using ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) W hK (by simpa using hW)

/-- For initial states near `a` and small time, the flow stays in any open set containing `a`. -/
theorem collar_flow_eventually_in {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (W : X → X) {K : ℝ≥0} (hK : LipschitzWith K W)
    (hW : ContDiff ℝ ∞ W) {a : X} {O : Set X} (hO : IsOpen O) (ha : a ∈ O) :
    ∀ᶠ p : X × ℝ in 𝓝 (a, 0), ODE.globalSolution W hK p.1 p.2 ∈ O := by
  have hc : ContinuousAt (fun p : X × ℝ => ODE.globalSolution W hK p.1 p.2) (a, 0) :=
    (collar_cutoff_flow W hK hW).1.continuous.continuousAt
  exact hc.preimage_mem_nhds (by simpa using hO.mem_nhds ha)

/-- Any linear coordinate annihilating the field is frozen along its flow. -/
theorem collar_flow_frozen {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (W : X → X) {K : ℝ≥0} (hK : LipschitzWith K W)
    (L : X →L[ℝ] ℝ) (hL : ∀ x, L (W x) = 0) (x : X) (t : ℝ) :
    L (ODE.globalSolution W hK x t) = L x := by
  have h := collar_flow_conservation L W (ODE.globalSolution W hK x)
    L.differentiable (ODE.hasDerivAt_globalSolution W hK x) (fun s => by simpa using hL _) t
  simpa using h

/-- A first integral is constant on a connected open time interval whenever the
trajectory stays in the region where the first-integral identity holds. -/
theorem collar_flow_local_conservation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (H : X → ℝ) (V : X → X) (γ : ℝ → X) (S : Set ℝ)
    (hS : IsOpen S) (hSc : IsPreconnected S)
    (hH : ∀ t ∈ S, DifferentiableAt ℝ H (γ t))
    (hγ : ∀ t ∈ S, HasDerivAt γ (V (γ t)) t)
    (hfirst : ∀ t ∈ S, fderiv ℝ H (γ t) (V (γ t)) = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) : H (γ t₁) = H (γ t₂) := by
  have hd (t : ℝ) (ht : t ∈ S) : HasDerivAt (fun u => H (γ u)) 0 t := by
    have h := (hH t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    rw [hfirst t ht] at h
    exact h
  exact hS.is_const_of_deriv_eq_zero hSc (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht₁ ht₂

end LocalCalderon.Thm21.Geom.Construct
