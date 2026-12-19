module

public import Proof.LocalCalderon.CollarD1FlowAction
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal
open LocalCalderon.Thm21

/-- First variations of the normalized initial phase have zero energy derivative. -/
theorem collarInitialPhase_energy_variation {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (H : CollarPhase n → ℝ) (hH : ContDiff ℝ ∞ H)
    (O : Set (CollarPhase n)) (hO : IsOpen O)
    (hM : ContDiffOn ℝ ∞ (collarMetricHamiltonian g ε vert) O)
    (hEq : ∀ q ∈ O, H q = collarMetricHamiltonian g ε vert q)
    (a u : E n × ℝ)
    (hraw : (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2) ∈ O)
    (hinit : collarInitialPhase g ε δ vert a ∈ O)
    (hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2)) :
    fderiv ℝ H (collarInitialPhase g ε δ vert a)
      (fderiv ℝ (collarInitialPhase g ε δ vert) a u) = 0 := by
  let R : E n × ℝ → CollarPhase n := fun z =>
    (collarSurface vert δ z.1, collarConormal vert δ z.1, z.2)
  let I := collarInitialPhase g ε δ vert
  have hRawSmooth : ContDiffAt ℝ ∞ R a :=
    ((collarSurface_smooth vert δ).contDiffAt.comp a contDiffAt_fst).prodMk
      (((collarConormal_smooth vert δ).contDiffAt.comp a contDiffAt_fst).prodMk contDiffAt_snd)
  have hm : ContDiffAt ℝ ∞ (collarMetricHamiltonian g ε vert) (R a) :=
    hM.contDiffAt (hO.mem_nhds hraw)
  have hi : ContDiffAt ℝ ∞ I a := collarInitialPhase_smoothAt g ε δ vert a hm hp
  have hpositive : ∀ᶠ z in 𝓝 a, 0 < collarMetricHamiltonian g ε vert (R z) :=
    continuousAt_const.eventually_lt (hm.comp a hRawSmooth).continuousAt hp
  have hwithin : ∀ᶠ z in 𝓝 a, I z ∈ O := hi.continuousAt.eventually (hO.mem_nhds hinit)
  have heq : (fun z => H (I z)) =ᶠ[𝓝 a] (fun _ => (1 / 2 : ℝ)) := by
    filter_upwards [hpositive, hwithin] with z hz ho
    rw [hEq (I z) ho]
    exact collarInitialPhase_energy g ε δ vert z hz
  have hchain := (hH.differentiable (by simp) (I a)).hasFDerivAt.comp a
    (hi.differentiableAt (by simp)).hasFDerivAt
  have hzero := heq.fderiv_eq (𝕜 := ℝ)
  have h := congrArg (fun L : (E n × ℝ) →L[ℝ] ℝ => L u) hchain.fderiv
  change fderiv ℝ (fun z => H (I z)) a u = _ at h
  rw [hzero] at h
  simpa using h.symm

/-- Position and parameter components of the initial-data differential. -/
theorem collarInitialPhase_fderiv_components {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (a u : E n × ℝ) (hi : DifferentiableAt ℝ (collarInitialPhase g ε δ vert) a) :
    (fderiv ℝ (collarInitialPhase g ε δ vert) a u).1 =
      fderiv ℝ (collarSurface vert δ) a.1 u.1 ∧
    (fderiv ℝ (collarInitialPhase g ε δ vert) a u).2.2 = u.2 := by
  let I := collarInitialPhase g ε δ vert
  let X : CollarPhase n →L[ℝ] E n := ContinuousLinearMap.fst ℝ (E n) (E n × ℝ)
  let L : CollarPhase n →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (E n) ℝ).comp
    (ContinuousLinearMap.snd ℝ (E n) (E n × ℝ))
  have hX := X.hasFDerivAt.comp a hi.hasFDerivAt
  have hSurf := ((collarSurface_smooth vert δ).differentiable (by simp) a.1).hasFDerivAt.comp a
    (ContinuousLinearMap.fst ℝ (E n) ℝ).hasFDerivAt
  have hL := L.hasFDerivAt.comp a hi.hasFDerivAt
  have hpar : HasFDerivAt (fun z : E n × ℝ => z.2) (ContinuousLinearMap.snd ℝ (E n) ℝ) a := (ContinuousLinearMap.snd ℝ (E n) ℝ).hasFDerivAt
  change HasFDerivAt (fun z => collarSurface vert δ z.1) _ a at hX
  change HasFDerivAt (fun z => collarSurface vert δ z.1) _ a at hSurf
  change HasFDerivAt (fun z : E n × ℝ => z.2) _ a at hL
  constructor
  · exact congrArg (fun T : (E n × ℝ) →L[ℝ] E n => T u) (hX.unique hSurf)
  · exact congrArg (fun T : (E n × ℝ) →L[ℝ] ℝ => T u) (hL.unique hpar)

/-- Transport of the initial conormal annihilation along the cut-off Hamiltonian flow. -/
theorem collarInitialPhase_conormal_propagates {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (H : CollarPhase n → ℝ) (hH : ContDiff ℝ ∞ H)
    (φ : CollarPhase n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {K : ℝ≥0} (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))
    (O : Set (CollarPhase n)) (hO : IsOpen O)
    (hM : ContDiffOn ℝ ∞ (collarMetricHamiltonian g ε vert) O)
    (hEq : ∀ q ∈ O, H q = collarMetricHamiltonian g ε vert q)
    (hφO : ∀ q ∈ O, φ q = 1) (a : E n × ℝ) (u : E n)
    (hraw : (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2) ∈ O)
    (hinit : collarInitialPhase g ε δ vert a ∈ O)
    (hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2))
    (S : Set ℝ) (hS : IsOpen S) (hSc : IsPreconnected S) (hzero : (0 : ℝ) ∈ S)
    (hpath : ∀ t ∈ S, ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK
      (collarInitialPhase g ε δ vert a) t ∈ O) (t : ℝ) (ht : t ∈ S) :
    let W := collarHamiltonianField (collarPhaseJ n) H φ
    let F : CollarPhase n × ℝ → CollarPhase n := fun z => ODE.globalSolution W hK z.1 z.2
    let q := collarInitialPhase g ε δ vert a
    let v := fderiv ℝ (collarInitialPhase g ε δ vert) a (u, 0)
    inner ℝ (F (q, t)).2.1 (fderiv ℝ F (q, t) (v, 0)).1 = 0 := by
  let W := collarHamiltonianField (collarPhaseJ n) H φ
  let F : CollarPhase n × ℝ → CollarPhase n := fun z => ODE.globalSolution W hK z.1 z.2
  let q := collarInitialPhase g ε δ vert a
  let v := fderiv ℝ (collarInitialPhase g ε δ vert) a (u, 0)
  have hm := hM.contDiffAt (hO.mem_nhds hraw)
  have hi := collarInitialPhase_smoothAt g ε δ vert a hm hp
  have hcomponents := collarInitialPhase_fderiv_components g ε δ vert a (u, 0)
    (hi.differentiableAt (by simp))
  have hv : v.2.2 = 0 := hcomponents.2
  have henergy : fderiv ℝ H q v = 0 :=
    collarInitialPhase_energy_variation g ε δ vert H hH O hO hM hEq a (u, 0) hraw hinit hp
  have hEuler := fun z hz => collarMetric_action_euler g ε vert H hH φ O hO hφO hEq z hz
  have hpair := collarPhaseFlow_pairing H hH φ hφ hc hK O hO hφO hEuler
    q v hv henergy S hS hSc hpath hzero ht
  have hW : ContDiff ℝ ∞ W := (collarHamiltonianField_properties _ (collarPhaseJ_skew n)
    H hH φ hφ hc).1
  have hinitpair : inner ℝ (F (q, 0)).2.1 (fderiv ℝ F (q, 0) (v, 0)).1 = 0 := by
    rw [collar_flow_fderiv_zero W hK hW q v 0]
    simp only [zero_smul, add_zero]
    have hFzero : F (q, 0) = q := ODE.globalSolution_zero W hK q
    rw [hFzero, hcomponents.1]
    exact collarInitialPhase_surface_tangent g ε δ vert a u
  exact hpair.symm.trans hinitpair

end LocalCalderon.Thm21.Geom.Construct
