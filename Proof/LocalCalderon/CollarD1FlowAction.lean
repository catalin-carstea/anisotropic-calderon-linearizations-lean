module

public import Proof.LocalCalderon.CollarD1FlowVariation
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal
open LocalCalderon.Thm21

/-- Infinitesimal first-variation identity for the canonical one-form. -/
theorem collarPhase_action_differential {n : ℕ} (H : CollarPhase n → ℝ)
    (hH : ContDiff ℝ ∞ H) (φ : CollarPhase n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (O : Set (CollarPhase n)) (hO : IsOpen O) (hφO : ∀ q ∈ O, φ q = 1)
    (hEuler : ∀ q ∈ O, inner ℝ q.2.1 (collarHamiltonianField (collarPhaseJ n) H φ q).1 = 2 * H q)
    (q v : CollarPhase n) (hq : q ∈ O) (hv : v.2.2 = 0) :
    let W := collarHamiltonianField (collarPhaseJ n) H φ
    inner ℝ (W q).2.1 v.1 + inner ℝ q.2.1 (fderiv ℝ W q v).1 = fderiv ℝ H q v := by
  let W := collarHamiltonianField (collarPhaseJ n) H φ
  have hW : ContDiff ℝ ∞ W := by
    exact hφ.smul ((collarPhaseJ n).contDiff.comp (hH.fderiv_right (m := ∞) (by simp)))
  let P : CollarPhase n →L[ℝ] E n :=
    (ContinuousLinearMap.fst ℝ (E n) ℝ).comp
      (ContinuousLinearMap.snd ℝ (E n) (E n × ℝ))
  let X : CollarPhase n →L[ℝ] E n := ContinuousLinearMap.fst ℝ (E n) (E n × ℝ)
  have heq : (fun z => inner ℝ z.2.1 (W z).1) =ᶠ[𝓝 q] fun z => 2 * H z := by
    filter_upwards [hO.mem_nhds hq] with z hz
    exact hEuler z hz
  have hd1 := P.hasFDerivAt.inner ℝ (X.hasFDerivAt.comp q (hW.differentiable (by simp) q).hasFDerivAt)
  change HasFDerivAt (fun z => inner ℝ z.2.1 (W z).1) _ q at hd1
  have hd2 := (hH.differentiable (by simp) q).hasFDerivAt.const_mul 2
  have hd : fderiv ℝ (fun z => inner ℝ z.2.1 (W z).1) q v =
      2 * fderiv ℝ H q v := by
    rw [heq.fderiv_eq]
    simpa using congrArg (fun L : CollarPhase n →L[ℝ] ℝ => L v) hd2.fderiv
  have hd' : inner ℝ q.2.1 (fderiv ℝ W q v).1 + inner ℝ v.2.1 (W q).1 =
      2 * fderiv ℝ H q v := by
    rw [← hd]
    rw [hd1.fderiv]
    simp [P, X, fderivInnerCLM_apply]
  have hWq : W q = collarPhaseJ n (fderiv ℝ H q) := by
    simp [W, collarHamiltonianField, hφO q hq]
  have hj := collarPhaseJ_pairing (fderiv ℝ H q) v hv
  rw [← hWq] at hj
  have hc := real_inner_comm v.2.1 (W q).1
  linarith

/-- A frozen parameter remains frozen under initial-point variations. -/
theorem collarPhaseFlow_variation_parameter {n : ℕ} (H : CollarPhase n → ℝ)
    (hH : ContDiff ℝ ∞ H) (φ : CollarPhase n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {K : ℝ≥0}
    (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))
    (q v : CollarPhase n) (t : ℝ) :
    (fderiv ℝ (fun z : CollarPhase n × ℝ =>
      ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK z.1 z.2)
      (q, t) (v, 0)).2.2 = v.2.2 := by
  let W := collarHamiltonianField (collarPhaseJ n) H φ
  let F : CollarPhase n × ℝ → CollarPhase n := fun z => ODE.globalSolution W hK z.1 z.2
  let L : CollarPhase n →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (E n) ℝ).comp
      (ContinuousLinearMap.snd ℝ (E n) (E n × ℝ))
  have hW : ContDiff ℝ ∞ W := (collarHamiltonianField_properties _ (collarPhaseJ_skew n)
    H hH φ hφ hc).1
  have hF : Differentiable ℝ F := (collar_cutoff_flow W hK hW).1.differentiable (by simp)
  have h1 := L.hasFDerivAt.comp q
    ((hF (q, t)).hasFDerivAt.comp q (hasFDerivAt_prodMk_left q t))
  have heq : (fun z : CollarPhase n => L (F (z, t))) = L := by
    funext z
    exact collarPhaseFlow_parameter n H φ hK z t
  change HasFDerivAt (fun z : CollarPhase n => L (F (z, t))) _ q at h1
  rw [heq] at h1
  have hv' := congrArg (fun M : CollarPhase n →L[ℝ] ℝ => M v) (h1.unique L.hasFDerivAt)
  exact hv'

/-- A conormal first variation is propagated by the Hamiltonian flow on a region where
the cut-off is one and the quadratic Euler identity holds. -/
theorem collarPhaseFlow_pairing {n : ℕ} (H : CollarPhase n → ℝ)
    (hH : ContDiff ℝ ∞ H) (φ : CollarPhase n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) {K : ℝ≥0}
    (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))
    (O : Set (CollarPhase n)) (hO : IsOpen O) (hφO : ∀ q ∈ O, φ q = 1)
    (hEuler : ∀ q ∈ O, inner ℝ q.2.1 (collarHamiltonianField (collarPhaseJ n) H φ q).1 = 2 * H q)
    (q v : CollarPhase n) (hv : v.2.2 = 0) (henergy : fderiv ℝ H q v = 0)
    (S : Set ℝ) (hS : IsOpen S) (hSc : IsPreconnected S)
    (hpath : ∀ t ∈ S, ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK q t ∈ O)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    let W := collarHamiltonianField (collarPhaseJ n) H φ
    let F : CollarPhase n × ℝ → CollarPhase n := fun z => ODE.globalSolution W hK z.1 z.2
    inner ℝ (F (q, t₁)).2.1 (fderiv ℝ F (q, t₁) (v, 0)).1 =
      inner ℝ (F (q, t₂)).2.1 (fderiv ℝ F (q, t₂) (v, 0)).1 := by
  let W := collarHamiltonianField (collarPhaseJ n) H φ
  let F : CollarPhase n × ℝ → CollarPhase n := fun z => ODE.globalSolution W hK z.1 z.2
  let A : ℝ → CollarPhase n := fun t => fderiv ℝ F (q, t) (v, 0)
  let P : CollarPhase n →L[ℝ] E n :=
    (ContinuousLinearMap.fst ℝ (E n) ℝ).comp
      (ContinuousLinearMap.snd ℝ (E n) (E n × ℝ))
  let X : CollarPhase n →L[ℝ] E n := ContinuousLinearMap.fst ℝ (E n) (E n × ℝ)
  have hW : ContDiff ℝ ∞ W := (collarHamiltonianField_properties _ (collarPhaseJ_skew n)
    H hH φ hφ hc).1
  have hd (t : ℝ) (ht : t ∈ S) : HasDerivAt
      (fun s => inner ℝ (P (F (q, s))) (X (A s))) 0 t := by
    have hq := P.hasFDerivAt.comp_hasDerivAt t (ODE.hasDerivAt_globalSolution W hK q t)
    have ha := X.hasFDerivAt.comp_hasDerivAt t (collar_flow_variation W hK hW q v t)
    have hpair := hq.inner ℝ ha
    have hparam : (A t).2.2 = 0 := by
      rw [collarPhaseFlow_variation_parameter H hH φ hφ hc hK q v t, hv]
    have he : fderiv ℝ H (F (q, t)) (A t) = 0 := by
      rw [collarHamiltonianFlow_energy_variation _ (collarPhaseJ_skew n) H hH φ hφ hc hK q v t, henergy]
    have hact := collarPhase_action_differential H hH φ hφ O hO hφO hEuler
      (F (q, t)) (A t) (hpath t ht) hparam
    have hz : inner ℝ (P (F (q, t))) (X (fderiv ℝ W (F (q, t)) (A t))) +
        inner ℝ (P (W (F (q, t)))) (X (A t)) = 0 := by
      change inner ℝ (F (q, t)).2.1 (fderiv ℝ W (F (q, t)) (A t)).1 +
        inner ℝ (W (F (q, t))).2.1 (A t).1 = 0
      linarith [hact, he]
    change HasDerivAt (fun s => inner ℝ (P (F (q, s))) (X (A s)))
      (inner ℝ (P (F (q, t))) (X (fderiv ℝ W (F (q, t)) (A t))) +
       inner ℝ (P (W (F (q, t)))) (X (A t))) t at hpair
    rw [hz] at hpair
    exact hpair
  exact hS.is_const_of_deriv_eq_zero hSc (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht₁ ht₂

/-- The Euler hypothesis for the action identity holds wherever a smooth extension agrees
with the metric Hamiltonian and the cutoff equals one. -/
theorem collarMetric_action_euler {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (vert : Fin n) (H : CollarPhase n → ℝ) (hH : ContDiff ℝ ∞ H)
    (φ : CollarPhase n → ℝ) (O : Set (CollarPhase n)) (hO : IsOpen O)
    (hφ : ∀ q ∈ O, φ q = 1) (hEq : ∀ q ∈ O, H q = collarMetricHamiltonian g ε vert q)
    (q : CollarPhase n) (hq : q ∈ O) :
    inner ℝ q.2.1 (collarHamiltonianField (collarPhaseJ n) H φ q).1 = 2 * H q := by
  have he : H =ᶠ[𝓝 q] collarMetricHamiltonian g ε vert := by
    filter_upwards [hO.mem_nhds hq] with z hz
    exact hEq z hz
  have hdiff : DifferentiableAt ℝ (collarMetricHamiltonian g ε vert) q :=
    (hH.differentiable (by simp) q).congr_of_eventuallyEq he.symm
  have hf := he.fderiv_eq (𝕜 := ℝ)
  rcases q with ⟨x, p, lam⟩
  simp only [collarHamiltonianField, hφ (x, p, lam) hq, one_smul]
  rw [collarPhaseJ_position_pairing, hf, hEq (x, p, lam) hq]
  exact collarMetricHamiltonian_euler g ε vert x p lam hdiff

end LocalCalderon.Thm21.Geom.Construct
