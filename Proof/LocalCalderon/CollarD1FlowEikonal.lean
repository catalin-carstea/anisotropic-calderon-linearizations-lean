module

public import Proof.LocalCalderon.CollarD1CoreExLocal
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal
open LocalCalderon.Thm21

/-- The pulled-back momentum equals the differential of the time coordinate in every
spatial direction of the characteristic chart. -/
theorem collarCharacteristic_momentum_pairing {n : ℕ}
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
      (collarInitialPhase g ε δ vert a) t ∈ O)
    (ht : collarInitialTime vert a ∈ S) :
    let W := collarHamiltonianField (collarPhaseJ n) H φ
    let F : CollarPhase n × ℝ → CollarPhase n := fun z => ODE.globalSolution W hK z.1 z.2
    let q := collarInitialPhase g ε δ vert a
    let t := collarInitialTime vert a
    inner ℝ (F (q, t)).2.1
      (fderiv ℝ (collarCharacteristic g ε δ vert W hK) a (u, 0)).1 = u vert := by
  let W := collarHamiltonianField (collarPhaseJ n) H φ
  let F : CollarPhase n × ℝ → CollarPhase n := fun z => ODE.globalSolution W hK z.1 z.2
  let A := collarInitialPhase g ε δ vert
  let q := A a
  let t := collarInitialTime vert a
  let v := fderiv ℝ A a (u, 0)
  have hm := hM.contDiffAt (hO.mem_nhds hraw)
  have hi := collarInitialPhase_smoothAt g ε δ vert a hm hp
  have hW : ContDiff ℝ ∞ W := (collarHamiltonianField_properties _ (collarPhaseJ_skew n)
    H hH φ hφ hc).1
  have hpair := collarInitialPhase_conormal_propagates g ε δ vert H hH φ hφ hc hK O hO hM
    hEq hφO a u hraw hinit hp S hS hSc hzero hpath t ht
  have henergy : H (F (q, t)) = 1 / 2 := by
    rw [collarHamiltonianFlow_energy _ (collarPhaseJ_skew n) H hH φ hφ hc hK q t, hEq q hinit]
    exact collarInitialPhase_energy g ε δ vert a hp
  have heuler := collarMetric_action_euler g ε vert H hH φ O hO hφO hEq (F (q, t)) (hpath t ht)
  have hw : inner ℝ (F (q, t)).2.1 (W (F (q, t))).1 = 1 := by
    rw [henergy] at heuler
    linarith
  have hd := collar_characteristic_fderiv_general W hK hW A (fderiv ℝ A a)
    (collarPhaseProjection n) (collarInitialTime vert) a (u, 0) (hi.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (collarCharacteristic g ε δ vert W hK) a (u, 0) = _ at hd
  change inner ℝ (F (q, t)).2.1 (fderiv ℝ (collarCharacteristic g ε δ vert W hK) a (u, 0)).1 = u vert
  rw [hd]
  change inner ℝ (F (q, t)).2.1
      ((fderiv ℝ F (q, t) (v, 0)).1 + (u vert) • (W (F (q, t))).1) = u vert
  rw [inner_add_right, real_inner_smul_right, hpair, hw]
  simp

/-- The dilation coordinate of the characteristic chart is unchanged. -/
theorem collarCharacteristic_parameter {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (H : CollarPhase n → ℝ) (φ : CollarPhase n → ℝ) {K : ℝ≥0}
    (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)) (a : E n × ℝ) :
    (collarCharacteristic g ε δ vert (collarHamiltonianField (collarPhaseJ n) H φ) hK a).2 = a.2 := by
  change (ODE.globalSolution (collarHamiltonianField (collarPhaseJ n) H φ) hK
    (collarInitialPhase g ε δ vert a) (collarInitialTime vert a)).2.2 = a.2
  rw [collarPhaseFlow_parameter]
  rfl

/-- Inverse-function transfer of the momentum pairing to the differential of inverse time. -/
theorem collar_inverse_momentum {n : ℕ} (vert : Fin n)
    (F G : E n × ℝ → E n × ℝ) (b : E n × ℝ) (p : E n)
    (hF : DifferentiableAt ℝ F (G b)) (hG : DifferentiableAt ℝ G b)
    (hright : (fun z => F (G z)) =ᶠ[𝓝 b] id)
    (hparam : (fun z => (G z).2) =ᶠ[𝓝 b] fun z => z.2)
    (hpair : ∀ u : E n, inner ℝ p (fderiv ℝ F (G b) (u, 0)).1 = u vert) (v : E n) :
    fderiv ℝ (fun z => (G z).1 vert) b (v, 0) = inner ℝ p v := by
  let D := fderiv ℝ G b
  let L := fderiv ℝ F (G b)
  have hcomp := hF.hasFDerivAt.comp b hG.hasFDerivAt
  have hid := hright.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (F ∘ G) b = fderiv ℝ id b at hid
  rw [hcomp.fderiv, fderiv_id] at hid
  have hinv : L (D (v, 0)) = (v, 0) := by
    have := congrArg (fun T : (E n × ℝ) →L[ℝ] (E n × ℝ) => T (v, 0)) hid
    exact this
  let S : (E n × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (E n) ℝ
  have hs := S.hasFDerivAt.comp b hG.hasFDerivAt
  have hsd := hparam.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (S ∘ G) b = fderiv ℝ S b at hsd
  rw [hs.fderiv, S.hasFDerivAt.fderiv] at hsd
  have hz : (D (v, 0)).2 = 0 := by
    have hh := congrArg (fun T : (E n × ℝ) →L[ℝ] ℝ => T (v, 0)) hsd
    exact hh
  have hD : D (v, 0) = ((D (v, 0)).1, 0) := by
    exact Prod.ext rfl hz
  have hh := hpair ((D (v, 0)).1)
  rw [← hD, hinv] at hh
  let V : (E n × ℝ) →L[ℝ] ℝ := (EuclideanSpace.proj vert).comp
    (ContinuousLinearMap.fst ℝ (E n) ℝ)
  have hψ := V.hasFDerivAt.comp b hG.hasFDerivAt
  have hψ' := congrArg (fun T : (E n × ℝ) →L[ℝ] ℝ => T (v, 0)) hψ.fderiv
  change fderiv ℝ (fun z => (G z).1 vert) b (v, 0) = (D (v, 0)).1 vert at hψ'
  exact hψ'.trans hh.symm

/-- Inverse time vanishes on the initial surface inside the source chart. -/
theorem collar_inverse_time_on_surface {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (W : CollarPhase n → CollarPhase n) {K : ℝ≥0} (hK : LipschitzWith K W)
    (e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ))
    (he : (e : E n × ℝ → E n × ℝ) = collarCharacteristic g ε δ vert W hK)
    (y : E n) (lam : ℝ) (hy : y vert = 0) (hys : (y, lam) ∈ e.source) :
    (e.symm (collarSurface vert δ y, lam)).1 vert = 0 := by
  have h := e.left_inv hys
  rw [he, collarCharacteristic_on_surface g ε δ vert W hK y lam hy] at h
  rw [h]
  exact hy

end LocalCalderon.Thm21.Geom.Construct
