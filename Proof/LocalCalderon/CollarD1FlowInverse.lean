module

public import Proof.LocalCalderon.CollarD1FlowInitialEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal
open LocalCalderon.Thm21

/-- At the origin, the supporting surface has tangential projection as its derivative. -/
theorem collarSurface_fderiv_zero {n : ℕ} (vert : Fin n) (δ : ℝ) (u : E n) :
    fderiv ℝ (collarSurface vert δ) 0 u = collarTangential vert u := by
  rw [collarSurface_fderiv]
  simp [collarTangential]

/-- If the base velocity is the vertical unit vector, the characteristic map has identity
as its derivative at the base point. -/
theorem collarCharacteristic_fderiv_zero {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (W : CollarPhase n → CollarPhase n) {K : ℝ≥0} (hK : LipschitzWith K W)
    (hW : ContDiff ℝ ∞ W)
    (hi : DifferentiableAt ℝ (collarInitialPhase g ε δ vert) (0, 0))
    (hwx : (W (collarInitialPhase g ε δ vert (0, 0))).1 = axis vert)
    (hwlam : (W (collarInitialPhase g ε δ vert (0, 0))).2.2 = 0) :
    fderiv ℝ (collarCharacteristic g ε δ vert W hK) (0, 0) = ContinuousLinearMap.id ℝ _ := by
  let A := collarInitialPhase g ε δ vert
  let A' := fderiv ℝ A (0, 0)
  let P := collarPhaseProjection n
  let T := collarInitialTime vert
  have hT : T (0, 0) = 0 := by simp [T, collarInitialTime]
  apply ContinuousLinearMap.ext
  intro u
  have hd := collar_characteristic_fderiv W hK hW A A' P T (0, 0) u hi.hasFDerivAt hT
  change fderiv ℝ (fun w => P (ODE.globalSolution W hK (A w) (T w))) (0, 0) u = u
  rw [hd]
  have hc := collarInitialPhase_fderiv_components g ε δ vert (0, 0) u hi
  apply Prod.ext
  · change (A' u).1 + (T u) • (W (A (0, 0))).1 = u.1
    rw [hc.1, collarSurface_fderiv_zero, hwx]
    simp [T, collarInitialTime, collarTangential]
  · change (A' u).2.2 + (T u) * (W (A (0, 0))).2.2 = u.2
    rw [hc.2, hwlam]
    simp

/-- The identity derivative gives a local inverse to the characteristic map. -/
theorem collarCharacteristic_localInverse {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (W : CollarPhase n → CollarPhase n) {K : ℝ≥0} (hK : LipschitzWith K W)
    (hW : ContDiff ℝ ∞ W)
    (hH : ContDiffAt ℝ ∞ (collarMetricHamiltonian g ε vert)
      (collarSurface vert δ (0 : E n), collarConormal vert δ (0 : E n), 0))
    (hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ (0 : E n), collarConormal vert δ (0 : E n), 0))
    (hwx : (W (collarInitialPhase g ε δ vert (0, 0))).1 = axis vert)
    (hwlam : (W (collarInitialPhase g ε δ vert (0, 0))).2.2 = 0) :
    ∃ e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ),
      (e : E n × ℝ → E n × ℝ) = collarCharacteristic g ε δ vert W hK ∧
      (0, 0) ∈ e.source ∧
      collarCharacteristic g ε δ vert W hK (0, 0) ∈ e.target ∧
      ContDiffAt ℝ ∞ e.symm (collarCharacteristic g ε δ vert W hK (0, 0)) := by
  let f := collarCharacteristic g ε δ vert W hK
  have hi := collarInitialPhase_smoothAt g ε δ vert (0, 0) hH hp
  have hf : ContDiffAt ℝ ∞ f (0, 0) :=
    collarCharacteristic_smoothAt g ε δ vert W hK hW (0, 0) hH hp
  have hd := collarCharacteristic_fderiv_zero g ε δ vert W hK hW
    (hi.differentiableAt (by simp)) hwx hwlam
  have hder : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ (E n × ℝ)) :
      (E n × ℝ) →L[ℝ] (E n × ℝ)) (0, 0) := by
    have hh := (hf.differentiableAt (by simp)).hasFDerivAt
    rw [hd] at hh
    have hid : ((ContinuousLinearEquiv.refl ℝ (E n × ℝ)) : (E n × ℝ) →L[ℝ] (E n × ℝ)) =
        ContinuousLinearMap.id ℝ (E n × ℝ) := by ext x <;> rfl
    rw [hid]
    exact hh
  let e := hf.toOpenPartialHomeomorph f hder (by simp)
  refine ⟨e, rfl, hf.mem_toOpenPartialHomeomorph_source hder (by simp),
    hf.image_mem_toOpenPartialHomeomorph_target hder (by simp), ?_⟩
  exact hf.to_localInverse hder (by simp)

end LocalCalderon.Thm21.Geom.Construct
