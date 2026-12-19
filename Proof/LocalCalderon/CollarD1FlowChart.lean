module

public import Proof.LocalCalderon.CollarD1FlowMetric
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal

/-- Differential at time zero of the joint flow: initial variations pass through, while
time variations produce the vector field. -/
theorem collar_flow_fderiv_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (W : X → X) {K : ℝ≥0} (hK : LipschitzWith K W)
    (hW : ContDiff ℝ ∞ W) (x u : X) (s : ℝ) :
    fderiv ℝ (fun p : X × ℝ => ODE.globalSolution W hK p.1 p.2) (x, 0) (u, s) =
      u + s • W x := by
  let F : X × ℝ → X := fun p => ODE.globalSolution W hK p.1 p.2
  have hF : DifferentiableAt ℝ F (x, 0) :=
    (collar_cutoff_flow W hK hW).1.contDiffAt.differentiableAt (by simp)
  have hx : fderiv ℝ F (x, 0) (u, 0) = u := by
    have h := fderiv_slice_apply hF u
    simpa [F] using h.symm
  have ht : fderiv ℝ F (x, 0) (0, 1) = W x := by
    have h := hF.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_const 0 x).prodMk (hasDerivAt_id 0))
    have h' := ODE.hasDerivAt_globalSolution W hK x 0
    have heq : (fun t : ℝ => F (x, t)) = ODE.globalSolution W hK x := rfl
    change HasDerivAt (fun t : ℝ => F (x, t)) _ 0 at h
    rw [heq] at h
    simpa using h.unique h'
  have hs : (u, s) = (u, (0 : ℝ)) + s • ((0 : X), (1 : ℝ)) := by simp
  rw [hs, map_add, map_smul, hx, ht]

/-- Differential of a characteristic projection when its time coordinate vanishes. -/
theorem collar_characteristic_fderiv {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (W : X → X) {K : ℝ≥0} (hK : LipschitzWith K W) (hW : ContDiff ℝ ∞ W)
    (A : Z → X) (A' : Z →L[ℝ] X) (P : X →L[ℝ] Z) (T : Z →L[ℝ] ℝ)
    (z u : Z) (hA : HasFDerivAt A A' z) (hT : T z = 0) :
    fderiv ℝ (fun w => P (ODE.globalSolution W hK (A w) (T w))) z u =
      P (A' u + T u • W (A z)) := by
  let F : X × ℝ → X := fun p => ODE.globalSolution W hK p.1 p.2
  have hF : DifferentiableAt ℝ F (A z, 0) :=
    (collar_cutoff_flow W hK hW).1.contDiffAt.differentiableAt (by simp)
  have h1 : HasFDerivAt (fun w => F (A w, T w))
      ((fderiv ℝ F (A z, 0)).comp (A'.prod T)) z := by
    have hf : HasFDerivAt F (fderiv ℝ F (A z, 0)) (A z, T z) := by
      simpa [hT] using hF.hasFDerivAt
    exact hf.comp z (hA.prodMk T.hasFDerivAt)
  have h2 := P.hasFDerivAt.comp z h1
  have h3 := congrArg (fun L : Z →L[ℝ] Z => L u) h2.fderiv
  change fderiv ℝ (fun w => P (ODE.globalSolution W hK (A w) (T w))) z u =
    P (fderiv ℝ F (A z, 0) (A' u, T u)) at h3
  rw [h3, collar_flow_fderiv_zero W hK hW]

/-- Decomposition of a joint flow differential into initial-point and time variations. -/
theorem collar_flow_fderiv_split {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (W : X → X) {K : ℝ≥0} (hK : LipschitzWith K W)
    (hW : ContDiff ℝ ∞ W) (x u : X) (t s : ℝ) :
    fderiv ℝ (fun p : X × ℝ => ODE.globalSolution W hK p.1 p.2) (x, t) (u, s) =
      fderiv ℝ (fun p : X × ℝ => ODE.globalSolution W hK p.1 p.2) (x, t) (u, 0) +
        s • W (ODE.globalSolution W hK x t) := by
  let F : X × ℝ → X := fun p => ODE.globalSolution W hK p.1 p.2
  have hF : DifferentiableAt ℝ F (x, t) :=
    (collar_cutoff_flow W hK hW).1.contDiffAt.differentiableAt (by simp)
  have ht : fderiv ℝ F (x, t) (0, 1) = W (F (x, t)) := by
    have h := hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    change HasDerivAt (fun s : ℝ => F (x, s)) _ t at h
    exact h.unique (ODE.hasDerivAt_globalSolution W hK x t)
  have hs : (u, s) = (u, (0 : ℝ)) + s • ((0 : X), (1 : ℝ)) := by simp
  change fderiv ℝ F (x, t) (u, s) = _
  rw [hs, map_add, map_smul, ht]

/-- Differential of a characteristic projection at an arbitrary time. -/
theorem collar_characteristic_fderiv_general {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (W : X → X) {K : ℝ≥0} (hK : LipschitzWith K W) (hW : ContDiff ℝ ∞ W)
    (A : Z → X) (A' : Z →L[ℝ] X) (P : X →L[ℝ] Z) (T : Z →L[ℝ] ℝ)
    (z u : Z) (hA : HasFDerivAt A A' z) :
    fderiv ℝ (fun w => P (ODE.globalSolution W hK (A w) (T w))) z u =
      P (fderiv ℝ (fun q : X × ℝ => ODE.globalSolution W hK q.1 q.2)
        (A z, T z) (A' u, 0) + T u • W (ODE.globalSolution W hK (A z) (T z))) := by
  let F : X × ℝ → X := fun p => ODE.globalSolution W hK p.1 p.2
  have hF : DifferentiableAt ℝ F (A z, T z) :=
    (collar_cutoff_flow W hK hW).1.contDiffAt.differentiableAt (by simp)
  have h1 := hF.hasFDerivAt.comp z (hA.prodMk T.hasFDerivAt)
  have h2 := P.hasFDerivAt.comp z h1
  have h3 := congrArg (fun L : Z →L[ℝ] Z => L u) h2.fderiv
  change fderiv ℝ (fun w => P (ODE.globalSolution W hK (A w) (T w))) z u =
    P (fderiv ℝ F (A z, T z) (A' u, T u)) at h3
  rw [h3, collar_flow_fderiv_split W hK hW]

end LocalCalderon.Thm21.Geom.Construct
