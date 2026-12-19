module

public import Proof.LocalCalderon.CollarD1FlowInverse
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal
open LocalCalderon.Thm21

/-- At the flat base point the Hamiltonian is half the squared Euclidean norm. -/
theorem collarMetricHamiltonian_flat {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (hg : g 0 = 1) (ε : ℝ) (vert : Fin n) (p : E n) :
    collarMetricHamiltonian g ε vert (0, p, 0) = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  simp only [collarMetricHamiltonian, PiLp.zero_apply, mul_zero, Real.exp_zero, mul_one,
    zero_smul, hg, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs, pow_two]

/-- The normalized initial phase at the flat base point is the upward unit conormal. -/
theorem collarInitialPhase_zero {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (hg : g 0 = 1) (ε δ : ℝ) (vert : Fin n) :
    collarInitialPhase g ε δ vert (0, 0) = (0, axis vert, 0) := by
  have hh := collarMetricHamiltonian_flat g hg ε vert (axis vert)
  have hnorm : ‖(axis vert : E n)‖ = 1 := by simp [axis]
  simp [collarInitialPhase, collarSurface, collarConormal, collarTangential, hh, hnorm]

/-- The momentum derivative of the flat-base Hamiltonian is the Euclidean pairing. -/
theorem collarMetricHamiltonian_flat_deriv {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : g 0 = 1) (ε : ℝ) (vert : Fin n)
    (hH : DifferentiableAt ℝ (collarMetricHamiltonian g ε vert) (0, axis vert, 0)) (v : E n) :
    fderiv ℝ (collarMetricHamiltonian g ε vert) (0, axis vert, 0) (collarPhaseP n v) =
      inner ℝ (axis vert) v := by
  let p : E n := axis vert
  have hc := hH.hasFDerivAt.comp p (collarPhaseP n).hasFDerivAt
  have heq : (fun z : E n => collarMetricHamiltonian g ε vert ((collarPhaseP n) z)) =
      (fun z => (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    funext z
    simpa [collarPhaseP] using collarMetricHamiltonian_flat g hg ε vert z
  change HasFDerivAt (fun z : E n => collarMetricHamiltonian g ε vert ((collarPhaseP n) z)) _ p at hc
  rw [heq] at hc
  have hh := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (1 / 2 : ℝ)
  have h := congrArg (fun L : E n →L[ℝ] ℝ => L v) (hc.unique hh)
  simpa [p, smul_smul] using h

/-- The base characteristic velocity is the vertical unit vector. -/
theorem collarMetric_base_velocity {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (hg : g 0 = 1) (ε δ : ℝ) (vert : Fin n) (H : CollarPhase n → ℝ)
    (hH : ContDiff ℝ ∞ H) (φ : CollarPhase n → ℝ)
    (O : Set (CollarPhase n)) (hO : IsOpen O) (hbase : (0, axis vert, 0) ∈ O)
    (hEq : ∀ q ∈ O, H q = collarMetricHamiltonian g ε vert q) (hφ : φ (0, axis vert, 0) = 1) :
    let W := collarHamiltonianField (collarPhaseJ n) H φ
    (W (collarInitialPhase g ε δ vert (0, 0))).1 = axis vert ∧
      (W (collarInitialPhase g ε δ vert (0, 0))).2.2 = 0 := by
  let q : CollarPhase n := (0, axis vert, 0)
  have he : H =ᶠ[𝓝 q] collarMetricHamiltonian g ε vert := by
    filter_upwards [hO.mem_nhds hbase] with z hz
    exact hEq z hz
  have hd : DifferentiableAt ℝ (collarMetricHamiltonian g ε vert) q :=
    (hH.differentiable (by simp) q).congr_of_eventuallyEq he.symm
  have hf := he.fderiv_eq (𝕜 := ℝ)
  rw [collarInitialPhase_zero g hg ε δ vert]
  constructor
  · simp only [collarHamiltonianField, hφ, one_smul]
    apply ext_inner_right ℝ
    intro v
    calc
      inner ℝ (collarPhaseJ n (fderiv ℝ H q)).1 v =
          inner ℝ v (collarPhaseJ n (fderiv ℝ H q)).1 := real_inner_comm _ _
      _ = fderiv ℝ H q (collarPhaseP n v) := collarPhaseJ_position_pairing _ _
      _ = fderiv ℝ (collarMetricHamiltonian g ε vert) q (collarPhaseP n v) := by rw [hf]
      _ = inner ℝ (axis vert) v := collarMetricHamiltonian_flat_deriv g hg ε vert hd v
  · simp [collarHamiltonianField, collarPhaseJ_parameter]

/-- The pullback of a smooth positive metric gives an open phase-space domain on which
the Hamiltonian is smooth. -/
theorem collarMetric_smooth_domain {n : ℕ} (I : Interface n) (g : MetricField n)
    (hg : SmoothElliptic I.U g) (ε : ℝ) (vert : Fin n) :
    let O : Set (CollarPhase n) := {q | q.2.2 • q.1 ∈ I.U}
    IsOpen O ∧ (0, axis vert, 0) ∈ O ∧ ContDiffOn ℝ ∞ (collarMetricHamiltonian g ε vert) O := by
  let f : CollarPhase n → E n := fun q => q.2.2 • q.1
  let O : Set (CollarPhase n) := f ⁻¹' I.U
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hO : IsOpen O := I.U.isOpen.preimage hf.continuous
  have h0 : (0, axis vert, 0) ∈ O := by simpa [O, f] using I.zero_mem
  have hg' : ∀ i j, ContDiffOn ℝ ∞ (fun q : CollarPhase n => g (q.2.2 • q.1) i j) O := by
    intro i j
    exact (hg.1 i j).comp hf.contDiffOn (fun q hq => hq)
  have hdet : ∀ q ∈ O, (g (q.2.2 • q.1)).det ≠ 0 := fun q hq => (hg.2 _ hq).det_pos.ne'
  exact ⟨hO, h0, collarMetricHamiltonian_smooth g ε vert hg' hdet⟩

end LocalCalderon.Thm21.Geom.Construct
