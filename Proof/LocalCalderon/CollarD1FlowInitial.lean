module

public import Proof.LocalCalderon.CollarD1FlowChart
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open scoped ContDiff NNReal
open LocalCalderon.Thm21

/-- The component tangent to the coordinate hyperplane. -/
def collarTangential {n : ℕ} (vert : Fin n) (y : E n) : E n :=
  y - y vert • axis vert

/-- The quadratic supporting hypersurface used to initialize the characteristics. -/
def collarSurface {n : ℕ} (vert : Fin n) (δ : ℝ) (y : E n) : E n :=
  collarTangential vert y - (δ * ‖collarTangential vert y‖ ^ 2) • axis vert

/-- Its upward Euclidean conormal. -/
def collarConormal {n : ℕ} (vert : Fin n) (δ : ℝ) (y : E n) : E n :=
  axis vert + (2 * δ) • collarTangential vert y

/-- Normalized conormal initial data; it has Hamiltonian energy one half wherever the
unscaled conormal has positive energy. -/
def collarInitialPhase {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε δ : ℝ) (vert : Fin n) (a : E n × ℝ) : CollarPhase n :=
  let x := collarSurface vert δ a.1
  let p := collarConormal vert δ a.1
  let k := Real.sqrt (2 * collarMetricHamiltonian g ε vert (x, p, a.2))
  (x, k⁻¹ • p, a.2)

/-- Time is the input's vertical coordinate. -/
def collarInitialTime {n : ℕ} (vert : Fin n) : (E n × ℝ) →L[ℝ] ℝ :=
  (EuclideanSpace.proj vert).comp (ContinuousLinearMap.fst ℝ (E n) ℝ)

/-- Project an extended phase point onto position and dilation. -/
def collarPhaseProjection (n : ℕ) : CollarPhase n →L[ℝ] (E n × ℝ) :=
  (ContinuousLinearMap.fst ℝ (E n) (E n × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (E n) ℝ).comp
      (ContinuousLinearMap.snd ℝ (E n) (E n × ℝ)))

/-- The characteristic map whose local inverse supplies the eikonal coordinate. -/
def collarCharacteristic {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε δ : ℝ) (vert : Fin n) (W : CollarPhase n → CollarPhase n)
    {K : ℝ≥0} (hK : LipschitzWith K W) (a : E n × ℝ) : E n × ℝ :=
  collarPhaseProjection n (ODE.globalSolution W hK (collarInitialPhase g ε δ vert a)
    (collarInitialTime vert a))

theorem collarTangential_smooth {n : ℕ} (vert : Fin n) :
    ContDiff ℝ ∞ (collarTangential vert) := by
  unfold collarTangential
  fun_prop

theorem collarSurface_smooth {n : ℕ} (vert : Fin n) (δ : ℝ) :
    ContDiff ℝ ∞ (collarSurface vert δ) := by
  unfold collarSurface
  exact (collarTangential_smooth vert).sub
    ((contDiff_const.mul (ContDiff.norm_sq ℝ (collarTangential_smooth vert))).smul contDiff_const)

theorem collarConormal_smooth {n : ℕ} (vert : Fin n) (δ : ℝ) :
    ContDiff ℝ ∞ (collarConormal vert δ) := by
  unfold collarConormal
  exact contDiff_const.add ((collarTangential_smooth vert).const_smul (2 * δ))

/-- The metric Hamiltonian is quadratic in the momentum. -/
theorem collarMetricHamiltonian_smul {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (vert : Fin n) (x p : E n) (lam c : ℝ) :
    collarMetricHamiltonian g ε vert (x, c • p, lam) =
      c ^ 2 * collarMetricHamiltonian g ε vert (x, p, lam) := by
  have hs : (∑ i, ∑ j, (g (lam • x))⁻¹ i j * (c * p i) * (c * p j)) =
      c ^ 2 * ∑ i, ∑ j, (g (lam • x))⁻¹ i j * p i * p j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp only [collarMetricHamiltonian, PiLp.smul_apply, smul_eq_mul, hs]
  ring

/-- The initial normalized conormal has energy one half. -/
theorem collarInitialPhase_energy {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε δ : ℝ) (vert : Fin n) (a : E n × ℝ)
    (hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2)) :
    collarMetricHamiltonian g ε vert (collarInitialPhase g ε δ vert a) = 1 / 2 := by
  let H := collarMetricHamiltonian g ε vert
    (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2)
  have hh : 0 < 2 * H := by dsimp [H]; linarith
  have hs : Real.sqrt (2 * H) ^ 2 = 2 * H := Real.sq_sqrt (le_of_lt hh)
  have hn : Real.sqrt (2 * H) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hh)
  change collarMetricHamiltonian g ε vert
    (collarSurface vert δ a.1, (Real.sqrt (2 * H))⁻¹ • collarConormal vert δ a.1, a.2) = _
  rw [collarMetricHamiltonian_smul, inv_pow]
  change (Real.sqrt (2 * H) ^ 2)⁻¹ * H = 1 / 2
  rw [hs]
  have hH : H ≠ 0 := ne_of_gt (by dsimp [H]; exact hp)
  field_simp

/-- The normalized initial data are smooth wherever the initial energy is positive. -/
theorem collarInitialPhase_smoothAt {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε δ : ℝ) (vert : Fin n) (a : E n × ℝ)
    (hH : ContDiffAt ℝ ∞ (collarMetricHamiltonian g ε vert)
      (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2))
    (hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2)) :
    ContDiffAt ℝ ∞ (collarInitialPhase g ε δ vert) a := by
  have hx : ContDiffAt ℝ ∞ (fun q : E n × ℝ => collarSurface vert δ q.1) a :=
    (collarSurface_smooth vert δ).contDiffAt.comp a contDiffAt_fst
  have hp' : ContDiffAt ℝ ∞ (fun q : E n × ℝ => collarConormal vert δ q.1) a :=
    (collarConormal_smooth vert δ).contDiffAt.comp a contDiffAt_fst
  have hq : ContDiffAt ℝ ∞ (fun q : E n × ℝ =>
      (collarSurface vert δ q.1, collarConormal vert δ q.1, q.2)) a :=
    hx.prodMk (hp'.prodMk contDiffAt_snd)
  have henergy : ContDiffAt ℝ ∞ (fun q : E n × ℝ => 2 *
      collarMetricHamiltonian g ε vert (collarSurface vert δ q.1, collarConormal vert δ q.1, q.2)) a :=
    by
      have hcomp := hH.comp a hq
      exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E n × ℝ => (2 : ℝ)) a).mul hcomp
  have hpos : 0 < 2 * collarMetricHamiltonian g ε vert
      (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2) := by linarith
  have hroot := henergy.sqrt (ne_of_gt hpos)
  have hinv := hroot.inv (ne_of_gt (Real.sqrt_pos.mpr hpos))
  exact hx.prodMk ((hinv.smul hp').prodMk contDiffAt_snd)

/-- Smoothness of the characteristic map follows from smooth initial data and the flow. -/
theorem collarCharacteristic_smoothAt {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε δ : ℝ) (vert : Fin n) (W : CollarPhase n → CollarPhase n)
    {K : ℝ≥0} (hK : LipschitzWith K W) (hW : ContDiff ℝ ∞ W) (a : E n × ℝ)
    (hH : ContDiffAt ℝ ∞ (collarMetricHamiltonian g ε vert)
      (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2))
    (hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ a.1, collarConormal vert δ a.1, a.2)) :
    ContDiffAt ℝ ∞ (collarCharacteristic g ε δ vert W hK) a := by
  have hi := collarInitialPhase_smoothAt g ε δ vert a hH hp
  have ht : ContDiffAt ℝ ∞ (collarInitialTime vert) a := (collarInitialTime vert).contDiff.contDiffAt
  have hf := ((collar_cutoff_flow W hK hW).1.contDiffAt.comp a (hi.prodMk ht))
  exact (collarPhaseProjection n).contDiff.contDiffAt.comp a hf

/-- At time zero, the characteristic map parameterizes the initial surface. -/
theorem collarCharacteristic_on_surface {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε δ : ℝ) (vert : Fin n)
    (W : CollarPhase n → CollarPhase n) {K : ℝ≥0} (hK : LipschitzWith K W)
    (y : E n) (lam : ℝ) (hy : y vert = 0) :
    collarCharacteristic g ε δ vert W hK (y, lam) = (collarSurface vert δ y, lam) := by
  have ht : collarInitialTime vert (y, lam) = 0 := by simpa [collarInitialTime] using hy
  simp [collarCharacteristic, ht, collarPhaseProjection, collarInitialPhase]

end LocalCalderon.Thm21.Geom.Construct
