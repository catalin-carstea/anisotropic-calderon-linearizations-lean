module

public import Proof.LocalCalderon.CollarD1FlowPhase
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff BigOperators NNReal
open LocalCalderon.Thm21

/-- Energy of the covector for an inverse metric, with the conformal weight. -/
def collarMetricHamiltonian {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (vert : Fin n) (q : CollarPhase n) : ℝ :=
  (1 / 2) * Real.exp (2 * ε * q.1 vert) *
    ∑ i, ∑ j, (g (q.2.2 • q.1))⁻¹ i j * q.2.1 i * q.2.1 j

/-- Smoothness of the metric Hamiltonian on a phase-space set on which the pulled-back
metric is smooth and invertible. -/
theorem collarMetricHamiltonian_smooth {n : ℕ} (g : E n → Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (vert : Fin n) {O : Set (CollarPhase n)}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q : CollarPhase n => g (q.2.2 • q.1) i j) O)
    (hdet : ∀ q ∈ O, (g (q.2.2 • q.1)).det ≠ 0) :
    ContDiffOn ℝ ∞ (collarMetricHamiltonian g ε vert) O := by
  have hcoord (i : Fin n) : ContDiffOn ℝ ∞ (fun q : CollarPhase n => q.1 i) O := by
    fun_prop
  have hp (i : Fin n) : ContDiffOn ℝ ∞ (fun q : CollarPhase n => q.2.1 i) O := by
    fun_prop
  have hw : ContDiffOn ℝ ∞ (fun q : CollarPhase n => (1 / 2 : ℝ) * Real.exp ((2 * ε) * q.1 vert)) O :=
    contDiffOn_const.mul ((contDiffOn_const.mul (hcoord vert)).exp)
  unfold collarMetricHamiltonian
  apply hw.mul
  apply ContDiffOn.sum
  intro i hi
  apply ContDiffOn.sum
  intro j hj
  exact ((contDiffOn_inv_entry hg hdet i j).mul (hp i)).mul (hp j)

/-- Near an invertible metric, the canonical Hamiltonian field has a globally smooth,
globally Lipschitz extension. -/
theorem collarMetricHamiltonian_localFlow {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (vert : Fin n)
    {O : Set (CollarPhase n)} (hO : IsOpen O)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q : CollarPhase n => g (q.2.2 • q.1) i j) O)
    (hdet : ∀ q ∈ O, (g (q.2.2 • q.1)).det ≠ 0) {q₀ : CollarPhase n} (hq₀ : q₀ ∈ O) :
    ∃ W : CollarPhase n → CollarPhase n, ∃ K : ℝ≥0,
      ContDiff ℝ ∞ W ∧ ∃ hk : LipschitzWith K W,
      W =ᶠ[𝓝 q₀] (fun q => collarPhaseJ n (fderiv ℝ (collarMetricHamiltonian g ε vert) q)) ∧
      (∀ q t, HasDerivAt (ODE.globalSolution W hk q)
        (W (ODE.globalSolution W hk q t)) t) := by
  obtain ⟨H, hH, heq⟩ := exists_contDiff_eventuallyEq hO
    (collarMetricHamiltonian_smooth g ε vert hg hdet) hq₀
  have hv : ContDiff ℝ ∞ (fun q => collarPhaseJ n (fderiv ℝ H q)) := by
    exact (collarPhaseJ n).contDiff.comp (hH.fderiv_right (m := ∞) (by simp))
  obtain ⟨W, hw, _, ⟨K, hk⟩, hW⟩ := collar_cutoff_field
    (fun q => collarPhaseJ n (fderiv ℝ H q)) isOpen_univ hv.contDiffOn (mem_univ q₀)
  refine ⟨W, K, hw, hk, ?_, ODE.hasDerivAt_globalSolution W hk⟩
  filter_upwards [hW, heq.fderiv (𝕜 := ℝ)] with q h1 h2
  rw [h1, h2]

end LocalCalderon.Thm21.Geom.Construct
