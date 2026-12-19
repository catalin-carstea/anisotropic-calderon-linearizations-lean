module

public import Proof.LocalCalderon.CollarD1FlowBase
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal
open LocalCalderon.Thm21

/-- A local characteristic chart, with the common open domain and global cut-off data. -/
theorem collarCharacteristic_exists {n : ℕ} (I : Interface n) (g : MetricField n)
    (hg : SmoothElliptic I.U g) (hg0 : g 0 = 1) (ε δ : ℝ) (vert : Fin n) :
    ∃ (H : CollarPhase n → ℝ) (φ : CollarPhase n → ℝ) (O : Set (CollarPhase n))
      (K : ℝ≥0) (hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ))
      (e : OpenPartialHomeomorph (E n × ℝ) (E n × ℝ)),
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      IsOpen O ∧ (0, axis vert, 0) ∈ O ∧
      ContDiffOn ℝ ∞ (collarMetricHamiltonian g ε vert) O ∧
      (∀ q ∈ O, H q = collarMetricHamiltonian g ε vert q) ∧ (∀ q ∈ O, φ q = 1) ∧
      (e : E n × ℝ → E n × ℝ) =
        collarCharacteristic g ε δ vert (collarHamiltonianField (collarPhaseJ n) H φ) hK ∧
      (0, 0) ∈ e.source ∧ (0, 0) ∈ e.target ∧ ContDiffAt ℝ ∞ e.symm (0, 0) := by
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
  have hφO : ∀ z ∈ O, φ z = 1 := fun z hz => φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  have hprops := collarHamiltonianField_properties (collarPhaseJ n) (collarPhaseJ_skew n)
    H hH φ φ.contDiff φ.hasCompactSupport
  obtain ⟨K, hK⟩ := hprops.2.1
  have hW := hprops.1
  have hH0 : ContDiffAt ℝ ∞ (collarMetricHamiltonian g ε vert)
      (collarSurface vert δ (0 : E n), collarConormal vert δ (0 : E n), 0) := by
    simpa [collarSurface, collarConormal, collarTangential, q₀] using hm.contDiffAt (hO₀.mem_nhds hq₀)
  have hp : 0 < collarMetricHamiltonian g ε vert
      (collarSurface vert δ (0 : E n), collarConormal vert δ (0 : E n), 0) := by
    have h := collarMetricHamiltonian_flat g hg0 ε vert (axis vert)
    have hn : ‖(axis vert : E n)‖ = 1 := by simp [axis]
    have hpos : 0 < collarMetricHamiltonian g ε vert (0, axis vert, 0) := by
      rw [h, hn]
      norm_num
    simpa [collarSurface, collarConormal, collarTangential] using hpos
  have hv := collarMetric_base_velocity g hg0 ε δ vert H hH φ O hO hq hEq (hφO q₀ hq)
  obtain ⟨e, he, hes, het, hi⟩ := collarCharacteristic_localInverse g ε δ vert _ hK hW hH0 hp hv.1 hv.2
  have hf0 : collarCharacteristic g ε δ vert (collarHamiltonianField (collarPhaseJ n) H φ) hK (0, 0) = (0, 0) := by
    simp [collarCharacteristic, collarInitialPhase_zero g hg0 ε δ vert, collarInitialTime,
      collarPhaseProjection]
  rw [hf0] at het hi
  exact ⟨H, φ, O, K, hK, e, hH, φ.contDiff, φ.hasCompactSupport, hO, hq, hm.mono hsub,
    hEq, hφO, he, hes, het, hi⟩

end LocalCalderon.Thm21.Geom.Construct
