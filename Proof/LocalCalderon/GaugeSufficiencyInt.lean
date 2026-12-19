module

public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.Volume
public import Proof.LocalCalderon.Frames
public import Proof.LocalCalderon.WeakGreenData
public import Proof.LocalCalderon.WeakGreen
public import Proof.LocalCalderon.GaugeSufficiencyPoint
import Mathlib

/-! # Integrability of the Green integrand against smooth test functions -/

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Bundle Set MeasureTheory Matrix
open scoped ContDiff Manifold Topology

section Int

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

theorem gauge_coeff_inv_continuousOn (g : Metric (m + 1) M) (p : M) (i j : Fin (m + 1)) :
    ContinuousOn (fun y => (coeff g p y)⁻¹ i j) (extChartAt (𝓡∂ (m + 1)) p).target := by
  have hF : ContinuousOn (fun y => coeff g p y) (extChartAt (𝓡∂ (m + 1)) p).target :=
    continuousOn_pi.2 fun a => continuousOn_pi.2 fun b => (coeff_contDiffOn g p a b).continuousOn
  have hI : ContinuousOn (fun y => (coeff g p y)⁻¹) (extChartAt (𝓡∂ (m + 1)) p).target := by
    intro y hy
    have hdet : (coeff g p y).det ≠ 0 := (coeff_det_pos g p hy).ne'
    have h1 : ContinuousAt Ring.inverse (coeff g p y).det := by
      simp only [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    exact ((continuousAt_matrix_inv _ h1).comp_continuousWithinAt (hF y hy))
  exact (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hI)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem localL2_gI (g : Metric (m + 1) M) {A : Form (m + 1) M} (hA : SmoothForm A)
    {q u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ} (hu : H2Trace u Du h)
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q)
    {v : M → ℂ} (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ v) (p : M) :
    LocalL2 (extChartAt (𝓡∂ (m + 1)) p).target
      (fun y => gI g A q u Du v ((extChartAt (𝓡∂ (m + 1)) p).symm y)) := by
  set e := extChartAt (𝓡∂ (m + 1)) p with he
  have hAc : ∀ a, ContinuousOn (fun y => A (e.symm y) (frame p y a)) e.target :=
    fun a => (hA p a).continuousOn
  have hu0 : LocalL2 e.target (fun y => u (e.symm y)) := (hu p).1
  have hD : ∀ a, LocalL2 e.target (fun y => Du (e.symm y) (frame p y a)) :=
    fun a => ((hu p).2.1 a).1.1
  have hvc : ContinuousOn (fun y => v (e.symm y)) e.target :=
    (contDiffOn_comp_symm hv p).continuousOn
  have hqc : ContinuousOn (fun y => q (e.symm y)) e.target :=
    (contDiffOn_comp_symm hq p).continuousOn
  -- the first factor in chart frames
  have hα : ∀ a, LocalL2 e.target (fun y => Du (e.symm y) (frame p y a) +
      Complex.I * A (e.symm y) (frame p y a) * u (e.symm y)) := by
    intro a
    refine (hD a).add ?_
    have := LocalL2.smul_continuousOn (c := fun y => Complex.I * A (e.symm y) (frame p y a))
      (continuousOn_const.mul (hAc a)) hu0
    exact this
  have hβ : ∀ b, ContinuousOn (fun y => dhk v p b y -
      Complex.I * A (e.symm y) (frame p y b) * v (e.symm y)) e.target :=
    fun b => (continuousOn_dhk hv p b).sub ((continuousOn_const.mul (hAc b)).mul hvc)
  have hmain : LocalL2 e.target (fun y => ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
      ((((coeff g p y)⁻¹ a b : ℝ) : ℂ) * (dhk v p b y -
        Complex.I * A (e.symm y) (frame p y b) * v (e.symm y))) •
      (Du (e.symm y) (frame p y a) + Complex.I * A (e.symm y) (frame p y a) * u (e.symm y))) := by
    refine LocalL2.sum _ fun a _ => ?_
    refine LocalL2.sum _ fun b _ => ?_
    exact LocalL2.smul_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (gauge_coeff_inv_continuousOn g p a b)).mul (hβ b))
      (hα a)
  have hq3 : LocalL2 e.target (fun y => (q (e.symm y) * v (e.symm y)) • u (e.symm y)) :=
    LocalL2.smul_continuousOn (hqc.mul hvc) hu0
  refine (hmain.add hq3).congr fun y hy => ?_
  let dvy : TangentSpace (𝓡∂ (m + 1)) (e.symm y) →L[ℝ] ℂ :=
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v (e.symm y)
  have key := gram_contraction_eq_coeff g p hy
    (Du (e.symm y) + (Complex.I * u (e.symm y)) • A (e.symm y))
    (dvy - (Complex.I * v (e.symm y)) • A (e.symm y))
  unfold gI
  have e1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (((gram g (e.symm y))⁻¹ i j : ℝ) : ℂ) *
        (Du (e.symm y) (basisAt (e.symm y) i) + Complex.I * A (e.symm y) (basisAt (e.symm y) i) *
          u (e.symm y)) *
        ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v (e.symm y) (basisAt (e.symm y) j)) -
          Complex.I * A (e.symm y) (basisAt (e.symm y) j) * v (e.symm y))) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((coeff g p y)⁻¹ i j : ℝ) : ℂ) *
        (Du (e.symm y) + (Complex.I * u (e.symm y)) • A (e.symm y)) (frame p y i) *
        (dvy - (Complex.I * v (e.symm y)) •
          A (e.symm y)) (frame p y j) := by
    rw [← key]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show _ = _ * (Du (e.symm y) (basisAt _ i) + Complex.I * u (e.symm y) * A (e.symm y) (basisAt _ i)) *
      ((show ℂ from mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) v (e.symm y) (basisAt _ j)) -
        Complex.I * v (e.symm y) * A (e.symm y) (basisAt _ j))
    ring
  rw [e1]
  have e2 : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
      ((((coeff g p y)⁻¹ a b : ℝ) : ℂ) * (dhk v p b y -
        Complex.I * A (e.symm y) (frame p y b) * v (e.symm y))) •
      (Du (e.symm y) (frame p y a) + Complex.I * A (e.symm y) (frame p y a) * u (e.symm y))) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (((coeff g p y)⁻¹ i j : ℝ) : ℂ) *
        (Du (e.symm y) + (Complex.I * u (e.symm y)) • A (e.symm y)) (frame p y i) *
        (dvy - (Complex.I * v (e.symm y)) •
          A (e.symm y)) (frame p y j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    show _ = _ * (Du (e.symm y) (frame p y i) + Complex.I * u (e.symm y) * A (e.symm y) (frame p y i)) *
      (dhk v p j y - Complex.I * v (e.symm y) * A (e.symm y) (frame p y j))
    simp only [smul_eq_mul]
    ring
  rw [e2]
  simp only [smul_eq_mul]
  ring

theorem integrable_gI (g : Metric (m + 1) M) {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A)
    {q u : M → ℂ} {Du : Form (m + 1) M} {h : M → ℂ} (hu : H2Trace u Du h)
    (hq : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ q)
    {v : M → ℂ} (hv : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℂ) ∞ v) :
    Integrable (gI g A q u Du v) μ := by
  haveI := hμ.isFiniteMeasure
  exact (hμ.memLp_two_of_localL2 (localL2_gI g hA hu hq hv)).integrable (by norm_num)

/-- If `E` is integrable with integral zero, then `∫ (F - E) = ∫ F`. -/
theorem integral_sub_of_integral_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F E : α → ℂ} (hE : Integrable E ν) (h0 : ∫ x, E x ∂ν = 0) :
    ∫ x, (F x - E x) ∂ν = ∫ x, F x ∂ν := by
  by_cases hF : Integrable F ν
  · rw [integral_sub hF hE, h0, sub_zero]
  · have hF' : ¬ Integrable (fun x => F x - E x) ν := fun h => hF (by
      have := h.add hE
      exact this.congr (Filter.Eventually.of_forall fun x => by simp))
    rw [integral_undef hF', integral_undef hF]

end Int
end LocalCalderon
