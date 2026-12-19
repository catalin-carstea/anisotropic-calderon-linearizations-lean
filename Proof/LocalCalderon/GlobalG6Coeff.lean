module

public import Proof.LocalCalderon.Geometry
public import Proof.LocalCalderon.RellichChart
public import Proof.LocalCalderon.TransportGhost
public import TauCeti.Analysis.PDE.Ellipticity.PosDef
public import TauCeti.Analysis.PDE.Ellipticity.BilinearForm
import Mathlib

/-! Coefficient bounds near a point of the closed half-space: uniform ellipticity and a
Lipschitz bound for the bilinear forms of a smooth positive-definite matrix field. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G6
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal NNReal

variable {n : ℕ} [NeZero n]

theorem hs_eq_range_J : hs n = range (𝓡∂ n) := by
  ext y; exact mem_range_iff.symm

theorem convex_hs : Convex ℝ (hs n) := by
  intro x hx y hy a b ha hb _
  simp only [hs, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  positivity

/-- The closed half-ball `closedBall y₀ R ∩ hs n` (with `y₀ ∈ hs n`) has interior points. -/
theorem nonempty_interior_closedBall_inter_hs {y₀ : E n} (hy₀ : y₀ ∈ hs n) {R : ℝ} (hR : 0 < R) :
    (interior (closedBall y₀ R ∩ hs n)).Nonempty := by
  refine ⟨y₀ + (R / 2) • axis 0, ?_⟩
  have hsub : ball y₀ R ∩ {y : E n | 0 < y 0} ⊆ closedBall y₀ R ∩ hs n :=
    inter_subset_inter ball_subset_closedBall fun y (hy : 0 < y 0) => show 0 ≤ y 0 from hy.le
  have ho : IsOpen (ball y₀ R ∩ {y : E n | 0 < y 0}) := isOpen_ball.inter isOpen_pos
  refine interior_mono hsub ?_
  rw [ho.interior_eq]
  have h0 : (axis (0 : Fin n)) 0 = 1 := by simp [axis]
  have hn : ‖(axis (0 : Fin n))‖ = 1 := by simp [axis]
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  · simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, mul_one]
    have : 0 ≤ y₀ 0 := hy₀
    linarith

theorem uniqueDiffOn_closedBall_inter_hs {y₀ : E n} (hy₀ : y₀ ∈ hs n) {R : ℝ} (hR : 0 < R) :
    UniqueDiffOn ℝ (closedBall y₀ R ∩ hs n) :=
  uniqueDiffOn_convex ((convex_closedBall _ _).inter convex_hs)
    (nonempty_interior_closedBall_inter_hs hy₀ hR)

/-- A `C¹` map on a compact convex set with unique differentials is Lipschitz there. -/
theorem exists_lipschitzOnWith_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set (E n)} {f : E n → F} (hf : ContDiffOn ℝ 1 f K)
    (hK : IsCompact K) (hc : Convex ℝ K) (hu : UniqueDiffOn ℝ K) :
    ∃ C : ℝ≥0, LipschitzOnWith C f K := by
  have hcont : ContinuousOn (fderivWithin ℝ f K) K := hf.continuousOn_fderivWithin hu le_rfl
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨C.toNNReal, ?_⟩
  refine hc.lipschitzOnWith_of_nnNorm_fderivWithin_le (hf.differentiableOn one_ne_zero) ?_
  intro x hx
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
  exact (hC x hx).trans (le_max_left _ _)

open TauCeti.PDE in
/-- **Coefficient bounds.** A positive-definite matrix field whose entries are `C¹` on a compact
convex set with unique differentials is uniformly elliptic and has Lipschitz bilinear forms. -/
theorem exists_elliptic_lipschitz {K : Set (E n)} (hK : IsCompact K) (hc : Convex ℝ K)
    (hu : UniqueDiffOn ℝ K) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => a y i j) K) (hpos : ∀ y ∈ K, (a y).PosDef) :
    ∃ lam Lam : ℝ, ∃ C : ℝ≥0, UniformlyEllipticOn K a lam Lam ∧
      LipschitzOnWith C (fun y => matrixBilinearForm (a y)) K := by
  have hcont : ContinuousOn a K :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (ha i j).continuousOn
  obtain ⟨lam, Lam, hE⟩ := exists_uniformlyEllipticOn_of_isCompact_of_posDef hK hcont hpos
  choose C hC using fun i j => exists_lipschitzOnWith_of_contDiffOn (ha i j) hK hc hu
  refine ⟨lam, Lam, ∑ i, ∑ j, C i j, hE, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm, ← matrixBilinearForm_sub]
  refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have := (hC i j).dist_le_mul x hx y hy
  rw [Real.dist_eq] at this
  simpa only [Matrix.sub_apply] using this

end LocalCalderon.G6
