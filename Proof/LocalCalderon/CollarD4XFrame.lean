module

public import Proof.LocalCalderon.CollarD4XExp
import Proof.LocalCalderon.PropGermWeights
import Proof.LocalCalderon.CollarBGUMetric
import Proof.LocalCalderon.CollarD1Rays
import TauCeti.Analysis.ODE.DysonSeries
import Mathlib

/-! # D4: geodesics and parallel frames pulled back along the affine rescaling -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.D4X
open LocalCalderon.Thm21 Set Filter Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- `W ↦ Γ(x)(V, W)` as a continuous linear map. -/
def chrL (g : MetricField n) (x V : E n) : E n →L[ℝ] E n :=
  ∑ m, ∑ i, ∑ j, (christoffel g x m i j * V i) •
    ((EuclideanSpace.proj j : E n →L[ℝ] ℝ).smulRight (axis m : E n))

theorem chrL_apply (g : MetricField n) (x V W : E n) : chrL g x V W = chr g x V W := by
  simp [chrL, chr, Finset.sum_smul, smul_smul]

theorem chr_smul_right (g : MetricField n) (x V W : E n) (T : ℝ) :
    chr g x V (T • W) = T • chr g x V W := by
  rw [← chrL_apply, ← chrL_apply, map_smul]

theorem chr_rescale {h k : MetricField n} {y : E n} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : IsRescale h k y a b) {x : E n}
    (hk : ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff y b x)) (V W : E n) :
    chr h x (b⁻¹ • V) W = chr k (aff y b x) V W := by
  unfold chr
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [christoffel_rescale ha hr hk m i j]
  simp only [PiLp.smul_apply, smul_eq_mul]
  field_simp

theorem aff_back (y : E n) {b : ℝ} (hb : b ≠ 0) (ξ : E n) : aff y b (y + b⁻¹ • ξ) = ξ := by
  simp [aff, smul_smul, hb]

theorem deriv_back (y : E n) (b : ℝ) (c : ℝ → E n) :
    deriv (fun t => y + b⁻¹ • c t) = fun t => b⁻¹ • deriv c t := by
  funext t
  rw [deriv_const_add, deriv_fun_const_smul_field]

/-- Pull a `k`-geodesic in the unit ball back to an `h`-geodesic, with its length and with
`h`-parallel fields of any final value. -/
theorem frame_of_rescale {h k : MetricField n} {y : E n} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : IsRescale h k y a b) (hk : SmoothElliptic (Metric.ball (0 : E n) 1) k)
    {c : ℝ → E n} (hc : IsGeod k c) (hcb : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Metric.ball (0 : E n) 1) :
    IsGeod h (fun t => y + b⁻¹ • c t) ∧
      curveLen h (fun t => y + b⁻¹ • c t) = (a * b)⁻¹ * curveLen k c ∧
      ∀ U : E n, ∃ Z : ℝ → E n, IsPar h (fun t => y + b⁻¹ • c t) Z ∧ Z 1 = U := by
  set ch : ℝ → E n := fun t => y + b⁻¹ • c t with hch
  have hdch : deriv ch = fun t => b⁻¹ • deriv c t := deriv_back y b c
  have haff : ∀ t, aff y b (ch t) = c t := fun t => aff_back y hb.ne' (c t)
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i l, DifferentiableAt ℝ (fun ξ => k ξ i l) (aff y b (ch t)) := by
    intro t ht i l
    rw [haff]
    exact ((hk.1 i l).contDiffAt (isOpen_ball.mem_nhds (hcb t ht))).differentiableAt (by simp)
  have hchr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ V W, chr h (ch t) (b⁻¹ • V) W = chr k (c t) V W := by
    intro t ht V W
    rw [chr_rescale ha.ne' hb.ne' hr (hdiff t ht), haff]
  refine ⟨fun t ht => ⟨contDiffAt_const.add ((hc t ht).1.const_smul b⁻¹), ?_⟩, ?_, ?_⟩
  · have hdd : deriv (deriv ch) t = b⁻¹ • deriv (deriv c) t := by
      rw [hdch, deriv_fun_const_smul_field]
    rw [hdd, hdch, hchr t ht, chr_smul_right, ← smul_add, (hc t ht).2, smul_zero]
  · unfold curveLen
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hdch, gNorm]
    have h1 : gIn h (ch t) (b⁻¹ • deriv c t) (b⁻¹ • deriv c t) =
        (a ^ 2)⁻¹ * gIn k (c t) (b⁻¹ • deriv c t) (b⁻¹ • deriv c t) := by
      unfold gIn; rw [gInner_rescale hr, haff]
    rw [h1, Construct.gIn_smul_smul,
      show (a ^ 2)⁻¹ * ((b⁻¹) ^ 2 * gIn k (c t) (deriv c t) (deriv c t)) =
        ((a * b)⁻¹) ^ 2 * gIn k (c t) (deriv c t) (deriv c t) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  · intro U
    let pr : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
    have hpr : Continuous pr := continuous_subtypeVal.comp continuous_projIcc
    have hprm : ∀ t, pr t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
    have hpr_eq : ∀ t ∈ Icc (0 : ℝ) 1, pr t = t := fun t ht => by
      simp [pr, projIcc_of_mem _ ht]
    let A : ℝ → E n →L[ℝ] E n := fun t => -chrL k (c (pr t)) (deriv c (pr t))
    have hcont : ∀ W : E n, ContinuousOn (fun t => chr k (c t) (deriv c t) W) (Icc 0 1) := by
      intro W t ht
      refine ContinuousAt.continuousWithinAt ?_
      have hΓ : ∀ m i j, ContinuousAt (fun t => christoffel k (c t) m i j) t := fun m i j =>
        (PG.continuousAt_christoffel isOpen_ball hk (hcb t ht) m i j).comp
          (hc t ht).1.continuousAt
      have hd : ContinuousAt (deriv c) t :=
        ((hc t ht).1.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const |>.continuousAt
      have hdi : ∀ i, ContinuousAt (fun t => deriv c t i) t := fun i =>
        ((PiLp.continuous_apply 2 _ i).continuousAt).comp hd
      unfold chr
      fun_prop
    have hA : Continuous A := by
      refine continuous_clm_apply.mpr fun W => ?_
      have he : (fun x => A x W) = -((fun t => chr k (c t) (deriv c t) W) ∘ pr) := by
        funext x; simp [A, chrL_apply]
      rw [he]
      exact ((hcont W).comp_continuous hpr hprm).neg
    let B : ℝ → E n →L[ℝ] E n := fun s => A (s + 1)
    have hB : Continuous B := hA.comp (continuous_id.add continuous_const)
    let Z : ℝ → E n := fun t => TauCeti.dysonSeriesLeft B (t - 1) U
    have hZ : ∀ t, HasDerivAt Z (A t (Z t)) t := by
      intro t
      have := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hB U (t - 1)).scomp t
        ((hasDerivAt_id t).sub_const 1)
      simpa [B, Function.comp_def, Z] using this
    have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ t).continuousAt
    have hdZ : deriv Z = fun t => A t (Z t) := funext fun t => (hZ t).deriv
    have hZ1 : ContDiff ℝ 1 Z := contDiff_one_iff_deriv.mpr
      ⟨fun t => (hZ t).differentiableAt, by rw [hdZ]; exact hA.clm_apply hZc⟩
    refine ⟨Z, fun t ht => ⟨hZ1.contDiffAt, ?_⟩, ?_⟩
    · rw [hdZ, hdch, hchr t ht]
      simp [A, hpr_eq t ht, chrL_apply]
    · simp [Z, TauCeti.dysonSeriesLeft_zero]

end LocalCalderon.Thm21.Geom.D4X
