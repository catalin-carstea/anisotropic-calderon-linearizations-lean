module

public import Proof.LocalCalderon.GlobalG11CompactBound
public import Proof.LocalCalderon.InhomCurry
import Proof.LocalCalderon.GlobalG11ProductLp
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- A uniform pointwise bound for the integral operator gives an essential bound on
the L² norms of its kernel sections. -/
theorem row_norm_le {H : X × Y → ℂ} (hH : MemLp H 2 (μ.prod ν))
    [SeparableSpace (Lp ℂ 2 ν)] {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ f : Lp ℂ 2 ν, ∀ᵐ x ∂μ, ‖∫ y, H (x, y) * f y ∂ν‖ ≤ B * ‖f‖) :
    ∀ᵐ x ∂μ, ‖inhomCurryLp 2 ν H x‖ ≤ B := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 2 ν)
  filter_upwards [ae_all_iff.2 fun j => h (d j), hH.ae_memLp_prod_right] with x hb hx
  let b := (hx.star).toLp (fun y => star (H (x, y)))
  have heq (f : Lp ℂ 2 ν) : inner ℂ b f = ∫ y, H (x, y) * f y ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx.star.coeFn_toLp] with y hy
    change b y = star (H (x, y)) at hy
    simp only [RCLike.inner_apply, hy]
    change f y * star (star (H (x, y))) = _
    rw [star_star, mul_comm]
  have hball : IsClosed {f : Lp ℂ 2 ν | ‖inner ℂ b f‖ ≤ B * ‖f‖} :=
    isClosed_le (innerSL ℂ b).continuous.norm (continuous_const.mul continuous_norm)
  have hall (f : Lp ℂ 2 ν) : ‖inner ℂ b f‖ ≤ B * ‖f‖ :=
    hd.induction_on f hball (fun j => by change ‖inner ℂ b (d j)‖ ≤ B * ‖d j‖; rw [heq]; exact hb j)
  have hnorm : ‖b‖ ≤ B := by
    have hbb := hall b
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hbb
    by_contra hn
    have ht := lt_of_not_ge hn
    have hpos := hB.trans_lt ht
    nlinarith [mul_pos (sub_pos.2 ht) hpos]
  rw [inhomCurryLp_of_memLp hx]
  have e : ‖hx.toLp (fun y => H (x, y))‖ = ‖b‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact congrArg ENNReal.toReal (eLpNorm_star (f := fun y => H (x, y))).symm
  exact e.trans_le hnorm

/-- Multiplying a kernel whose L² sections have uniformly bounded norm by an L²
weight in the section parameter preserves joint L². -/
theorem weighted_rows_memLp {H : X × Y → ℂ} (hH : MemLp H 2 (μ.prod ν))
    {f : X → ℂ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ᵐ x ∂μ, ‖inhomCurryLp 2 ν H x‖ ≤ B) :
    MemLp (fun z : X × Y => f z.1 * H z) 2 (μ.prod ν) := by
  apply (lp_of_rows (hf.aestronglyMeasurable.comp_fst.mul hH.aestronglyMeasurable)
    (b := fun x => f x • inhomCurryLp 2 ν H x) ?_ ?_).choose
  · have hm := hH.aestronglyMeasurable_inhomCurryLp (by norm_num)
    apply MemLp.of_le_mul (c := B) hf (hf.aestronglyMeasurable.smul hm)
    filter_upwards [hbound] with x hx
    change ‖f x • inhomCurryLp 2 ν H x‖ ≤ _
    rw [norm_smul, mul_comm ‖f x‖]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  · filter_upwards [hH.ae_memLp_prod_right] with x hx
    filter_upwards [coeFn_inhomCurryLp hx, Lp.coeFn_smul (f x) (inhomCurryLp 2 ν H x)] with y e₁ e₂
    rw [e₂]
    change f x * H (x, y) = f x * inhomCurryLp 2 ν H x y
    rw [e₁]

end LocalCalderon.Global.G11
