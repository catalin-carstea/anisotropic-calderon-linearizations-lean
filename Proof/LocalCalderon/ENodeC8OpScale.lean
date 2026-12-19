module

public import Proof.LocalCalderon.ENodeC8MetricScale
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

/-- Coefficients after affine rescaling of the differential equation. -/
def opAtScale (L : Op n) (a : E n) (r : ℝ) : Op n where
  a z := L.a (GB.affine a r z)
  b z := (r : ℂ) • L.b (GB.affine a r z)
  c z := (r : ℂ) ^ 2 * L.c (GB.affine a r z)

theorem d1_affine_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {a z : E n} {r : ℝ}
    (hf : ∀ᶠ x in 𝓝 (GB.affine a r z), DifferentiableAt ℝ f x) (i : Fin n) :
    d1 (f ∘ GB.affine a r) i =ᶠ[𝓝 z] (fun w => r • d1 f i (GB.affine a r w)) := by
  filter_upwards [(GB.affine_contDiff a r).continuous.continuousAt.eventually hf] with w hw
  exact d1_affine hw i

theorem d2_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {a z : E n} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f (GB.affine a r z)) (i j : Fin n) :
    d2 (f ∘ GB.affine a r) i j z = r ^ 2 • d2 f i j (GB.affine a r z) := by
  have he : ∀ᶠ w in 𝓝 (GB.affine a r z), DifferentiableAt ℝ f w :=
    (hf.eventually (by norm_num)).mono fun w hw => hw.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (d1 f j) (GB.affine a r z) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  change d1 (d1 (f ∘ GB.affine a r) j) i z = r ^ 2 • d1 (d1 f j) i (GB.affine a r z)
  change fderiv ℝ (d1 (f ∘ GB.affine a r) j) z (axis i) = _
  rw [(d1_affine_eventually he j).fderiv_eq]
  change fderiv ℝ (r • (d1 f j ∘ GB.affine a r)) z (axis i) = _
  have hdf : DifferentiableAt ℝ (d1 f j ∘ GB.affine a r) z :=
    hd.comp z ((GB.affine_contDiff a r).differentiable (by simp) z)
  rw [(hdf.hasFDerivAt.const_smul r).fderiv]
  change r • d1 (d1 f j ∘ GB.affine a r) i z = _
  rw [d1_affine hd, smul_smul, pow_two]

theorem opAtScale_app {L : Op n} {a z : E n} {r : ℝ} {f : E n → ℂ}
    (hf : ContDiffAt ℝ 2 f (GB.affine a r z)) :
    (opAtScale L a r).app (f ∘ GB.affine a r) z =
      (r : ℂ) ^ 2 * L.app f (GB.affine a r z) := by
  rw [PU.Op.app_eq_d (opAtScale L a r) (hf.comp z
    ((GB.affine_contDiff a r).contDiffAt.of_le (by simp))), PU.Op.app_eq_d L hf]
  simp only [opAtScale, d2_affine hf, d1_affine (hf.differentiableAt (by norm_num)),
    Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_pow]
  simp only [Function.comp_apply, mul_add, Finset.mul_sum]
  have hsum :
      (∑ i, ∑ j, L.a (GB.affine a r z) i j * ((r : ℂ) ^ 2 * d2 f i j (GB.affine a r z))) =
      (r : ℂ) ^ 2 * ∑ i, ∑ j, L.a (GB.affine a r z) i j * d2 f i j (GB.affine a r z) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  rw [hsum]
  ring_nf

theorem opAtScale_appT {L : Op n} {a z : E n} {r : ℝ} {f : E n → ℂ}
    (hA : ∀ i j, ContDiffAt ℝ 2 (fun x => L.a x i j) (GB.affine a r z))
    (hB : ∀ i, DifferentiableAt ℝ (fun x => L.b x i) (GB.affine a r z))
    (hf : ContDiffAt ℝ 2 f (GB.affine a r z)) :
    (opAtScale L a r).appT (f ∘ GB.affine a r) z =
      (r : ℂ) ^ 2 * L.appT f (GB.affine a r z) := by
  have ha (i j : Fin n) :
      d2 (fun w => L.a (GB.affine a r w) i j * f (GB.affine a r w)) i j z =
      (r : ℂ) ^ 2 * d2 (fun x => L.a x i j * f x) i j (GB.affine a r z) := by
    have hr := d2_affine ((hA i j).mul hf) i j
    simpa only [Complex.real_smul, Complex.ofReal_pow, Function.comp_def] using hr
  have hb (i : Fin n) :
      d1 (fun w => (r : ℂ) * L.b (GB.affine a r w) i * f (GB.affine a r w)) i z =
      (r : ℂ) ^ 2 * d1 (fun x => L.b x i * f x) i (GB.affine a r z) := by
    have hd := d1_affine ((differentiableAt_const (c := (r : ℂ))).mul (hB i) |>.mul
      (hf.differentiableAt (by norm_num))) i
    have hd' : d1 (fun x => (r : ℂ) * L.b x i * f x) i (GB.affine a r z) =
        (r : ℂ) * d1 (fun x => L.b x i * f x) i (GB.affine a r z) := by
      have he : (fun x => (r : ℂ) * L.b x i * f x) = fun x => (r : ℂ) * (L.b x i * f x) :=
        funext fun x => mul_assoc _ _ _
      rw [he]
      unfold d1
      have hder : HasFDerivAt (fun x => (r : ℂ) * (L.b x i * f x))
          ((r : ℂ) • fderiv ℝ (fun x => L.b x i * f x) (GB.affine a r z)) (GB.affine a r z) := by
        exact (((hB i).mul (hf.differentiableAt (by norm_num))).hasFDerivAt.const_mul (r : ℂ))
      rw [hder.fderiv]
      rfl
    change d1 ((fun x => (r : ℂ) * L.b x i * f x) ∘ GB.affine a r) i z =
      r • d1 (fun x => (r : ℂ) * L.b x i * f x) i (GB.affine a r z) at hd
    rw [hd'] at hd
    simpa only [Complex.real_smul, Function.comp_def, pow_two, mul_assoc] using hd
  unfold Op.appT
  simp only [opAtScale, Pi.smul_apply, smul_eq_mul, Function.comp_apply, ha, hb, mul_sub, mul_add,
    Finset.mul_sum, mul_neg]
  ring_nf


theorem smoothElliptic_metricAtScale {g : E n → Matrix (Fin n) (Fin n) ℝ} {U : Set (E n)}
    (hg : SmoothElliptic U g) (a : E n) (r : ℝ) :
    SmoothElliptic (GB.affine a r ⁻¹' U) (metricAtScale g (a,r)) := by
  refine ⟨fun i j => ?_, fun x hx => hg.2 _ hx⟩
  exact (hg.1 i j).comp (GB.affine_contDiff a r).contDiffOn (fun x hx => hx)

theorem admissible_opAtScale {L : Op n} {U : Set (E n)}
    (h : L.Admissible U) (a : E n) {r : ℝ} (hr : 0 < r) :
    (opAtScale L a r).Admissible (GB.affine a r ⁻¹' U) := by
  obtain ⟨hA, hB, hC, κ, g, hκ, hκ0, hg, hpr⟩ := h
  have hAff := GB.affine_contDiff a r
  have hTo : MapsTo (GB.affine a r) (GB.affine a r ⁻¹' U) U := fun x hx => hx
  refine ⟨fun i j => (hA i j).comp hAff.contDiffOn hTo,
    fun i => contDiffOn_const.mul ((hB i).comp hAff.contDiffOn hTo), ?_,
    κ ∘ GB.affine a r, metricAtScale g (a,r), hκ.comp hAff.contDiffOn hTo,
    fun x hx => hκ0 _ hx, smoothElliptic_metricAtScale hg a r, fun x hx => hpr _ hx⟩
  intro K hKU hK
  have hi : GB.affine a r '' K ⊆ U := hTo.image_subset.trans' (image_mono hKU)
  have hLp := GB.affine_memLp_pullback (x := a) hr (hC _ hi (hK.image hAff.continuous))
  exact (hLp.mono_measure (Measure.restrict_mono (subset_preimage_image _ _) le_rfl)).const_mul _

end LocalCalderon.Thm21.Geom.C8
