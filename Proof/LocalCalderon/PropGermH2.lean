module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! Leibniz rule for `H²_loc` jets multiplied by a smooth real cutoff, and the commutator of an
operator with the cutoff (used in the interpolation inequality C2, TeX 2603–2611). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff

variable {n : ℕ}

/-- `x ↦ Dχ(x) ⊗ c`. -/
def sR (χ : E n → ℝ) (c : ℂ) (x : E n) : E n →L[ℝ] ℂ := (fderiv ℝ χ x).smulRight c

/-- First derivative of `χ u`. -/
def cD (χ : E n → ℝ) (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ) (x : E n) : E n →L[ℝ] ℂ :=
  χ x • Du x + (fderiv ℝ χ x).smulRight (u x)

/-- Second derivative of `χ u` (real and imaginary parts of `u` treated separately). -/
def cD2 (χ : E n → ℝ) (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ)
    (D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ) (x : E n) : E n →L[ℝ] E n →L[ℝ] ℂ :=
  (χ x • D2u x + (fderiv ℝ χ x).smulRight (Du x)) +
    (((u x).re • fderiv ℝ (sR χ 1) x + (Complex.reCLM.comp (Du x)).smulRight (sR χ 1 x)) +
      ((u x).im • fderiv ℝ (sR χ Complex.I) x +
        (Complex.imCLM.comp (Du x)).smulRight (sR χ Complex.I x)))

theorem contDiff_sR {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (c : ℂ) : ContDiff ℝ ∞ (sR χ c) := by
  have : ContDiff ℝ ∞ (fun x => fderiv ℝ χ x) := hχ.fderiv_right (m := ∞) (by simp)
  unfold sR
  fun_prop

theorem fderiv_sR_apply {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (c : ℂ) (x v w : E n) :
    fderiv ℝ (sR χ c) x v w = fderiv ℝ (fderiv ℝ χ) x v w • c := by
  have hA : DifferentiableAt ℝ (sR χ c) x := ((contDiff_sR hχ c).differentiable (by simp)) x
  have h1 := fderiv_clm_apply (c := sR χ c) (u := fun _ => w) hA (differentiableAt_const w)
  have e1 : (fun y => sR χ c y w) = fun y => fderiv ℝ χ y w • c := by
    funext y; simp [sR]
  have hd : DifferentiableAt ℝ (fderiv ℝ χ) x :=
    ((hχ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have h2 : fderiv ℝ (fun y => fderiv ℝ χ y w • c) x v = fderiv ℝ (fderiv ℝ χ) x v w • c := by
    have hdw : DifferentiableAt ℝ (fun y => fderiv ℝ χ y w) x :=
      hd.clm_apply (differentiableAt_const w)
    rw [fderiv_smul_const hdw]
    simp only [ContinuousLinearMap.smulRight_apply]
    congr 1
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [← h2, ← e1, h1]
  simp

/-- Pointwise value of the second derivative of `χ u`. -/
theorem cD2_apply {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (u : E n → ℂ)
    (Du : E n → E n →L[ℝ] ℂ) (D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ) (x v w : E n) :
    cD2 χ u Du D2u x v w = χ x • D2u x v w + fderiv ℝ χ x v • Du x w +
      fderiv ℝ χ x w • Du x v + fderiv ℝ (fderiv ℝ χ) x v w • u x := by
  simp only [cD2]
  simp [fderiv_sR_apply hχ, sR]
  have hu : u x = ((u x).re : ℂ) + ((u x).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  have hD : Du x v = ((Du x v).re : ℂ) + ((Du x v).im : ℂ) * Complex.I :=
    (Complex.re_add_im _).symm
  conv_rhs => rw [hu, hD]
  ring

theorem cD_apply (χ : E n → ℝ) (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ) (x v : E n) :
    cD χ u Du x v = χ x • Du x v + fderiv ℝ χ x v • u x := by
  simp [cD]

/-- `MemLp` on a compact set of a function bounded by a continuous multiple of an `L²` one. -/
theorem memLp_of_cont_bound {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {K : Set (E n)} (hK : IsCompact K) {f : E n → F} {h : E n → G}
    (hh : MemLp h 2 (volume.restrict K)) (hf : AEStronglyMeasurable f (volume.restrict K))
    {c : E n → ℝ} (hc : Continuous c) (hb : ∀ x, ‖f x‖ ≤ c x * ‖h x‖) :
    MemLp f 2 (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine hh.of_le_mul (c := C) hf ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  refine (hb x).trans ?_
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by simpa using hC x hx)) (norm_nonneg _)

/-- Leibniz rule: `χ u ∈ H²_loc` with the jets `cD`, `cD2`. -/
theorem h2loc_smul {Ω : Opens (E n)} {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ}
    {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ} (hu : H2Loc Ω u Du D2u) {χ : E n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) :
    H2Loc Ω (fun x => χ x • u x) (cD χ u Du) (cD2 χ u Du D2u) := by
  obtain ⟨⟨hu0, hu1, hwu⟩, hu2, hwDu⟩ := hu
  have h1 : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) := h1.fderiv_right (m := ∞) (by simp)
  have wD : TauCeti.HasWeakFDerivOn volume Ω (fun x => χ x • u x) (cD χ u Du) :=
    hwu.contDiff_smul hχ
  have wD2 : TauCeti.HasWeakFDerivOn volume Ω (cD χ u Du) (cD2 χ u Du D2u) := by
    have t1 := hwDu.contDiff_smul hχ
    have tre := (hwu.clm_comp Complex.reCLM).smul_contDiff (contDiff_sR hχ 1)
    have tim := (hwu.clm_comp Complex.imCLM).smul_contDiff (contDiff_sR hχ Complex.I)
    have := t1.add (tre.add tim)
    have hfun : ((fun x => χ x • Du x) + ((fun x => Complex.reCLM (u x) • sR χ 1 x) +
        fun x => Complex.imCLM (u x) • sR χ Complex.I x)) = cD χ u Du := by
      funext x
      ext v
      simp [cD, sR]
      have hu : u x = ((u x).re : ℂ) + ((u x).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
      conv_rhs => rw [hu]
      ring
    rw [hfun] at this
    convert this using 1
    funext x
    simp [cD2, Complex.reCLM_apply, Complex.imCLM_apply]
  have hlocD := wD.locallyIntegrableOn_deriv
  have hlocD2 := wD2.locallyIntegrableOn_deriv
  have hD2 : ∀ x, ‖cD2 χ u Du D2u x‖ ≤ (|χ x| + 2 * ‖fderiv ℝ χ x‖ + ‖fderiv ℝ (fderiv ℝ χ) x‖) *
      (‖D2u x‖ + ‖Du x‖ + ‖u x‖) := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
    rw [cD2_apply hχ]
    have e1 := (D2u x).le_opNorm₂ v w
    have e2 := (Du x).le_opNorm w
    have e3 := (Du x).le_opNorm v
    have e4 := (fderiv ℝ χ x).le_opNorm v
    have e5 := (fderiv ℝ χ x).le_opNorm w
    have e6 := (fderiv ℝ (fderiv ℝ χ) x).le_opNorm₂ v w
    have n1 : ‖χ x • D2u x v w‖ ≤ |χ x| * (‖D2u x‖ * ‖v‖ * ‖w‖) := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have n2 : ‖fderiv ℝ χ x v • Du x w‖ ≤ (‖fderiv ℝ χ x‖ * ‖v‖) * (‖Du x‖ * ‖w‖) := by
      rw [norm_smul]; gcongr
    have n3 : ‖fderiv ℝ χ x w • Du x v‖ ≤ (‖fderiv ℝ χ x‖ * ‖w‖) * (‖Du x‖ * ‖v‖) := by
      rw [norm_smul]; gcongr
    have n4 : ‖fderiv ℝ (fderiv ℝ χ) x v w • u x‖ ≤
        (‖fderiv ℝ (fderiv ℝ χ) x‖ * ‖v‖ * ‖w‖) * ‖u x‖ := by
      rw [norm_smul]; gcongr
    have : ‖χ x • D2u x v w + fderiv ℝ χ x v • Du x w + fderiv ℝ χ x w • Du x v +
        fderiv ℝ (fderiv ℝ χ) x v w • u x‖ ≤ ‖χ x • D2u x v w‖ + ‖fderiv ℝ χ x v • Du x w‖ +
        ‖fderiv ℝ χ x w • Du x v‖ + ‖fderiv ℝ (fderiv ℝ χ) x v w • u x‖ := norm_add₄_le
    have p1 : 0 ≤ ‖D2u x‖ := (D2u x).opNorm_nonneg
    have p2 : 0 ≤ ‖Du x‖ := norm_nonneg _
    have p3 : 0 ≤ ‖u x‖ := norm_nonneg _
    have p4 : 0 ≤ |χ x| := abs_nonneg _
    have p5 : 0 ≤ ‖fderiv ℝ χ x‖ := norm_nonneg _
    have p6 : 0 ≤ ‖fderiv ℝ (fderiv ℝ χ) x‖ := ContinuousLinearMap.opNorm_nonneg _
    have p7 : 0 ≤ ‖v‖ := norm_nonneg _
    have p8 : 0 ≤ ‖w‖ := norm_nonneg _
    refine this.trans ((add_le_add (add_le_add (add_le_add n1 n2) n3) n4).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg p7 p8) (mul_nonneg p4 p2),
      mul_nonneg (mul_nonneg p7 p8) (mul_nonneg p4 p3),
      mul_nonneg (mul_nonneg p7 p8) (mul_nonneg p5 p1),
      mul_nonneg (mul_nonneg p7 p8) (mul_nonneg p5 p3),
      mul_nonneg (mul_nonneg p7 p8) (mul_nonneg p6 p1),
      mul_nonneg (mul_nonneg p7 p8) (mul_nonneg p6 p2)]
  have hD1 : ∀ x, ‖cD χ u Du x‖ ≤ (|χ x| + ‖fderiv ℝ χ x‖) * (‖Du x‖ + ‖u x‖) := by
    intro x
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [cD_apply]
    have e2 := (Du x).le_opNorm v
    have e4 := (fderiv ℝ χ x).le_opNorm v
    have n1 : ‖χ x • Du x v‖ ≤ |χ x| * (‖Du x‖ * ‖v‖) := by
      rw [norm_smul, Real.norm_eq_abs]; gcongr
    have n2 : ‖fderiv ℝ χ x v • u x‖ ≤ (‖fderiv ℝ χ x‖ * ‖v‖) * ‖u x‖ := by
      rw [norm_smul]; gcongr
    have p2 : 0 ≤ ‖Du x‖ := norm_nonneg _
    have p3 : 0 ≤ ‖u x‖ := norm_nonneg _
    have p4 : 0 ≤ |χ x| := abs_nonneg _
    have p5 : 0 ≤ ‖fderiv ℝ χ x‖ := norm_nonneg _
    have p7 : 0 ≤ ‖v‖ := norm_nonneg _
    refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans ?_)
    nlinarith [mul_nonneg p7 (mul_nonneg p4 p3), mul_nonneg p7 (mul_nonneg p5 p2)]
  refine ⟨⟨?_, ?_, wD⟩, ?_, wD2⟩
  · intro K hK hKc
    exact memLp_of_cont_bound hKc (hu0 K hK hKc)
      ((hχ.continuous.aestronglyMeasurable.restrict).smul (hu0 K hK hKc).aestronglyMeasurable)
      (c := fun x => |χ x|) hχ.continuous.abs fun x => by
        rw [norm_smul, Real.norm_eq_abs]
  · intro K hK hKc
    have hm : AEStronglyMeasurable (cD χ u Du) (volume.restrict K) :=
      (hlocD.integrableOn_compact_subset hK hKc).aestronglyMeasurable
    refine memLp_of_cont_bound hKc ((hu1 K hK hKc).norm.add (hu0 K hK hKc).norm) hm
      (c := fun x => |χ x| + ‖fderiv ℝ χ x‖) (hχ.continuous.abs.add h1.continuous.norm)
      fun x => ?_
    refine (hD1 x).trans (le_of_eq ?_)
    congr 1
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  · intro K hK hKc
    have hm : AEStronglyMeasurable (cD2 χ u Du D2u) (volume.restrict K) :=
      (hlocD2.integrableOn_compact_subset hK hKc).aestronglyMeasurable
    refine memLp_of_cont_bound hKc
      (((hu2 K hK hKc).norm.add (hu1 K hK hKc).norm).add (hu0 K hK hKc).norm) hm
      (c := fun x => |χ x| + 2 * ‖fderiv ℝ χ x‖ + ‖fderiv ℝ (fderiv ℝ χ) x‖)
      ((hχ.continuous.abs.add (continuous_const.mul h1.continuous.norm)).add
        ((continuous_norm (E := E n →L[ℝ] E n →L[ℝ] ℝ)).comp h2.continuous))
      fun x => ?_
    refine (hD2 x).trans (le_of_eq ?_)
    congr 1
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]

/-- The commutator `L(χu) - χ Lu` (TeX 2603–2611). -/
def comm (L : Op n) (χ : E n → ℝ) (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ) (x : E n) : ℂ :=
  -(∑ i, ∑ k, L.a x i k * (fderiv ℝ χ x (axis i) • Du x (axis k) +
      fderiv ℝ χ x (axis k) • Du x (axis i) +
      fderiv ℝ (fderiv ℝ χ) x (axis i) (axis k) • u x)) +
    ∑ i, L.b x i * (fderiv ℝ χ x (axis i) • u x)

theorem jet_smul (L : Op n) {χ : E n → ℝ} (hχ : ContDiff ℝ ∞ χ) (u : E n → ℂ)
    (Du : E n → E n →L[ℝ] ℂ) (D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ) (x : E n) :
    L.jet (fun x => χ x • u x) (cD χ u Du) (cD2 χ u Du D2u) x =
      χ x • L.jet u Du D2u x + comm L χ u Du x := by
  have e2 : (∑ i, ∑ k, L.a x i k * cD2 χ u Du D2u x (axis i) (axis k)) =
      (χ x : ℂ) * (∑ i, ∑ k, L.a x i k * D2u x (axis i) (axis k)) +
      ∑ i, ∑ k, L.a x i k * (fderiv ℝ χ x (axis i) • Du x (axis k) +
        fderiv ℝ χ x (axis k) • Du x (axis i) +
        fderiv ℝ (fderiv ℝ χ) x (axis i) (axis k) • u x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cD2_apply hχ]
    simp only [Complex.real_smul]
    ring
  have e1 : (∑ i, L.b x i * cD χ u Du x (axis i)) =
      (χ x : ℂ) * (∑ i, L.b x i * Du x (axis i)) +
      ∑ i, L.b x i * (fderiv ℝ χ x (axis i) • u x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cD_apply]
    simp only [Complex.real_smul]
    ring
  simp only [Op.jet, comm]
  rw [e2, e1]
  simp only [Complex.real_smul]
  ring

theorem comm_eq_zero (L : Op n) {χ : E n → ℝ} (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ)
    {x : E n} (h1 : fderiv ℝ χ x = 0) (h2 : fderiv ℝ (fderiv ℝ χ) x = 0) :
    comm L χ u Du x = 0 := by
  simp [comm, h1, h2]

end LocalCalderon.Thm21.PG
