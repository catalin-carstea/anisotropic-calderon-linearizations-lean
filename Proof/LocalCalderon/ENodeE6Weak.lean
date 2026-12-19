module
public import Proof.LocalCalderon.ENodeE6Deriv
public import Proof.LocalCalderon.Thm21LeavesConn
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! # E6 (iii): from the weak identities to `H¹_loc` and `∂ a = Φ a`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Topology
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace ENodeE6

theorem vec_sum (v : E n) : v = ∑ l, v l • (axis l : E n) := by
  ext i
  simp [axis, Finset.sum_apply, Pi.single_apply]

theorem Tst_of_real {V : Set (E n)} {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ V) : Tst V (fun x => ((φ x : ℝ) : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hφ, hc.comp_left (g := Complex.ofReal) (by simp), ?_⟩
  refine (closure_mono ?_).trans hs
  intro x hx
  simp only [Function.mem_support] at hx ⊢
  intro h0; exact hx (by simp [h0])

theorem d1_ofReal {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ) (l : Fin n) (x : E n) :
    d1 (fun x => ((φ x : ℝ) : ℂ)) l x = ((fderiv ℝ φ x (axis l) : ℝ) : ℂ) := by
  unfold d1
  have h : HasFDerivAt (fun x => ((φ x : ℝ) : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hφ.differentiable (by simp)) x).hasFDerivAt
  rw [h.fderiv]; simp

theorem Phi_apply_eq (Ad : E n → Fin n → ℂ) (x : E n) (z : ℂ) (v : E n) :
    Phi Ad x z v = z * ∑ k, (v k : ℂ) * (-(Complex.I * Ad x k)) := by
  rw [Phi_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.real_smul]; ring

/-- Weak derivative of `a₀` from the integrated identity. -/
theorem h1loc_of_identity (V : Opens (E n)) {Ad : E n → Fin n → ℂ}
    (hAd : ∀ i, ContDiffOn ℝ ∞ (fun x => Ad x i) V) {a₀ : E n → ℂ} (ha : L2Loc (V : Set (E n)) a₀)
    (hid : ∀ (l : Fin n) (ψ : E n → ℂ), Tst (V : Set (E n)) ψ →
      ∫ x, a₀ x * d1 ψ l x = Complex.I * ∫ x, a₀ x * (ψ x * Ad x l)) :
    H1Loc V a₀ (fun x => Phi Ad x (a₀ x)) ∧
      ∀ x, ∀ i, Phi Ad x (a₀ x) (axis i) + Complex.I * a₀ x * Ad x i = 0 := by
  have hwc : ∀ v : E n, ContinuousOn (fun x => ∑ k, (v k : ℂ) * (-(Complex.I * Ad x k))) V := fun v =>
    continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
      ((continuousOn_const.mul (hAd k).continuousOn).neg)
  have hl1 : LocallyIntegrableOn a₀ (V : Set (E n)) volume :=
    locInt_of_L2Loc V.isOpen subset_rfl ha
  have hl2 : ∀ v : E n, LocallyIntegrableOn (fun x => Phi Ad x (a₀ x) v) (V : Set (E n)) volume := by
    intro v
    simp_rw [Phi_apply_eq]
    rw [locallyIntegrableOn_iff V.isOpen.isLocallyClosed]
    intro K hK hKc
    exact integrableOn_mul_cont hKc (ha K hK hKc) ((hwc v).mono hK)
  have hweak : TauCeti.HasWeakFDerivOn volume V a₀ (fun x => Phi Ad x (a₀ x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    rw [TauCeti.hasWeakLineDerivOn_iff hl1 (hl2 v)]
    intro φ hφ hc hs
    have hT := Tst_of_real hφ hc hs
    set Φ : E n → ℂ := fun x => ((φ x : ℝ) : ℂ) with hΦ
    have hK : IsCompact (tsupport Φ) := hT.2.1
    have hKV : tsupport Φ ⊆ (V : Set (E n)) := hT.2.2
    have hz : ∀ x ∉ tsupport Φ, Φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
    have i1 : ∀ l, Integrable (fun x => a₀ x * d1 Φ l x) := fun l =>
      integrable_mul_cont hK (ha _ hKV hK)
        (continuous_d1 (hT.1.of_le (by simp)) l).continuousOn
        (fun x hx => by simp [d1_eq_zero_off (isClosed_tsupport Φ) (fun z hz' => hz z hz') hx l])
    have i2 : ∀ l, Integrable (fun x => a₀ x * (Φ x * Ad x l)) := fun l =>
      integrable_mul_cont hK (ha _ hKV hK)
        (hT.1.continuous.continuousOn.mul ((hAd l).continuousOn.mono hKV))
        (fun x hx => by simp [hz x hx])
    have e1 : ∀ x, lineDeriv ℝ φ x v • a₀ x = ∑ l, (v l : ℂ) * (a₀ x * d1 Φ l x) := by
      intro x
      have hd : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)) x
      rw [hd.lineDeriv_eq_fderiv]
      have hv : fderiv ℝ φ x v = ∑ l, v l * fderiv ℝ φ x (axis l) := by
        conv_lhs => rw [vec_sum v]
        simp [map_sum, map_smul]
      rw [hv, Complex.real_smul, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hd1 : d1 Φ l x = ((fderiv ℝ φ x (axis l) : ℝ) : ℂ) := d1_ofReal hφ l x
      rw [hd1]
      push_cast; ring
    have e2 : ∀ x, φ x • Phi Ad x (a₀ x) v =
        ∑ l, (v l : ℂ) * (-(Complex.I * (a₀ x * (Φ x * Ad x l)))) := by
      intro x
      rw [Phi_apply_eq, Complex.real_smul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hΦ]; ring
    simp_rw [e1, e2]
    rw [integral_finsetSum _ (fun l _ => (i1 l).const_mul _),
      integral_finsetSum _ (fun l _ => (show Integrable
        (fun x => -(Complex.I * (a₀ x * (Φ x * Ad x l)))) from
          ((i2 l).const_mul Complex.I).neg).const_mul (v l : ℂ))]
    simp_rw [integral_const_mul, integral_neg, hid _ _ hT]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]
    ring
  refine ⟨⟨ha, ?_, hweak⟩, fun x i => by rw [Phi_axis]; ring⟩
  intro K hK hKc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hPn : ContinuousOn (fun x => ∑ k, ‖Ad x k‖) K :=
    continuousOn_finsetSum _ fun k _ => ((hAd k).continuousOn.mono hK).norm
  obtain ⟨C, hC'⟩ := hKc.exists_bound_of_continuousOn hPn
  have hC : ∀ x ∈ K, ‖Phi Ad x‖ ≤ C := fun x hx => by
    have := hC' x hx
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)] at this
    exact (Phi_norm_le Ad x).trans this
  have hmeas : AEStronglyMeasurable (fun x => Phi Ad x (a₀ x)) (volume.restrict K) :=
    (((TauCeti.HasWeakFDerivOn.locallyIntegrableOn_deriv hweak).mono_set hK).integrableOn_isCompact
      hKc).aestronglyMeasurable
  refine MemLp.of_le_mul (c := C) (ha K hK hKc) hmeas ?_
  refine (ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => ?_)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))

end ENodeE6
end LocalCalderon.Thm21.Geom
