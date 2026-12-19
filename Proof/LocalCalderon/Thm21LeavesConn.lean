module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.UCP
import Mathlib
import TauCeti.Analysis.Sobolev.Leibniz

/-! Leaf E6 of the Theorem 2.1 design: a section `a` of `d_A a = 0` vanishing on an open subset of
a connected set vanishes (TeX 1314–1320).  Proof: `a` is `H²_loc` because `∂ᵢ a = -i Aᵢ a` is an
`H¹_loc` function (Leibniz rule); `a` solves `-Δ a + c a = 0` with the smooth potential
`c = -(i div A + A·A)`, so the project's weak unique continuation applies. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The `ℝ`-linear map `z ↦ (v ↦ z · ∑ₖ vₖ (-i Aₖ(y)))` appearing in `∂ a = Φ a`. -/
def Phi (A : E n → Fin n → ℂ) (y : E n) : ℂ →L[ℝ] (E n →L[ℝ] ℂ) :=
  ∑ k, (ContinuousLinearMap.compL ℝ ℂ ℂ (E n →L[ℝ] ℂ)
    (StrongDual.smulRightL ℝ (E n) ℂ (EuclideanSpace.proj k : E n →L[ℝ] ℝ)))
    ((ContinuousLinearMap.mul ℝ ℂ).flip (-(Complex.I * A y k)))

theorem Phi_apply (A : E n → Fin n → ℂ) (y : E n) (z : ℂ) (v : E n) :
    Phi A y z v = ∑ k, v k • (z * (-(Complex.I * A y k))) := by
  simp only [Phi]
  simp
  exact Finset.sum_congr rfl fun k _ => by ring

theorem Phi_axis (A : E n → Fin n → ℂ) (y : E n) (z : ℂ) (j : Fin n) :
    Phi A y z (axis j) = z * (-(Complex.I * A y j)) := by
  rw [Phi_apply]
  have : ∀ k : Fin n, (axis j : E n) k = if k = j then 1 else 0 := fun k => by
    simp [axis]
  simp [this]

theorem contDiffOn_Phi {V : Set (E n)} {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) V) : ContDiffOn ℝ ∞ (Phi A) V := by
  have : Phi A = fun y => ∑ k, (ContinuousLinearMap.compL ℝ ℂ ℂ (E n →L[ℝ] ℂ)
    (StrongDual.smulRightL ℝ (E n) ℂ (EuclideanSpace.proj k : E n →L[ℝ] ℝ)))
    ((ContinuousLinearMap.mul ℝ ℂ).flip (-(Complex.I * A y k))) := rfl
  rw [this]
  refine ContDiffOn.sum fun k _ => ?_
  have h1 : ContDiffOn ℝ ∞ (fun y => -(Complex.I * A y k)) V :=
    (contDiffOn_const.mul (hA k)).neg
  exact (ContinuousLinearMap.contDiff _).comp_contDiffOn
    ((ContinuousLinearMap.contDiff _).comp_contDiffOn h1)

theorem ext_axis {L L' : E n →L[ℝ] ℂ} (h : ∀ i, L (axis i) = L' (axis i)) : L = L' :=
  ContinuousLinearMap.coe_injective <| (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => by
    simpa [axis] using h i

theorem Phi_ae_eq {V : Set (E n)} {A : E n → Fin n → ℂ} {a : E n → ℂ}
    {Da : E n → E n →L[ℝ] ℂ}
    (hDa : ∀ᵐ x ∂volume.restrict V, ∀ i, Da x (axis i) + Complex.I * a x * A x i = 0) :
    (fun x => Phi A x (a x)) =ᵐ[volume.restrict V] Da := by
  filter_upwards [hDa] with x hx
  refine ext_axis fun i => ?_
  have := hx i
  rw [Phi_axis]
  show _ = Da x (axis i)
  linear_combination -this

/-- The `ℝ`-linear derivative `∂ₓ Phi`, applied to a scalar `z`:
`w ↦ (v ↦ ∑ₖ vₖ (-i z ∂_w Aₖ))`. -/
def Q (A : E n → Fin n → ℂ) (x : E n) (z : ℂ) : E n →L[ℝ] (E n →L[ℝ] ℂ) :=
  ∑ k, (ContinuousLinearMap.compL ℝ (E n) ℂ (E n →L[ℝ] ℂ)
    (StrongDual.smulRightL ℝ (E n) ℂ (EuclideanSpace.proj k : E n →L[ℝ] ℝ)))
    (((ContinuousLinearMap.mul ℝ ℂ) (-(Complex.I * z))).comp (fderiv ℝ (fun y => A y k) x))

theorem Q_apply (A : E n → Fin n → ℂ) (x : E n) (z : ℂ) (w v : E n) :
    Q A x z w v = ∑ k, v k • (-(Complex.I * z) * fderiv ℝ (fun y => A y k) x w) := by
  simp [Q]

theorem fderiv_Phi_apply {V : Set (E n)} (hV : IsOpen V) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) V) {x : E n} (hx : x ∈ V) (w : E n) (z : ℂ)
    (v : E n) :
    fderiv ℝ (Phi A) x w z v = Q A x z w v := by
  have hAd : ∀ k, DifferentiableAt ℝ (fun y => A y k) x := fun k =>
    ((hA k).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hPD : DifferentiableAt ℝ (Phi A) x :=
    ((contDiffOn_Phi hA).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have h1 := (hPD.hasFDerivAt.clm_apply (hasFDerivAt_const z x)).clm_apply
    (hasFDerivAt_const v x)
  have hfun : (fun y => Phi A y z v) = fun y => ∑ k : Fin n, v k • (z * (-(Complex.I * A y k))) := by
    funext y; exact Phi_apply A y z v
  have h2 : HasFDerivAt (fun y => Phi A y z v)
      (∑ k : Fin n, v k • (z • (-(Complex.I • fderiv ℝ (fun y => A y k) x)))) x := by
    rw [hfun]
    refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n)))
      (A := fun k y => v k • (z * (-(Complex.I * A y k))))
      (A' := fun k => v k • (z • (-(Complex.I • fderiv ℝ (fun y => A y k) x)))) fun k _ => ?_
    exact ((((hAd k).hasFDerivAt.const_mul Complex.I).neg).const_mul z).const_smul (v k)
  have h3 := h1.unique h2
  have h4 := congrArg (fun L => L w) h3
  simp at h4
  rw [Q_apply, h4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.real_smul]
  ring

theorem flip_fderiv_Phi {V : Set (E n)} (hV : IsOpen V) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) V) {x : E n} (hx : x ∈ V) (z : ℂ) :
    (fderiv ℝ (Phi A) x).flip z = Q A x z := by
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
  simpa using fderiv_Phi_apply hV hA hx w z v

theorem Q_norm_le (A : E n → Fin n → ℂ) (x : E n) (z : ℂ) :
    ‖Q A x z‖ ≤ (∑ k, ‖fderiv ℝ (fun y => A y k) x‖) * ‖z‖ := by
  have hM : 0 ≤ ∑ k, ‖fderiv ℝ (fun y => A y k) x‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Q_apply]
  calc ‖∑ k, v k • (-(Complex.I * z) * fderiv ℝ (fun y => A y k) x w)‖
      ≤ ∑ k, ‖v k • (-(Complex.I * z) * fderiv ℝ (fun y => A y k) x w)‖ := norm_sum_le _ _
    _ ≤ ∑ k, (‖v‖ * (‖z‖ * (‖fderiv ℝ (fun y => A y k) x‖ * ‖w‖))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
        have h1 : ‖v k‖ ≤ ‖v‖ := PiLp.norm_apply_le v k
        have h2 : ‖fderiv ℝ (fun y => A y k) x w‖ ≤ ‖fderiv ℝ (fun y => A y k) x‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (by positivity)
          (norm_nonneg _)
    _ = (∑ k, ‖fderiv ℝ (fun y => A y k) x‖) * ‖z‖ * ‖w‖ * ‖v‖ := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

theorem Phi_norm_le (A : E n → Fin n → ℂ) (x : E n) : ‖Phi A x‖ ≤ ∑ k, ‖A x k‖ := by
  have hM : 0 ≤ ∑ k, ‖A x k‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun z => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [Phi_apply]
  calc ‖∑ k, v k • (z * (-(Complex.I * A x k)))‖
      ≤ ∑ k, ‖v k • (z * (-(Complex.I * A x k)))‖ := norm_sum_le _ _
    _ ≤ ∑ k, (‖v‖ * (‖z‖ * ‖A x k‖)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_smul, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul]
        have h1 : ‖v k‖ ≤ ‖v‖ := PiLp.norm_apply_le v k
        exact mul_le_mul h1 (le_refl _) (by positivity) (norm_nonneg _)
    _ = (∑ k, ‖A x k‖) * ‖z‖ * ‖v‖ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

theorem conn_h2loc (V : Opens (E n)) (A : E n → Fin n → ℂ)
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) V) (a : E n → ℂ) (Da : E n → E n →L[ℝ] ℂ)
    (ha : H1Loc V a Da)
    (hDa : ∀ᵐ x ∂volume.restrict (V : Set (E n)),
      ∀ i, Da x (axis i) + Complex.I * a x * A x i = 0) :
    H2Loc V a Da (fun x => (Phi A x).comp (Da x) + Q A x (a x)) := by
  have hPhi := contDiffOn_Phi hA
  have hweak : TauCeti.HasWeakFDerivOn volume V Da
      (fun x => (Phi A x).comp (Da x) + Q A x (a x)) := by
    have h := TauCeti.HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero (μ := volume) ha.2.2 hPhi
      (by simp)
    have h' := h.congr_ae (Phi_ae_eq hDa)
    refine h'.congr_ae_deriv ?_
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx
    rw [flip_fderiv_Phi V.isOpen hA hx]
  refine ⟨ha, ?_, hweak⟩
  intro K hKV hKc
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hPc : ∀ k, ContinuousOn (fun x => A x k) K := fun k => (hA k).continuousOn.mono hKV
  have hPn : ContinuousOn (fun x => ∑ k, ‖A x k‖) K :=
    continuousOn_finsetSum _ fun k _ => (hPc k).norm
  have hQc : ∀ k, ContinuousOn (fun x => fderiv ℝ (fun y => A y k) x) K := fun k =>
    ((hA k).continuousOn_fderiv_of_isOpen V.isOpen (by simp)).mono hKV
  have hMc : ContinuousOn (fun x => ∑ k, ‖fderiv ℝ (fun y => A y k) x‖) K :=
    continuousOn_finsetSum _ fun k _ => (hQc k).norm
  obtain ⟨C1, hC1⟩ := hKc.exists_bound_of_continuousOn hPn
  obtain ⟨C2, hC2⟩ := hKc.exists_bound_of_continuousOn hMc
  have hDaL := ha.2.1 K hKV hKc
  have haL := ha.1 K hKV hKc
  have hmeas : AEStronglyMeasurable (fun x => (Phi A x).comp (Da x) + Q A x (a x))
      (volume.restrict K) :=
    (((TauCeti.HasWeakFDerivOn.locallyIntegrableOn_deriv hweak).mono_set hKV).integrableOn_isCompact
      hKc).aestronglyMeasurable
  have hf : MemLp (fun x => ‖Da x‖ + ‖a x‖) 2 (volume.restrict K) := hDaL.norm.add haL.norm
  refine hf.of_le_mul (c := max C1 C2) hmeas ?_
  refine (ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => ?_)
  have hs1 : ∑ k, ‖A x k‖ ≤ C1 := by
    have := hC1 x hx
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)] at this
  have hs2 : ∑ k, ‖fderiv ℝ (fun y => A y k) x‖ ≤ C2 := by
    have := hC2 x hx
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)] at this
  have h1 : ‖(Phi A x).comp (Da x)‖ ≤ C1 * ‖Da x‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((Phi_norm_le A x).trans hs1) (norm_nonneg _))
  have h2 : ‖Q A x (a x)‖ ≤ C2 * ‖a x‖ :=
    (Q_norm_le A x (a x)).trans (mul_le_mul_of_nonneg_right hs2 (norm_nonneg _))
  have hmax1 : C1 ≤ max C1 C2 := le_max_left _ _
  have hmax2 : C2 ≤ max C1 C2 := le_max_right _ _
  rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ‖(Phi A x).comp (Da x) + Q A x (a x)‖
      ≤ ‖(Phi A x).comp (Da x)‖ + ‖Q A x (a x)‖ := ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ C1 * ‖Da x‖ + C2 * ‖a x‖ := add_le_add h1 h2
    _ ≤ max C1 C2 * ‖Da x‖ + max C1 C2 * ‖a x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hmax1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hmax2 (norm_nonneg _))
    _ = max C1 C2 * (‖Da x‖ + ‖a x‖) := by ring

theorem conn_D2_apply {A : E n → Fin n → ℂ} {a : E n → ℂ} {Da : E n → E n →L[ℝ] ℂ} {x : E n}
    (hx : ∀ i, Da x (axis i) + Complex.I * a x * A x i = 0) (i k : Fin n) :
    ((Phi A x).comp (Da x) + Q A x (a x)) (axis i) (axis k) =
      -(a x * A x i * A x k) - Complex.I * a x * fderiv ℝ (fun y => A y k) x (axis i) := by
  have h1 : Da x (axis i) = -(Complex.I * a x * A x i) := by linear_combination hx i
  have h2 : ∀ j : Fin n, (axis k : E n) j = if j = k then 1 else 0 := fun j => by simp [axis]
  change Phi A x (Da x (axis i)) (axis k) + Q A x (a x) (axis i) (axis k) = _
  rw [Phi_axis, h1, Q_apply]
  simp [h2]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- E6 end of (iii) (TeX 1314–1320): `d_{A₁-A₂} a = 0` on a connected open set and `a = 0` on a
nonempty open subset force `a = 0`. -/
theorem connection_zero (V : Opens (E n)) (hV : IsConnected (V : Set (E n)))
    (A : E n → Fin n → ℂ) (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) V)
    (a : E n → ℂ) (Da : E n → E n →L[ℝ] ℂ) (ha : H1Loc V a Da)
    (heq : ∀ᵐ x ∂(volume.restrict V), ∀ i, Da x (axis i) + Complex.I * a x * A x i = 0)
    (O : Set (E n)) (hO : IsOpen O) (hne : O.Nonempty) (hOV : O ⊆ V)
    (h0 : a =ᵐ[volume.restrict O] 0) : a =ᵐ[volume.restrict V] 0 := by
  have h2 := conn_h2loc V A hA a Da ha heq
  let c : E n → ℂ := fun x => -(Complex.I * ∑ i, fderiv ℝ (fun y => A y i) x (axis i) +
    ∑ i, A x i * A x i)
  have hcc : ContinuousOn c V := by
    have hd : ∀ i, ContinuousOn (fun x => fderiv ℝ (fun y => A y i) x) V := fun i =>
      (hA i).continuousOn_fderiv_of_isOpen V.isOpen (by simp)
    have hAc : ∀ i, ContinuousOn (fun x => A x i) V := fun i => (hA i).continuousOn
    have h1 : ContinuousOn (fun x => ∑ i, fderiv ℝ (fun y => A y i) x (axis i)) V :=
      continuousOn_finsetSum _ fun i _ => (hd i).clm_apply continuousOn_const
    have h2 : ContinuousOn (fun x => ∑ i, A x i * A x i) V :=
      continuousOn_finsetSum _ fun i _ => (hAc i).mul (hAc i)
    exact ((continuousOn_const.mul h1).add h2).neg
  refine LocalCalderon.weakUCP n V hV (fun _ => 1) (fun _ _ => 0) c ⟨?_, ?_⟩ ?_ ?_ a Da _ h2 ?_
    O hO hne hOV h0
  · intro i k
    exact contDiffOn_const
  · intro x _
    exact Matrix.PosDef.one
  · intro i
    exact contDiffOn_const
  · intro K hKV hKc
    have hKm : MeasurableSet K := hKc.isClosed.measurableSet
    have hc' := hcc.mono hKV
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hc'
    haveI : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    exact MemLp.of_bound (hc'.aestronglyMeasurable hKm) C
      ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => hC x hx))
  · filter_upwards [heq, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    simp only [ndOp, conn_D2_apply hx]
    simp only [Matrix.one_apply, apply_ite (Complex.ofReal), Complex.ofReal_one,
      Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, c, zero_mul, Finset.sum_const_zero, add_zero]
    simp only [mul_assoc, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, sq]
    ring

end LocalCalderon.Thm21