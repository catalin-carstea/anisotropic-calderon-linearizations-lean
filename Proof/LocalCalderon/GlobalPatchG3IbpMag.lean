module

public import Proof.LocalCalderon.GlobalPatchG3Ibp
import Mathlib

/-! # G3: the very weak equation from the weak form, in Euclidean coordinates -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal Distributions

section IbpMag

variable {n : ℕ} [NeZero n]

theorem GP.integral_split {a b : Fin n → E n → ℂ} {c : E n → ℂ} (ha : ∀ j, Integrable (a j))
    (hb : ∀ j, Integrable (b j)) (hc : Integrable c) :
    ∫ x, (∑ j, a j x + Complex.I * ∑ j, b j x + c x) =
      (∑ j, ∫ x, a j x) + Complex.I * (∑ j, ∫ x, b j x) + ∫ x, c x := by
  have h1 : Integrable (fun x => ∑ j, a j x) := integrable_finsetSum _ fun j _ => ha j
  have h2 : Integrable (fun x => Complex.I * ∑ j, b j x) :=
    (integrable_finsetSum _ fun j _ => hb j).const_mul _
  have h12 : Integrable (fun x => ∑ j, a j x + Complex.I * ∑ j, b j x) := h1.add h2
  rw [integral_add h12 hc, integral_add h1 h2, integral_finsetSum _ fun j _ => ha j,
    integral_const_mul, integral_finsetSum _ fun j _ => hb j]

theorem GP.ibp_magOp (U : Opens (E n)) {g : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg : SmoothElliptic (U : Set (E n)) g) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U) {q : E n → ℂ} {w : E n → ℂ}
    {D : Fin n → E n → ℂ}
    (hD : ∀ k, TauCeti.HasWeakLineDerivOn volume U w (D k) (axis k))
    (hw : LocallyIntegrableOn w U volume)
    (hqw : LocallyIntegrableOn (fun x => q x * w x) U volume)
    {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    ∫ x, w x * (Thm21.magOp g A q).appT ψ x =
      ∫ x, ((∑ j, ∑ k, ((Thm21.Dg g x j k : ℝ) : ℂ) * (D j x + Complex.I * A x j * w x) *
        (fderiv ℝ ψ x (axis k) - Complex.I * A x k * ψ x)) +
        (Thm21.Jg g x : ℂ) * q x * w x * ψ x) := by
  have hUo : IsOpen (U : Set (E n)) := U.isOpen
  set K := tsupport ψ with hK
  have hKU : K ⊆ (U : Set (E n)) := hs
  -- vanishing off the support
  have hψ0 : ∀ z ∉ K, ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hdψ0 : ∀ z ∉ K, fderiv ℝ ψ z = 0 := fun z hz => by
    have : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
    rw [this.fderiv_eq]; simp
  have hA' : ∀ i, ContDiffOn ℝ ∞ (fun x => (fun z i => -A z i) x i) U := fun i => (hA i).neg
  -- the vector field `T j`
  set T : Fin n → E n → ℂ := fun j z => ∑ k, ((Thm21.Dg g z j k : ℝ) : ℂ) *
    (Thm21.d1 ψ k z + Complex.I * (-A z k) * ψ z) with hT
  have hTc : ∀ j, ContDiffOn ℝ ∞ (T j) U := fun j =>
    ContDiffOn.sum fun k _ => (Thm21.contDiffOn_Dg_cplx hg j k).mul
      ((Thm21.IH.contDiff_d1_top hψ k).contDiffOn.add
        ((contDiffOn_const.mul (hA k).neg).mul hψ.contDiffOn))
  have hT0 : ∀ j, ∀ z ∉ K, T j z = 0 := fun j z hz => by
    simp [hT, Thm21.d1, hdψ0 z hz, hψ0 z hz]
  have hBc : ∀ j, ContDiffOn ℝ ∞ (fun z => A z j * T j z) U := fun j => (hA j).mul (hTc j)
  have hB0 : ∀ j, ∀ z ∉ K, A z j * T j z = 0 := fun j z hz => by rw [hT0 j z hz, mul_zero]
  have hJc : ContDiffOn ℝ ∞ (fun z => (Thm21.Jg g z : ℂ) * ψ z) U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (Thm21.contDiffOn_Jg hg)).mul hψ.contDiffOn
  have hJ0 : ∀ z ∉ K, (Thm21.Jg g z : ℂ) * ψ z = 0 := fun z hz => by rw [hψ0 z hz, mul_zero]
  have hKc : IsCompact K := hc
  have hTTall := fun j => GP.contDiff_indicator hUo hKc hKU (hTc j) (hT0 j)
  have hBBall := fun j => GP.contDiff_indicator hUo hKc hKU (hBc j) (hB0 j)
  obtain ⟨hJJ, hJJc, hJJs⟩ := GP.contDiff_indicator hUo hKc hKU hJc hJ0
  set TT : Fin n → E n → ℂ := fun j => (U : Set (E n)).indicator (T j) with hTTdef
  set BB : Fin n → E n → ℂ := fun j => (U : Set (E n)).indicator (fun z => A z j * T j z) with hBBdef
  set JJ : E n → ℂ := (U : Set (E n)).indicator (fun z => (Thm21.Jg g z : ℂ) * ψ z) with hJJdef
  -- pointwise expression of the transpose
  have I1 : ∀ x, (Thm21.magOp g A q).appT ψ x =
      -∑ j, fderiv ℝ (TT j) x (axis j) + Complex.I * ∑ j, BB j x + JJ x * q x := by
    intro x
    by_cases hx : x ∈ (U : Set (E n))
    · rw [GP.appT_magOp hUo hg hA q hψ hx,
        Thm21.magOp_app_eq (U : Set (E n)) hUo g hg (fun z i => -A z i) hA' q ψ hψ.contDiffOn x hx]
      have hev : ∀ j, T j =ᶠ[𝓝 x] TT j := fun j => by
        filter_upwards [hUo.mem_nhds hx] with y hy using (Set.indicator_of_mem hy (T j)).symm
      have e1 : ∀ j, Thm21.d1 (fun z => ∑ k, (Thm21.Dg g z j k : ℂ) *
          (Thm21.d1 ψ k z + Complex.I * (-A z k) * ψ z)) j x = fderiv ℝ (TT j) x (axis j) := fun j =>
        Thm21.d1_congr_eventually (hev j) j
      simp only [e1]
      have hB : ∀ j, BB j x = A x j * T j x := fun j => Set.indicator_of_mem hx _
      have hJ : JJ x = (Thm21.Jg g x : ℂ) * ψ x := Set.indicator_of_mem hx _
      have hsum : ∑ j, (fderiv ℝ (TT j) x (axis j) + Complex.I * (-A x j) *
          ∑ k, ((Thm21.Dg g x j k : ℝ) : ℂ) * (Thm21.d1 ψ k x + Complex.I * (-A x k) * ψ x)) =
          ∑ j, fderiv ℝ (TT j) x (axis j) - Complex.I * ∑ j, A x j * T j x := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : T j x = ∑ k, ((Thm21.Dg g x j k : ℝ) : ℂ) *
            (Thm21.d1 ψ k x + Complex.I * (-A x k) * ψ x) := rfl
        rw [← this]; ring
      simp only [hB, hJ]
      rw [hsum]
      ring
    · have hxK : x ∉ K := fun h => hx (hKU h)
      rw [Thm21.appT_eq_zero_of_not_mem_tsupport _ hxK]
      have h1 : ∀ j, fderiv ℝ (TT j) x (axis j) = 0 := fun j => by
        have : TT j =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp
          (fun h => hxK ((hTTall j).2.2 h))
        rw [this.fderiv_eq]; simp
      have h2 : ∀ j, BB j x = 0 := fun j => image_eq_zero_of_notMem_tsupport
        (fun h => hxK ((hBBall j).2.2 h))
      have h3 : JJ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hJJs h))
      simp [h1, h2, h3]
  have hTTi : ∀ j, Integrable (fun x => TT j x * D j x) := fun j =>
    GP.integrable_mul_cts (hD j).locallyIntegrableOn_deriv (hTTall j).1.continuous
      (hTTall j).2.1 ((hTTall j).2.2.trans hKU)
  have hBBi : ∀ j, Integrable (fun x => BB j x * w x) := fun j =>
    GP.integrable_mul_cts hw (hBBall j).1.continuous (hBBall j).2.1 ((hBBall j).2.2.trans hKU)
  have hJJi : Integrable (fun x => JJ x * (q x * w x)) :=
    GP.integrable_mul_cts hqw hJJ.continuous hJJc (hJJs.trans hKU)
  have hFi : ∀ j, Integrable (fun x => -(fderiv ℝ (TT j) x (axis j) * w x)) := fun j => by
    refine (GP.integrable_mul_cts hw ?_ ?_ ?_).neg
    · exact ((hTTall j).1.continuous_fderiv (by simp)).clm_apply continuous_const
    · exact ((hTTall j).2.1).fderiv_apply ℝ (axis j)
    · exact (tsupport_fderiv_apply_subset ℝ (axis j)).trans ((hTTall j).2.2.trans hKU)
  have I2 : ∀ x, w x * (Thm21.magOp g A q).appT ψ x =
      ∑ j, (-(fderiv ℝ (TT j) x (axis j) * w x)) + Complex.I * ∑ j, BB j x * w x +
        JJ x * (q x * w x) := by
    intro x
    rw [I1 x, Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; ring
  have key : ∫ x, w x * (Thm21.magOp g A q).appT ψ x =
      (∑ j, ∫ x, TT j x * D j x) + Complex.I * (∑ j, ∫ x, BB j x * w x) +
        ∫ x, JJ x * (q x * w x) := by
    simp_rw [I2]
    rw [GP.integral_split hFi hBBi hJJi]
    congr 2
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_neg, GP.weak_ibp_complex (hD j) (hTTall j).1 (hTTall j).2.1
        ((hTTall j).2.2.trans hKU), neg_neg]
  rw [key]
  have I3 : ∀ x, (∑ j, ∑ k, ((Thm21.Dg g x j k : ℝ) : ℂ) * (D j x + Complex.I * A x j * w x) *
        (fderiv ℝ ψ x (axis k) - Complex.I * A x k * ψ x)) +
        (Thm21.Jg g x : ℂ) * q x * w x * ψ x =
      ∑ j, TT j x * D j x + Complex.I * ∑ j, BB j x * w x + JJ x * (q x * w x) := by
    intro x
    by_cases hx : x ∈ (U : Set (E n))
    · have hB : ∀ j, BB j x = A x j * T j x := fun j => Set.indicator_of_mem hx _
      have hTx : ∀ j, TT j x = T j x := fun j => Set.indicator_of_mem hx _
      have hJ : JJ x = (Thm21.Jg g x : ℂ) * ψ x := Set.indicator_of_mem hx _
      simp only [hB, hTx, hJ]
      have hj : ∀ j, ∑ k, ((Thm21.Dg g x j k : ℝ) : ℂ) * (D j x + Complex.I * A x j * w x) *
          (fderiv ℝ ψ x (axis k) - Complex.I * A x k * ψ x) =
          T j x * D j x + Complex.I * (A x j * T j x * w x) := fun j => by
        have : T j x = ∑ k, ((Thm21.Dg g x j k : ℝ) : ℂ) *
            (Thm21.d1 ψ k x + Complex.I * (-A x k) * ψ x) := rfl
        rw [this]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Thm21.d1]; ring
      simp only [hj, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hS : ∑ j, A x j * T j x * w x = ∑ j, A x j * T j x * w x := rfl
      ring
    · have hxK : x ∉ K := fun h => hx (hKU h)
      have h1 : ∀ j, TT j x = 0 := fun j => image_eq_zero_of_notMem_tsupport
        (fun h => hxK ((hTTall j).2.2 h))
      have h2 : ∀ j, BB j x = 0 := fun j => image_eq_zero_of_notMem_tsupport
        (fun h => hxK ((hBBall j).2.2 h))
      have h3 : JJ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxK (hJJs h))
      simp [h1, h2, h3, hψ0 x hxK, hdψ0 x hxK]
  simp_rw [I3]
  rw [GP.integral_split hTTi hBBi hJJi]

end IbpMag

end LocalCalderon.Global
