module

public import Proof.LocalCalderon.CollarF2CaseI
import Proof.LocalCalderon.ENodeE3MassB
import Mathlib

public section

namespace LocalCalderon.Thm21.Geom

open Set Filter MeasureTheory LocalCalderon.Thm21
open scoped BigOperators ContDiff Topology

variable {n : ℕ}
noncomputable section

/-- Principal tensor difference for the balanced source. -/
@[expose] def caseITensor (D : Fin 2 → E n → Matrix (Fin n) (Fin n) ℂ)
    (y : E n) (i k : Fin n) : ℂ :=
  D 1 y i k - D 0 y i k

/-- First-order coefficient difference after expanding the two divergences. -/
@[expose] def caseIDrift (D : Fin 2 → E n → Matrix (Fin n) (Fin n) ℂ)
    (b : Fin 2 → E n → Fin n → ℂ) (y : E n) (i : Fin n) : ℂ :=
  (balancedOp (D 1) (b 1)).b y i - (balancedOp (D 0) (b 0)).b y i

theorem caseI_balanced_source_eq
    (D : Fin 2 → E n → Matrix (Fin n) (Fin n) ℂ)
    (b : Fin 2 → E n → Fin n → ℂ) (φ : E n → ℂ) (y : E n) :
    (balancedOp (D 1) (b 1)).app φ y - (balancedOp (D 0) (b 0)).app φ y =
      -(∑ i, ∑ k, caseITensor D y i k * (fderiv ℝ (fderiv ℝ φ) y) (axis i) (axis k)) +
        ∑ i, caseIDrift D b y i * d1 φ i y := by
  simp only [Op.app, Op.jet, balancedOp, caseITensor, caseIDrift,
    d1, sub_mul, Finset.sum_sub_distrib, zero_mul, add_zero]
  ring

theorem CaseI.source_eq (F : CaseI n) (φ : E n → ℂ) (y : E n) :
    F.S.B φ y =
      -(∑ i, ∑ k, caseITensor F.D y i k * (fderiv ℝ (fderiv ℝ φ) y) (axis i) (axis k)) +
        ∑ i, caseIDrift F.D F.bb y i * d1 φ i y := by
  rw [F.B_eq, F.L₁_eq, F.L₂_eq]
  exact caseI_balanced_source_eq F.D F.bb φ y

theorem CaseI.tensor_norm_sum_le (F : CaseI n) (y : E n) :
    (∑ i, ∑ k, ‖caseITensor F.D y i k‖) ≤ F.Jr y := by
  unfold Jr caseITensor
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)))
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    le_add_of_nonneg_right (norm_nonneg _)

theorem CaseI.drift_smooth (F : CaseI n) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun y => caseIDrift F.D F.bb y i) F.S.C.Ω := by
  have hs (j : Fin 2) : ContDiffOn ℝ ∞
      (fun y => (balancedOp (F.D j) (F.bb j)).b y i) F.S.C.Ω := by
    exact (ContDiffOn.sum fun k _ =>
      PU.contDiffOn_d1 F.S.C.Ω.isOpen (F.smooth.1 j k i) k).neg.add (F.smooth.2.1 j i)
  exact (hs 1).sub (hs 0)

theorem CaseI.source_form (F : CaseI n) :
    F.S.BForm (fun y => caseITensor F.D y) (caseIDrift F.D F.bb) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Filter.EventuallyEq.rfl⟩
  · intro φ hφ y
    simp only [Pi.zero_apply, zero_mul, add_zero]
    rw [F.source_eq]
    simp only [PU.d2_eq_fderiv (hφ.contDiffAt.of_le (by simp))]
  · intro i k K hKU hK
    exact e3_memLp_contOn ((F.smooth.1 1 i k).continuousOn.sub
      (F.smooth.1 0 i k).continuousOn) hK hKU
  · intro i K hKU hK
    exact e3_memLp_contOn (F.drift_smooth i).continuousOn hK hKU
  · intro K hKU hK
    exact e3_memLp_contOn continuousOn_const hK hKU
  · intro i k
    filter_upwards [ae_restrict_mem F.S.C.W_open.measurableSet] with y hy
    simp [caseITensor, (F.agreeW y hy).1]
  · intro i
    filter_upwards [ae_restrict_mem F.S.C.W_open.measurableSet] with y hy
    have hder (k : Fin n) :
        d1 (fun z => F.D 1 z k i) k y = d1 (fun z => F.D 0 z k i) k y := by
      have hEq : (fun z => F.D 1 z k i) =ᶠ[𝓝 y] (fun z => F.D 0 z k i) := by
        filter_upwards [F.S.C.W_open.mem_nhds hy] with z hz
        rw [(F.agreeW z hz).1]
      unfold d1
      rw [hEq.fderiv_eq]
    simp [caseIDrift, balancedOp, hder, (F.agreeW y hy).2]

theorem CaseI.drift_mul_frame (F : CaseI n) {y : E n} (hy : y ∈ F.S.C.Ω)
    (l : Fin n) :
    (∑ i, caseIDrift F.D F.bb y i * d1 (F.U 1 l) i y) =
      (∑ i, ∑ k, caseITensor F.D y i k *
        (fderiv ℝ (fderiv ℝ (F.U 1 l)) y) (axis i) (axis k)) -
      F.S.L₁.app (fun z => F.U 1 l z - F.U 0 l z) y := by
  have ha := F.source_eq (F.U 1 l) y
  rw [F.B_eq, F.L₂_eq, F.Ueq 1 l y hy, zero_sub] at ha
  have hb : F.S.L₁.app (fun z => F.U 1 l z - F.U 0 l z) y =
      F.S.L₁.app (F.U 1 l) y - F.S.L₁.app (F.U 0 l) y := by
    have hsm (j : Fin 2) : ContDiffAt ℝ ∞ (F.U j l) y :=
      (F.smooth.2.2.1 j l).contDiffAt (F.S.C.Ω.isOpen.mem_nhds hy)
    have hdd (j : Fin 2) : DifferentiableAt ℝ (fderiv ℝ (F.U j l)) y :=
      ((hsm j).fderiv_right (m := (1 : WithTop ℕ∞)) (by simp)).differentiableAt (by simp)
    have heq : fderiv ℝ (fun z => F.U 1 l z - F.U 0 l z) =ᶠ[𝓝 y]
        (fun z => fderiv ℝ (F.U 1 l) z - fderiv ℝ (F.U 0 l) z) := by
      filter_upwards [F.S.C.Ω.isOpen.mem_nhds hy] with z hz
      exact fderiv_sub
        (((F.smooth.2.2.1 1 l).contDiffAt (F.S.C.Ω.isOpen.mem_nhds hz)).differentiableAt (by simp))
        (((F.smooth.2.2.1 0 l).contDiffAt (F.S.C.Ω.isOpen.mem_nhds hz)).differentiableAt (by simp))
    simp only [Op.app, Op.jet]
    rw [heq.fderiv_eq]
    have hder : fderiv ℝ (fun z => fderiv ℝ (F.U 1 l) z - fderiv ℝ (F.U 0 l) z) y =
        fderiv ℝ (fderiv ℝ (F.U 1 l)) y - fderiv ℝ (fderiv ℝ (F.U 0 l)) y :=
      fderiv_sub (hdd 1) (hdd 0)
    rw [hder, heq.eq_of_nhds]
    have h₂ (i k : Fin n) :
        ((fderiv ℝ (fderiv ℝ (F.U 1 l)) y - fderiv ℝ (fderiv ℝ (F.U 0 l)) y) (axis i)) (axis k) =
        ((fderiv ℝ (fderiv ℝ (F.U 1 l)) y) (axis i)) (axis k) -
        ((fderiv ℝ (fderiv ℝ (F.U 0 l)) y) (axis i)) (axis k) := rfl
    have h₁ (i : Fin n) :
        (fderiv ℝ (F.U 1 l) y - fderiv ℝ (F.U 0 l) y) (axis i) =
        (fderiv ℝ (F.U 1 l) y) (axis i) - (fderiv ℝ (F.U 0 l) y) (axis i) := rfl
    simp only [h₂, h₁, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [F.L₁_eq, F.Ueq 0 l y hy, sub_zero] at hb
  rw [F.L₁_eq, hb]
  rw [F.L₁_eq] at ha
  linear_combination -ha

theorem CaseI.drift_eq_of_tensor_frame_agree (F : CaseI n)
    {W : Set (E n)} (hW : IsOpen W) (hWΩ : W ⊆ F.S.C.Ω)
    (hD : ∀ y ∈ W, F.D 0 y = F.D 1 y)
    (hU : ∀ l y, y ∈ W → F.U 0 l y = F.U 1 l y)
    (hinj : ∀ y ∈ W, Function.Injective (fun b : Fin n → ℂ =>
      fun l : Fin n => ∑ i, b i * d1 (F.U 1 l) i y))
    {y : E n} (hy : y ∈ W) : F.bb 0 y = F.bb 1 y := by
  have hT (i k : Fin n) : caseITensor F.D y i k = 0 := by
    simp [caseITensor, hD y hy]
  have hL (l : Fin n) : F.S.L₁.app (fun z => F.U 1 l z - F.U 0 l z) y = 0 := by
    have h : (fun z => F.U 1 l z - F.U 0 l z) =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) := by
      filter_upwards [hW.mem_nhds hy] with z hz
      exact sub_eq_zero.mpr (hU l z hz).symm
    have h₁ := h.fderiv_eq (𝕜 := ℝ)
    have h₂ := (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    unfold Op.app Op.jet
    rw [h₁, h₂]
    change _ + _ + F.S.L₁.c y * (F.U 1 l y - F.U 0 l y) = 0
    rw [← hU l y hy]
    simp
  have hδ : (fun i => caseIDrift F.D F.bb y i) = 0 := by
    apply hinj y hy
    funext l
    change (∑ i, caseIDrift F.D F.bb y i * d1 (F.U 1 l) i y) = _
    rw [F.drift_mul_frame (hWΩ hy)]
    simp [hT, hL]
  funext i
  have hieq (k : Fin n) :
      d1 (fun z => F.D 1 z k i) k y = d1 (fun z => F.D 0 z k i) k y := by
    have he : (fun z => F.D 1 z k i) =ᶠ[𝓝 y] (fun z => F.D 0 z k i) := by
      filter_upwards [hW.mem_nhds hy] with z hz
      rw [hD z hz]
    unfold d1
    rw [he.fderiv_eq]
  have hi := congrFun hδ i
  simp only [caseIDrift, balancedOp, hieq, Pi.zero_apply] at hi
  linear_combination -hi

theorem CaseI.bsize_of_drift (F : CaseI n) {M : ℝ}
    (hM : ∀ y ∈ F.S.C.Y, ∑ i, ‖caseIDrift F.D F.bb y i‖ ≤ M * F.Jr y) :
    F.S.BSize (1 + M) F.Jc := by
  refine ⟨fun y => caseITensor F.D y, caseIDrift F.D F.bb, 0, F.source_form, ?_⟩
  intro y hy
  have hJ : 0 ≤ F.Jr y := (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => norm_nonneg _))).trans (F.tensor_norm_sum_le y)
  rw [Jc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ]
  simp only [Pi.zero_apply, norm_zero, add_zero, add_mul, one_mul]
  exact add_le_add (F.tensor_norm_sum_le y) (hM y hy)

theorem caseI_balanced_difference_norm_le
    (D : Fin 2 → E n → Matrix (Fin n) (Fin n) ℂ)
    (b : Fin 2 → E n → Fin n → ℂ) {B Q R : ℝ} {y : E n} {u : E n → ℂ}
    (hB : 0 ≤ B)
    (hQ : (∑ i, ∑ k, ‖caseITensor D y i k‖) ≤ Q)
    (hR : (∑ i, ‖caseIDrift D b y i‖) ≤ R)
    (hG₁ : ∀ i, ‖d1 u i y‖ ≤ B)
    (hG₂ : ∀ i k, ‖(fderiv ℝ (fderiv ℝ u) y)
      (axis i) (axis k)‖ ≤ B) :
    ‖(balancedOp (D 1) (b 1)).app u y - (balancedOp (D 0) (b 0)).app u y‖ ≤ (Q + R) * B := by
  rw [caseI_balanced_source_eq]
  have h₂ : ‖∑ i, ∑ k, caseITensor D y i k *
      (fderiv ℝ (fderiv ℝ u) y) (axis i) (axis k)‖
      ≤ (∑ i, ∑ k, ‖caseITensor D y i k‖) * B := by
    simp only [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hG₂ i k) (norm_nonneg _)
  have h₁ : ‖∑ i, caseIDrift D b y i * d1 u i y‖
      ≤ (∑ i, ‖caseIDrift D b y i‖) * B := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hG₁ i) (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  calc
    _ ≤ ((∑ i, ∑ k, ‖caseITensor D y i k‖) +
        (∑ i, ‖caseIDrift D b y i‖)) * B := by
      rw [add_mul]
      exact add_le_add h₂ h₁
    _ ≤ (Q + R) * B := by
      exact mul_le_mul_of_nonneg_right (add_le_add hQ hR) hB


theorem caseI_frame_sum_le {A : Matrix (Fin n) (Fin n) ℂ} {b : Fin n → ℂ} {ε : ℝ}
    (hε : (n : ℝ) * ε ≤ 1 / 2)
    (hA : ∀ i l, ‖A l i - (if i = l then 1 else 0 : ℂ)‖ ≤ ε) :
    (∑ i, ‖b i‖) ≤ 2 * ∑ l, ‖∑ i, b i * A l i‖ := by
  let S := ∑ i, ‖b i‖
  let R := ∑ l, ‖∑ i, b i * A l i‖
  have h (l : Fin n) : ‖b l‖ ≤ ‖∑ i, b i * A l i‖ + ε * S := by
    have hE : (∑ i, b i * A l i) - b l =
        ∑ i, b i * (A l i - (if i = l then 1 else 0 : ℂ)) := by
      simp [mul_sub, Finset.sum_sub_distrib, mul_ite]
    have hN : ‖(∑ i, b i * A l i) - b l‖ ≤ ε * S := by
      rw [hE, show ε * S = ∑ i, ε * ‖b i‖ by simp [S, Finset.mul_sum]]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hA i l) (norm_nonneg _)
    calc
      ‖b l‖ = ‖(∑ i, b i * A l i) - ((∑ i, b i * A l i) - b l)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖∑ i, b i * A l i‖ + ‖(∑ i, b i * A l i) - b l‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl hN
  have hSUM : S ≤ R + ((n : ℝ) * ε) * S := by
    have hM := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h l
    simpa [S, R, Finset.sum_add_distrib, Finset.sum_const, mul_assoc] using hM
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have h' := hSUM.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hε hS))
  change S ≤ 2 * R
  linarith

end
end LocalCalderon.Thm21.Geom
