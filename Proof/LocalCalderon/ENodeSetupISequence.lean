module

public import Proof.LocalCalderon.ENodeSetupIChart
public import Proof.LocalCalderon.ENodeC8WeakScale
import Proof.LocalCalderon.Thm21LeavesMag
import Proof.LocalCalderon.Thm21CrossOps
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.Thm21LeavesRadius
import Proof.LocalCalderon.ENodeE7Contact
import Proof.LocalCalderon.ENodeE7Calc
import Proof.LocalCalderon.CollarD4Affine
import Proof.LocalCalderon.ENodeSetupIIITransition
import Proof.LocalCalderon.CollarD5SweepOrder
import Proof.LocalCalderon.CollarCurvCalc
import Proof.LocalCalderon.ENodeE1Mask
public import Proof.LocalCalderon.ENodeC8Cross
public import Proof.LocalCalderon.ENodeC8CrossLevelPlan
import Proof.LocalCalderon.Thm21CarlemanSmooth
import Proof.LocalCalderon.Thm21Carleman
import Proof.LocalCalderon.PropGermInterp
import Proof.LocalCalderon.InteriorH2Reg
import Proof.LocalCalderon.InteriorH2Loc1
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.ENodeC8ScaledInterp
import Proof.LocalCalderon.InhomTransfer
import Mathlib

public section

namespace LocalCalderon.Thm21.Geom

open Set Filter TopologicalSpace LocalCalderon.Thm21 C8
open scoped ContDiff Topology Asymptotics Matrix

variable {n : ℕ}

/-- The balanced expression under an affine dilation, with one power of the scale
on the prescribed divergence-free field. -/
theorem caseI_balanced_atScale {U : Opens (E n)}
    {D : E n → Matrix (Fin n) (Fin n) ℂ}
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun x => D x i k) U)
    (b : E n → Fin n → ℂ) (a : E n) (r : ℝ) {z : E n}
    (hz : GB.affine a r z ∈ U) :
    let Ld := balancedOp (D ∘ GB.affine a r)
      (fun x i => (r : ℂ) * b (GB.affine a r x) i)
    let L := opAtScale (balancedOp D b) a r
    Ld.a z = L.a z ∧ Ld.b z = L.b z ∧ Ld.c z = L.c z := by
  have hd (i k : Fin n) :
      d1 (fun x => D (GB.affine a r x) i k) i z =
        (r : ℂ) * d1 (fun x => D x i k) i (GB.affine a r z) :=
    d1_affine (((hD i k).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)) i
  refine ⟨rfl, funext fun k => ?_, ?_⟩
  · simp only [balancedOp, opAtScale, Function.comp_apply, hd, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    ring
  · simp [balancedOp, opAtScale]

private theorem caseI_d1_affine {f : E n → ℂ} {a z : E n} {r : ℝ} (hr : r ≠ 0) (i : Fin n) :
    d1 (f ∘ GB.affine a r) i z = (r : ℂ) * d1 f i (GB.affine a r z) := by
  by_cases hf : DifferentiableAt ℝ f (GB.affine a r z)
  · exact d1_affine hf i
  · have hdf : ¬ DifferentiableAt ℝ (f ∘ GB.affine a r) z := by
      intro h
      apply hf
      let ainv := GB.affine (C8.inverseCentre a r) r⁻¹
      have hleft : ainv (GB.affine a r z) = z := C8.affine_inverse_left a hr z
      have hright (x : E n) : GB.affine a r (ainv x) = x := C8.affine_inverse_right a hr x
      have h' : DifferentiableAt ℝ (f ∘ GB.affine a r) (ainv (GB.affine a r z)) := by rw [hleft]; exact h
      have hh := h'.comp (GB.affine a r z)
        ((GB.affine_contDiff (C8.inverseCentre a r) r⁻¹).differentiable (by simp) _)
      have he : (f ∘ GB.affine a r) ∘ ainv = f := funext fun x => congrArg f (hright x)
      exact he ▸ hh
    simp [d1, fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hdf]

/-- Global equality of expressions under a nonzero affine dilation. This
also covers arbitrary extensions of the coefficients outside the root chart. -/
theorem caseI_balanced_eq_atScale (D : E n → Matrix (Fin n) (Fin n) ℂ)
    (b : E n → Fin n → ℂ) (a : E n) {r : ℝ} (hr : r ≠ 0) :
    balancedOp (D ∘ GB.affine a r) (fun x i => (r : ℂ) * b (GB.affine a r x) i) =
      opAtScale (balancedOp D b) a r := by
  unfold balancedOp opAtScale
  congr
  · funext z k
    have h (i : Fin n) :
        d1 (fun x => D (GB.affine a r x) i k) i z =
          (r : ℂ) * d1 (fun x => D x i k) i (GB.affine a r z) := caseI_d1_affine (f := fun x => D x i k) (a := a) (z := z) hr i
    change -(∑ i, d1 (fun x => D (GB.affine a r x) i k) i z) +
      (r : ℂ) * b (GB.affine a r z) k =
      (r : ℂ) * (-(∑ i, d1 (fun x => D x i k) i (GB.affine a r z)) + b (GB.affine a r z) k)
    simp only [h, ← Finset.mul_sum]
    ring
  · funext z
    change 0 = (r : ℂ)^2 * 0
    ring

theorem caseI_div_free_atScale {U : Opens (E n)} {b : E n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U)
    (hdiv : ∀ x ∈ U, ∑ i, d1 (fun z => b z i) i x = 0)
    (a : E n) (r : ℝ) {z : E n} (hz : GB.affine a r z ∈ U) :
    ∑ i, d1 (fun x => (r : ℂ) * b (GB.affine a r x) i) i z = 0 := by
  have hd (i : Fin n) :
      d1 (fun x => (r : ℂ) * b (GB.affine a r x) i) i z =
        (r : ℂ) ^ 2 * d1 (fun x => b x i) i (GB.affine a r z) := by
    have h := ((hb i).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
    rw [d1_const_mul]
    change (r : ℂ) * d1 ((fun x => b x i) ∘ GB.affine a r) i z = _
    rw [d1_affine h i, Complex.real_smul]
    ring
  simp only [hd, ← Finset.mul_sum, hdiv _ hz, mul_zero]

theorem caseI_balanced_frames_atScale {U : Opens (E n)}
    {D : E n → Matrix (Fin n) (Fin n) ℂ}
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun x => D x i k) U)
    {b : E n → Fin n → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U)
    {u v : E n → ℂ} (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U)
    (hU : ∀ x ∈ U, (balancedOp D b).app u x = 0)
    (hV : ∀ x ∈ U, (balancedOp D b).appT v x = 0)
    (a : E n) (r : ℝ) {z : E n} (hz : GB.affine a r z ∈ U) :
    let Ld := balancedOp (D ∘ GB.affine a r)
      (fun x i => (r : ℂ) * b (GB.affine a r x) i)
    Ld.app (fun x => (r : ℂ)⁻¹ * u (GB.affine a r x)) z = 0 ∧
      Ld.appT (fun x => (r : ℂ)⁻¹ * v (GB.affine a r x)) z = 0 := by
  let L := balancedOp D b
  let A := GB.affine a r
  let Ld := balancedOp (D ∘ A) (fun x i => (r : ℂ) * b (A x) i)
  let La := opAtScale L a r
  change Ld.app (fun x => (r : ℂ)⁻¹ * u (A x)) z = 0 ∧
    Ld.appT (fun x => (r : ℂ)⁻¹ * v (A x)) z = 0
  have hMap : ∀ᶠ x in 𝓝 z, A x ∈ U :=
    (GB.affine_contDiff a r).continuous.continuousAt.eventually_mem (U.isOpen.mem_nhds hz)
  have hda (i k : Fin n) : (fun x => Ld.a x i k * v (A x)) =ᶠ[𝓝 z]
      (fun x => La.a x i k * v (A x)) := Filter.Eventually.of_forall fun _ => rfl
  have hdb (i : Fin n) : (fun x => Ld.b x i * v (A x)) =ᶠ[𝓝 z]
      (fun x => La.b x i * v (A x)) := by
    filter_upwards [hMap] with x hx
    have he := (caseI_balanced_atScale hD b a r hx).2.1
    change Ld.b x = La.b x at he
    rw [he]
  have he := caseI_balanced_atScale hD b a r hz
  constructor
  · rw [Thm21.Cross.app_cmul]
    have he' : Ld.app (u ∘ A) z = La.app (u ∘ A) z := by
      unfold Op.app Op.jet
      rw [he.1, he.2.1, he.2.2]
    change ((r : ℂ)⁻¹ * Ld.app (u ∘ A) z) = 0
    rw [he', opAtScale_app ((hu.contDiffAt (U.isOpen.mem_nhds hz)).of_le (by simp)),
      hU _ hz, mul_zero, mul_zero]
  · rw [Thm21.Cross.appT_cmul]
    have he' : Ld.appT (v ∘ A) z = La.appT (v ∘ A) z := by
      have ha (i k : Fin n) :
          d2 (fun x => Ld.a x i k * v (A x)) i k z =
            d2 (fun x => La.a x i k * v (A x)) i k z :=
        congrArg (fun L' : E n →L[ℝ] ℂ => L' (axis i))
          (((hda i k).fderiv (𝕜 := ℝ)).fun_comp (fun L' => L' (axis k))).fderiv_eq
      have hb' (i : Fin n) :
          d1 (fun x => Ld.b x i * v (A x)) i z =
            d1 (fun x => La.b x i * v (A x)) i z :=
        congrArg (fun L' : E n →L[ℝ] ℂ => L' (axis i)) (hdb i).fderiv_eq
      have hc : Ld.c z = La.c z := he.2.2
      unfold Op.appT
      simp only [Function.comp_apply, ha, hb', hc]
    have hd (i : Fin n) : ContDiffOn ℝ ∞ (fun x => L.b x i) U :=
      (ContDiffOn.sum fun k _ => PU.contDiffOn_d1 U.isOpen (hD k i) k).neg.add (hb i)
    change ((r : ℂ)⁻¹ * Ld.appT (v ∘ A) z) = 0
    rw [he', opAtScale_appT
      (fun i k => ((hD i k).contDiffAt (U.isOpen.mem_nhds hz)).of_le (by simp))
      (fun i => ((hd i).contDiffAt (U.isOpen.mem_nhds hz)).differentiableAt (by simp))
      ((hv.contDiffAt (U.isOpen.mem_nhds hz)).of_le (by simp)), hV _ hz, mul_zero, mul_zero]

@[expose] noncomputable def caseI_frameMatrix (U : Fin n → E n → ℂ) (y : E n) :
    Matrix (Fin n) (Fin n) ℂ := fun l i => d1 (U l) i y

@[expose] noncomputable def caseI_frameField
    (U : Fin n → E n → ℂ) (v : E n → Fin n → ℂ) (i : Fin n) (y : E n) : ℂ :=
  ((caseI_frameMatrix U y)⁻¹).mulVec (v y) i

theorem caseI_frameField_spec (U : Fin n → E n → ℂ) (v : E n → Fin n → ℂ)
    {y : E n} (h : (caseI_frameMatrix U y).det ≠ 0) (l : Fin n) :
    ∑ i, caseI_frameField U v i y * d1 (U l) i y = v y l := by
  have he := congrFun (Matrix.mulVec_mulVec (v y) (caseI_frameMatrix U y)
    (caseI_frameMatrix U y)⁻¹) l
  rw [Matrix.mul_nonsing_inv _ (Ne.isUnit h), Matrix.one_mulVec] at he
  simpa only [caseI_frameField, caseI_frameMatrix, Matrix.mulVec, dotProduct, mul_comm] using he

private theorem caseI_matrix_det_smooth {U : Set (E n)} {A : E n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i k, ContDiffOn ℝ ∞ (fun x => A x i k) U) :
    ContDiffOn ℝ ∞ (fun x => (A x).det) U := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  suffices ∀ s : Finset (Fin n), ContDiffOn ℝ ∞ (fun x => ∏ i ∈ s, A x (σ i) i) U from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using contDiffOn_const
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hA (σ i) i).mul ih

theorem caseI_frameMatrix_smooth {O : Opens (E n)} {U : Fin n → E n → ℂ}
    (hU : ∀ l, ContDiffOn ℝ ∞ (U l) O) (l i : Fin n) :
    ContDiffOn ℝ ∞ (fun y => caseI_frameMatrix U y l i) O :=
  PU.contDiffOn_d1 O.isOpen (hU l) i

theorem caseI_frameMatrix_det_smooth {O : Opens (E n)} {U : Fin n → E n → ℂ}
    (hU : ∀ l, ContDiffOn ℝ ∞ (U l) O) :
    ContDiffOn ℝ ∞ (fun y => (caseI_frameMatrix U y).det) O :=
  caseI_matrix_det_smooth (caseI_frameMatrix_smooth hU)

theorem caseI_frameField_smooth {O : Opens (E n)} {U : Fin n → E n → ℂ}
    (hU : ∀ l, ContDiffOn ℝ ∞ (U l) O)
    (hdet : ∀ y ∈ O, (caseI_frameMatrix U y).det ≠ 0)
    {v : E n → Fin n → ℂ} (hv : ∀ i, ContDiffOn ℝ ∞ (fun y => v y i) O) (i : Fin n) :
    ContDiffOn ℝ ∞ (caseI_frameField U v i) O := by
  have hAdj (k : Fin n) :
      ContDiffOn ℝ ∞ (fun x => (caseI_frameMatrix U x).adjugate i k) O := by
    simp only [Matrix.adjugate_apply]
    apply caseI_matrix_det_smooth
    intro a l
    by_cases hk : a = k
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hk]
      exact caseI_frameMatrix_smooth hU a l
  have hInv (k : Fin n) :
      ContDiffOn ℝ ∞ (fun x => ((caseI_frameMatrix U x)⁻¹) i k) O := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact ((caseI_frameMatrix_det_smooth hU).inv hdet).mul (hAdj k)
  change ContDiffOn ℝ ∞ (fun x => ∑ k, ((caseI_frameMatrix U x)⁻¹) i k * v x k) (O : Set (E n))
  exact ContDiffOn.sum fun k _ => (hInv k).mul (hv k)

theorem caseI_frameMatrix_atScale (U : Fin n → E n → ℂ)
    (a : E n) {r : ℝ} (hr : r ≠ 0) (z : E n) :
    caseI_frameMatrix (fun l x => (r : ℂ)⁻¹ * U l (GB.affine a r x)) z =
      caseI_frameMatrix U (GB.affine a r z) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  ext l i
  change d1 (fun x => (r : ℂ)⁻¹ * U l (GB.affine a r x)) i z = d1 (U l) i (GB.affine a r z)
  rw [d1_const_mul]
  change (r : ℂ)⁻¹ * d1 ((U l) ∘ GB.affine a r) i z = _
  rw [caseI_d1_affine hr i, ← mul_assoc, inv_mul_cancel₀ hr', one_mul]

theorem caseI_frame_det_near_zero {O : Opens (E n)} (h0 : (0 : E n) ∈ O)
    {U : Fin n → E n → ℂ} (hU : ∀ l, ContDiffOn ℝ ∞ (U l) O)
    (hframe : ∀ l i, d1 (U l) i 0 = if l = i then 1 else 0) :
    ∀ᶠ x in 𝓝 (0 : E n), (caseI_frameMatrix U x).det ≠ 0 := by
  have hM : caseI_frameMatrix U 0 = 1 := by
    ext l i
    simp [caseI_frameMatrix, hframe, Matrix.one_apply]
  have hcont := ((caseI_frameMatrix_det_smooth hU).contDiffAt (O.isOpen.mem_nhds h0)).continuousAt
  apply hcont.eventually_ne
  simp [hM]

theorem caseI_frameMatrix_injective (U : Fin n → E n → ℂ) {y : E n}
    (h : (caseI_frameMatrix U y).det ≠ 0) :
    Function.Injective (fun b : Fin n → ℂ => fun l : Fin n => ∑ i, b i * d1 (U l) i y) := by
  let A := caseI_frameMatrix U y
  intro u v hUV
  have he : A.mulVec u = A.mulVec v := by
    funext l
    simpa only [A, caseI_frameMatrix, Matrix.mulVec, dotProduct, mul_comm] using congrFun hUV l
  have hMul := congrArg ((A⁻¹).mulVec) he
  have hi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit h)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, Matrix.one_mulVec] at hMul
  exact hMul

private theorem CaseI.Jr_zero_data (F : CaseI n) {y : E n} (hJ : F.Jr y = 0) :
    F.D 0 y = F.D 1 y ∧ ∀ l, F.U 0 l y = F.U 1 l y := by
  constructor
  · ext i k
    have hnorm : ‖caseITensor F.D y i k‖ ≤ F.Jr y :=
      (Finset.single_le_sum (fun k _ => norm_nonneg (caseITensor F.D y i k)) (Finset.mem_univ k)).trans
        ((Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun k _ =>
          norm_nonneg (caseITensor F.D y i k)) (Finset.mem_univ i)).trans (F.tensor_norm_sum_le y))
    have h0 := norm_eq_zero.mp (le_antisymm (hJ ▸ hnorm) (norm_nonneg _))
    exact (sub_eq_zero.mp h0).symm
  · intro l
    have hnorm : ‖iteratedFDeriv ℝ 0 (fun z => F.U 1 l z - F.U 0 l z) y‖ ≤ F.Jr y := by
      unfold CaseI.Jr
      apply le_trans _ (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)))
      apply le_trans _ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
        add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ l))
      have hk : 0 ∈ Finset.range 4 := by decide
      apply le_trans _ (Finset.single_le_sum (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hk)
      exact le_add_of_nonneg_right (norm_nonneg _)
    rw [norm_iteratedFDeriv_zero] at hnorm
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith [hJ]) (norm_nonneg _)))).symm

/-- If scale choice stops at zero for a positive collar power, the balanced
coefficients already coincide on a neighbourhood of the collar centre. -/
theorem CaseI.germ_of_scale_zero (F : CaseI n)
    (hC : F.S.C.StdFacts) {m : ℕ} (hm : 0 < m)
    (hframe : ∀ y ∈ F.S.C.Ω, (caseI_frameMatrix (F.U 1) y).det ≠ 0)
    (h : ∀ y ∈ F.S.C.Y, F.Jr y ≤ rS m 0 (F.S.C.t y) ^ (((n : ℝ) + 1) / 2)) :
    ∃ V ∈ 𝓝 (0 : E n), ∀ y ∈ V, F.D 0 y = F.D 1 y ∧ F.bb 0 y = F.bb 1 y := by
  let C := F.S.C
  have hy0 : (0 : E n) ∈ C.Y₀ := C.Yh_sub C.zero_mem
  have hy0Y : (0 : E n) ∈ C.Y := interior_subset (C.Y₀_sub (subset_closure hy0))
  have hΩc : (0 : E n) ∈ C.Ωc := by
    rw [C.Y_def] at hy0Y
    exact hy0Y.1
  have ht₀ : C.ψ 0 < C.t₀ := by rw [hC.psi0]; exact C.t₀_pos
  have ht : ∀ᶠ y in 𝓝 (0 : E n), C.ψ y < C.t₀ :=
    ((C.ψ_smooth.contDiffAt (C.Ωc.isOpen.mem_nhds hΩc)).continuousAt.eventually_lt
      continuousAt_const ht₀)
  have hN : {y : E n | y ∈ C.Y₀ ∧ C.ψ y < C.t₀} ∈ 𝓝 (0 : E n) :=
    Filter.inter_mem (C.Y₀_open.mem_nhds hy0) ht
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hN
  let V := Metric.ball (0 : E n) r
  have hY : V ⊆ C.Y := fun _ hz => interior_subset (C.Y₀_sub (subset_closure (hR hz).1))
  have hJ (y) (hy : y ∈ V) : F.Jr y = 0 := by
    have ht' : C.t y ≤ 0 := sub_nonpos.mpr (hR hy).2.le
    have hR0 : rS m 0 (C.t y) = 0 := by
      simp [rS, max_eq_right ht', zero_pow hm.ne']
    have hle := h y (hY hy)
    rw [hR0, Real.zero_rpow (by positivity)] at hle
    exact le_antisymm hle (E7.Jr_nonneg F y)
  have hg (y) (hy : y ∈ V) := F.Jr_zero_data (hJ y hy)
  have hVΩ : V ⊆ C.Ω := hY.trans fun _ hz => C.Y_sub_Ω hz
  refine ⟨V, Metric.ball_mem_nhds _ hr, fun y hy => ⟨(hg y hy).1, ?_⟩⟩
  exact F.drift_eq_of_tensor_frame_agree Metric.isOpen_ball hVΩ
    (fun x hx => (hg x hx).1) (fun l x hx => (hg x hx).2 l)
    (fun x hx => caseI_frameMatrix_injective _ (hframe x (hVΩ hx))) hy

theorem caseI_germ_of_affine {r : ℝ} (hr : 0 < r)
    {D : Fin 2 → E n → Matrix (Fin n) (Fin n) ℂ} {b : Fin 2 → E n → Fin n → ℂ}
    {V : Set (E n)} (hV : V ∈ 𝓝 (0 : E n))
    (h : ∀ x ∈ V, D 0 (r • x) = D 1 (r • x) ∧
      ((r : ℂ) • b 0 (r • x)) = (r : ℂ) • b 1 (r • x)) :
    ∃ W ∈ 𝓝 (0 : E n), ∀ x ∈ W, D 0 x = D 1 x ∧ b 0 x = b 1 x := by
  let W := (fun x : E n => r⁻¹ • x) ⁻¹' V
  have hW : W ∈ 𝓝 (0 : E n) := by
    have he : ContinuousAt (fun x : E n => r⁻¹ • x) 0 :=
      (continuous_id.const_smul r⁻¹).continuousAt
    exact he.preimage_mem_nhds (by simpa using hV)
  refine ⟨W, hW, fun x hx => ?_⟩
  have he : r • r⁻¹ • x = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  obtain ⟨hD, hb⟩ := h (r⁻¹ • x) hx
  rw [he] at hD hb
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  exact ⟨hD, (smul_right_injective _ hr') hb⟩

private theorem caseI_eventually_scaled_ball {R : ℝ} (hR : 0 ≤ R)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hlim : Tendsto r atTop (𝓝 0))
    {S : Set (E n)} (hS : S ∈ 𝓝 (0 : E n)) :
    ∀ᶠ j in atTop, ∀ x : E n, ‖x‖ ≤ R → r j • x ∈ S := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [hlim.eventually_lt_const (div_pos hδ (by linarith : 0 < R + 1))] with j hj
  intro x hx
  apply hsub
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr j).le]
  have he := (lt_div_iff₀ (by linarith : 0 < R + 1)).mp hj
  exact (mul_le_mul_of_nonneg_left hx (hr j).le).trans_lt (by nlinarith [hr j])

theorem caseI_scaled_jet_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Opens V} {f : V → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (c : ℂ)
    {x : V} (hx : r • x ∈ U) :
    ‖iteratedFDeriv ℝ k (fun y => c * f (r • y)) x‖ ≤
      ‖c‖ * (r ^ k * ‖iteratedFDeriv ℝ k f (r • x)‖) := by
  have hd : ContDiffAt ℝ (k : ℕ∞ω) f (r • x) :=
    ((hf.contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp))
  have ha : ContDiffAt ℝ (k : ℕ∞ω) (fun y : V => r • y) x :=
    (r • ContinuousLinearMap.id ℝ (V)).contDiff.contDiffAt
  have hh : ContDiffAt ℝ (k : ℕ∞ω) (fun y : V => f (r • y)) x := hd.comp x ha
  change ‖iteratedFDeriv ℝ k (fun y => c • f (r • y)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' hh, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [zero_add] using D4Local.norm_iteratedFDeriv_affine_le
    U.isOpen k (hf.of_le (by simp)) (0 : V) hr (by rw [zero_add]; exact hx)

private theorem caseI_jet_bound_near_zero {U : Opens (E n)} {f : E n → ℂ}
    (h0 : (0 : E n) ∈ U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ∃ B > 0, ∀ᶠ x in 𝓝 (0 : E n), x ∈ U ∧ ‖iteratedFDeriv ℝ k f x‖ ≤ B := by
  let B := ‖iteratedFDeriv ℝ k f (0 : E n)‖ + 1
  have hcont := (((hf.contDiffAt (U.isOpen.mem_nhds h0)).iteratedFDeriv_right
    (m := 0) (i := k) (by simp)).continuousAt).norm
  have hl : ‖iteratedFDeriv ℝ k f (0 : E n)‖ < B := by dsimp [B]; linarith
  refine ⟨B, (norm_nonneg _).trans_lt hl, ?_⟩
  filter_upwards [U.isOpen.mem_nhds h0, hcont.eventually_lt continuousAt_const hl] with x hx hh
  exact ⟨hx, hh.le⟩

theorem caseI_value_scaled_eventually {U : Opens (E n)} {f : E n → ℂ}
    (h0 : (0 : E n) ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = 0)
    {R : ℝ} (hR : 0 ≤ R) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hlim : Tendsto r atTop (𝓝 0))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x : E n, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun y => f (r j • y)) x‖ ≤ ε := by
  cases k with
  | zero =>
    have hd := (hf.contDiffAt (U.isOpen.mem_nhds h0)).continuousAt.norm
    have he : ∀ᶠ x in 𝓝 (0 : E n), ‖f x‖ < ε :=
      hd.eventually_lt continuousAt_const (by simpa [hf0] using hε)
    filter_upwards [caseI_eventually_scaled_ball hR hr hlim he] with j hj
    intro x hx
    simpa [norm_iteratedFDeriv_zero] using (hj x hx).le
  | succ k =>
    obtain ⟨B, hB, he⟩ := caseI_jet_bound_near_zero h0 hf (k + 1)
    filter_upwards [caseI_eventually_scaled_ball hR hr hlim he,
      hlim.eventually_lt_const (lt_min one_pos (div_pos hε hB))] with j hj hj'
    intro x hx
    obtain ⟨hU, hB'⟩ := hj x hx
    have he' : r j * B ≤ ε := (le_div_iff₀ hB).mp (hj'.le.trans (min_le_right _ _))
    have hr' : (r j)^k ≤ 1 := pow_le_one₀ (hr j).le (hj'.le.trans (min_le_left _ _))
    have hB'' : 0 ≤ B := hB.le
    have hin := caseI_scaled_jet_le hf (k + 1) (hr j).le 1 hU
    simp only [one_mul, norm_one] at hin
    calc
      _ ≤ (r j)^(k+1) * ‖iteratedFDeriv ℝ (k+1) f (r j • x)‖ := hin
      _ ≤ r j * B := by
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hr').trans hB') (hr j).le
      _ ≤ _ := he'

theorem caseI_drift_scaled_eventually {U : Opens (E n)} {f : E n → ℂ}
    (h0 : (0 : E n) ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    {R : ℝ} (hR : 0 ≤ R) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hlim : Tendsto r atTop (𝓝 0))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x : E n, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun y => (r j : ℂ) * f (r j • y)) x‖ ≤ ε := by
  obtain ⟨B, hB, he⟩ := caseI_jet_bound_near_zero h0 hf k
  filter_upwards [caseI_eventually_scaled_ball hR hr hlim he,
    hlim.eventually_lt_const (lt_min one_pos (div_pos hε hB))] with j hj hj'
  intro x hx
  obtain ⟨hU, hB'⟩ := hj x hx
  have he' : r j * B ≤ ε := (le_div_iff₀ hB).mp (hj'.le.trans (min_le_right _ _))
  have hr' : (r j)^k ≤ 1 := pow_le_one₀ (hr j).le (hj'.le.trans (min_le_left _ _))
  have hin := caseI_scaled_jet_le hf k (hr j).le (r j : ℂ) hU
  rw [Complex.norm_real, Real.norm_of_nonneg (hr j).le] at hin
  exact hin.trans ((mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) hr').trans hB') (hr j).le).trans he')

theorem caseI_frame_scaled_eventually {U : Opens (E n)} {f : E n → ℂ}
    (h0 : (0 : E n) ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = 0)
    (hdf0 : fderiv ℝ f 0 = 0)
    {R : ℝ} (hR : 0 ≤ R) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hlim : Tendsto r atTop (𝓝 0))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x : E n, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun y => (r j : ℂ)⁻¹ * f (r j • y)) x‖ ≤ ε := by
  by_cases hk : k = 0
  · subst k
    have hd := ((hf.contDiffAt (U.isOpen.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    have h₀ : f =o[𝓝 (0 : E n)] fun x => x := by simpa [hf0, hdf0] using hd.isLittleO
    have h₁ := h₀.def (div_pos hε (by linarith : 0 < R+1))
    filter_upwards [caseI_eventually_scaled_ball hR hr hlim h₁] with j hj
    intro x hx
    have h₂ := hj x hx
    have hρ : 0 < r j := hr j
    rw [norm_iteratedFDeriv_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    rw [norm_smul, Real.norm_of_nonneg hρ.le] at h₂
    have hh := mul_le_mul_of_nonneg_left h₂ (inv_nonneg.mpr hρ.le)
    refine hh.trans ?_
    rw [show (r j)⁻¹ * (ε / (R + 1) * (r j * ‖x‖)) = ε / (R + 1) * ‖x‖ by
      field_simp [hρ.ne']]
    exact (mul_le_mul_of_nonneg_left (hx.trans (by linarith)) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by linarith : R + 1 ≠ 0))
  · have hReduce (j : ℕ) (x : E n) (hx : r j • x ∈ U) :
        ‖iteratedFDeriv ℝ k (fun y => (r j : ℂ)⁻¹ * f (r j • y)) x‖ ≤
          (r j)^(k-1) * ‖iteratedFDeriv ℝ k f (r j • x)‖ := by
      have hin := caseI_scaled_jet_le hf k (hr j).le (r j : ℂ)⁻¹ hx
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hr j).le] at hin
      have hpow : (r j)^k = r j * (r j)^(k-1) := by
        conv_lhs => rw [show k = 1 + (k-1) by omega, pow_add, pow_one]
      rw [hpow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hr j).ne', one_mul] at hin
      exact hin
    by_cases hk' : k = 1
    · subst k
      have hc := (((hf.contDiffAt (U.isOpen.mem_nhds h0)).iteratedFDeriv_right
        (m := 0) (i := 1) (by simp)).continuousAt).norm
      have h0' : ‖iteratedFDeriv ℝ 1 f (0 : E n)‖ < ε := by
        rw [norm_iteratedFDeriv_one, hdf0, norm_zero]
        exact hε
      have he : ∀ᶠ y in 𝓝 (0 : E n), y ∈ U ∧ ‖iteratedFDeriv ℝ 1 f y‖ < ε :=
        Filter.inter_mem (U.isOpen.mem_nhds h0) (hc.eventually_lt continuousAt_const h0')
      filter_upwards [caseI_eventually_scaled_ball hR hr hlim he] with j hj
      intro x hx
      obtain ⟨hU, hε'⟩ := hj x hx
      exact (hReduce j x hU).trans (by simpa using hε'.le)
    · obtain ⟨B, hB, he⟩ := caseI_jet_bound_near_zero h0 hf k
      filter_upwards [caseI_eventually_scaled_ball hR hr hlim he,
        hlim.eventually_lt_const (lt_min one_pos (div_pos hε hB))] with j hj hj'
      intro x hx
      obtain ⟨hU, hB'⟩ := hj x hx
      have he' : r j * B ≤ ε := (le_div_iff₀ hB).mp (hj'.le.trans (min_le_right _ _))
      have hr' : (r j)^(k-2) ≤ 1 := pow_le_one₀ (hr j).le (hj'.le.trans (min_le_left _ _))
      have hp : (r j)^(k-1) = r j * (r j)^(k-2) := by
        rw [show k - 1 = 1 + (k - 2) by omega, pow_add, pow_one]
      apply (hReduce j x hU).trans _
      rw [hp, mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) hr').trans hB') (hr j).le).trans he'

private theorem caseI_frame_centre_fderiv (l : Fin n) {u : E n → ℂ}
    (hu : DifferentiableAt ℝ u 0)
    (h : ∀ i, d1 u i 0 = if l = i then 1 else 0) :
    fderiv ℝ (fun x => u x - (x l : ℂ)) 0 = 0 := by
  let L : E n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) l)
  have hd : fderiv ℝ (fun x => u x - (x l : ℂ)) 0 = fderiv ℝ u 0 - L := by
    have hd' := fderiv_sub hu (L.differentiableAt : DifferentiableAt ℝ (fun x : E n => (x l : ℂ)) 0)
    change fderiv ℝ (u - ⇑L) 0 = _
    rw [hd']
    congr 1
    exact L.fderiv
  rw [hd]
  apply ContinuousLinearMap.ext
  intro x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hb (i : Fin n) : b i = axis i := by
    simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, axis]
  have ha (i : Fin n) : (fderiv ℝ u 0 - L) (axis i) = 0 := by
    change d1 u i 0 - (axis i l : ℂ) = 0
    rw [h]
    simp [axis, eq_comm]
    split_ifs <;> simp_all
  conv_lhs => rw [← b.sum_repr x, map_sum]
  simp only [map_smul, hb, ha, smul_zero, Finset.sum_const_zero]
  rfl

private theorem caseI_frame_scaled_difference_eventually {U : Opens (E n)} {f : E n → ℂ}
    (h0 : (0 : E n) ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hf0 : f 0 = 0)
    (l : Fin n) (hdf0 : ∀ i, d1 f i 0 = if l = i then 1 else 0)
    {R : ℝ} (hR : 0 ≤ R) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hlim : Tendsto r atTop (𝓝 0))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x : E n, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun y => (r j : ℂ)⁻¹ * f (r j • y) - (y l : ℂ)) x‖ ≤ ε := by
  let L : E n →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) l)
  have hSub : ContDiffOn ℝ ∞ (fun y => f y - (y l : ℂ)) U := hf.sub L.contDiff.contDiffOn
  have hdf := caseI_frame_centre_fderiv l
    ((hf.contDiffAt (U.isOpen.mem_nhds h0)).differentiableAt (by simp)) hdf0
  have h0' : f 0 - ((0 : E n) l : ℂ) = 0 := by simp [hf0]
  filter_upwards [caseI_frame_scaled_eventually h0 hSub h0' hdf hR hr hlim k hε] with j hj
  intro x hx
  have he : (fun y => (r j : ℂ)⁻¹ * f (r j • y) - (y l : ℂ)) =
      fun y => (r j : ℂ)⁻¹ * (f (r j • y) - ((r j • y) l : ℂ)) := by
    funext y
    rw [show (r j • y) l = r j * y l from rfl, Complex.ofReal_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hr j).ne'), one_mul]
  rw [he]
  exact hj x hx

/-- Scalar dilation of the actual balanced coefficients and normalized frames
converges to the flat coefficients and coordinate frames in every jet. -/
theorem caseI_conv_atScale (Fs : ℕ → CaseI n)
    {O : Opens (E n)} (h0 : (0 : E n) ∈ O) {D : Fin 2 → E n → Matrix (Fin n) (Fin n) ℂ}
    (hD : ∀ j i k, ContDiffOn ℝ ∞ (fun x => D j x i k) O) (hD0 : ∀ j, D j 0 = 1)
    {b : Fin 2 → E n → Fin n → ℂ} (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) O)
    {U V : Fin 2 → Fin n → E n → ℂ}
    (hU : ∀ j l, ContDiffOn ℝ ∞ (U j l) O) (hV : ∀ j l, ContDiffOn ℝ ∞ (V j l) O)
    (hU0 : ∀ j l, U j l 0 = 0 ∧ ∀ i, d1 (U j l) i 0 = if l = i then 1 else 0)
    (hV0 : ∀ j l, V j l 0 = 0 ∧ ∀ i, d1 (V j l) i 0 = if l = i then 1 else 0)
    {R : ℝ} (hR : 0 ≤ R) (hΩ : ∀ j x, x ∈ (Fs j).S.C.Ω → ‖x‖ ≤ R)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hlim : Tendsto r atTop (𝓝 0))
    (hDs : ∀ j a, (Fs j).D a = fun x => D a (r j • x))
    (hbs : ∀ j a, (Fs j).bb a = fun x i => (r j : ℂ) * b a (r j • x) i)
    (hUs : ∀ j a l, (Fs j).U a l = fun x => (r j : ℂ)⁻¹ * U a l (r j • x))
    (hVs : ∀ j a l, (Fs j).V a l = fun x => (r j : ℂ)⁻¹ * V a l (r j • x)) :
    CaseI.Conv Fs := by
  intro k ε hε
  have hD' : ∀ᶠ j in atTop, ∀ a i q, ∀ x : E n, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun y => D a (r j • y) i q - if i = q then (1 : ℂ) else 0) x‖ ≤ ε := by
    simp only [Filter.eventually_all]
    intro a i q
    exact caseI_value_scaled_eventually h0 ((hD a i q).sub contDiffOn_const)
      (by simp [hD0, Matrix.one_apply]) hR hr hlim k hε
  have hb' : ∀ᶠ j in atTop, ∀ a i, ∀ x : E n, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun y => (r j : ℂ) * b a (r j • y) i) x‖ ≤ ε := by
    simp only [Filter.eventually_all]
    exact fun a i => caseI_drift_scaled_eventually h0 (hb a i) hR hr hlim k hε
  have hU' : ∀ᶠ j in atTop, ∀ a i, ∀ x : E n, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun y => (r j : ℂ)⁻¹ * U a i (r j • y) - (y i : ℂ)) x‖ ≤ ε := by
    simp only [Filter.eventually_all]
    exact fun a i => caseI_frame_scaled_difference_eventually h0 (hU a i) (hU0 a i).1 i
      (hU0 a i).2 hR hr hlim k hε
  have hV' : ∀ᶠ j in atTop, ∀ a i, ∀ x : E n, ‖x‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun y => (r j : ℂ)⁻¹ * V a i (r j • y) - (y i : ℂ)) x‖ ≤ ε := by
    simp only [Filter.eventually_all]
    exact fun a i => caseI_frame_scaled_difference_eventually h0 (hV a i) (hV0 a i).1 i
      (hV0 a i).2 hR hr hlim k hε
  filter_upwards [hD', hb', hU', hV'] with j hjD hjb hjU hjV
  intro x hx
  obtain hR' := hΩ j x hx
  exact ⟨fun a i q => by rw [hDs j a]; exact hjD a i q x hR',
    fun a i => by rw [hbs j a]; exact hjb a i x hR',
    fun a i => by rw [hUs j a i]; exact hjU a i x hR',
    fun a i => by rw [hVs j a i]; exact hjV a i x hR'⟩

private theorem caseI_clm_ext_axis {u v : E n →L[ℝ] ℂ}
    (h : ∀ i : Fin n, u (axis i) = v (axis i)) : u = v := by
  apply ContinuousLinearMap.ext
  intro x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hb (i : Fin n) : b i = axis i := by
    simp [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, axis]
  rw [← b.sum_repr x, map_sum, map_sum]
  simp only [map_smul, hb, h]

theorem caseI_det_ne_zero_of_close {A : Matrix (Fin n) (Fin n) ℂ} {ε : ℝ}
    (hε : (n : ℝ) * ε ≤ 1 / 2)
    (hA : ∀ i l, ‖A l i - (if i = l then 1 else 0 : ℂ)‖ ≤ ε) :
    A.det ≠ 0 := by
  have hinj : Function.Injective A.mulVec := by
    intro u v huv
    have hz : A.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have h : (∑ i, ‖(u - v) i‖) ≤ 2 * ∑ l, ‖∑ i, (u - v) i * A l i‖ :=
      caseI_frame_sum_le hε hA
    have hh (l : Fin n) : (∑ i, (u - v) i * A l i) = 0 := by
      simpa only [Matrix.mulVec, dotProduct, mul_comm, Pi.zero_apply] using congrFun hz l
    simp only [hh, norm_zero, Finset.sum_const_zero, mul_zero] at h
    funext i
    have hi : ‖(u - v) i‖ ≤ 0 :=
      (Finset.single_le_sum (fun k _ => norm_nonneg ((u - v) k)) (Finset.mem_univ i)).trans h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hi (norm_nonneg _)))
  exact (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

set_option maxHeartbeats 850000 in
theorem caseI_jetFamily_of_close (C : Collar n) {U : Fin n → E n → ℂ}
    (hU : ∀ l, ContDiffOn ℝ ∞ (U l) C.Ω) {M ε : ℝ}
    (hM : 1 ≤ M) (hε : (n : ℝ) * ε ≤ 1 / 2)
    (hUbd : ∀ l x, x ∈ C.Ω → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (U l) x‖ ≤ M)
    (hFrame : ∀ x ∈ C.Ω, ∀ i l, ‖d1 (U l) i x - (if i = l then 1 else 0 : ℂ)‖ ≤ ε) :
    C.JetFamily 1 (max M (1 + 2 * n * (1 + M))) (Fin.cons (fun _ => 1) U) := by
  let Cf := max M (1 + 2 * n * (1 + M))
  constructor
  · refine Fin.cases ?_ (fun l => ?_)
    · refine ⟨contDiffOn_const, fun x hx j hj => ?_⟩
      by_cases he : j = 0
      · subst j
        simpa only [Fin.cons_zero, norm_iteratedFDeriv_zero, norm_one] using
          hM.trans (le_max_left M (1 + 2 * n * (1 + M)))
      · simp only [Fin.cons_zero, iteratedFDeriv_const_of_ne he]
        rw [show ((0 : E n → E n [×j]→L[ℝ] ℂ) x) = 0 from rfl, norm_zero]
        exact (zero_le_one.trans hM).trans (le_max_left _ _)
    · exact ⟨(hU l).of_le (by simp), fun x hx j hj => (hUbd l x hx j hj).trans (le_max_left _ _)⟩
  · intro z hz c₀ c₁
    let A : Matrix (Fin n) (Fin n) ℂ := fun i l => d1 (U l) i z
    let w : Fin n → ℂ := fun i => c₁ (axis i)
    let b := (A⁻¹).mulVec w
    have hA (i l : Fin n) : ‖A l i - (if i = l then 1 else 0 : ℂ)‖ ≤ ε := by
      simpa [A, eq_comm] using hFrame z hz l i
    have hdet : A.det ≠ 0 := caseI_det_ne_zero_of_close hε hA
    have hAw : A.mulVec b = w := by
      dsimp only [b]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec]
    let a := c₀ - ∑ l, b l * U l z
    have hN (i : Fin n) : ‖(axis i : E n)‖ = 1 := by simp [axis, PiLp.norm_single]
    have hba : (∑ l, ‖b l‖) ≤ (2 * n) * ‖c₁‖ := by
      have hb := caseI_frame_sum_le (b := b) hε hA
      have he (l : Fin n) : (∑ i, b i * A l i) = w l := by
        simpa only [Matrix.mulVec, dotProduct, mul_comm] using congrFun hAw l
      simp only [he] at hb
      apply hb.trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ i : Fin n, ‖c₁‖ := Finset.sum_le_sum fun i _ => by
          simpa only [w, hN, mul_one] using c₁.le_opNorm (axis i)
        _ = _ := by simp
    have hVal (l : Fin n) : ‖U l z‖ ≤ M := by simpa [norm_iteratedFDeriv_zero] using hUbd l z hz 0 (by norm_num)
    have ha : ‖a‖ ≤ ‖c₀‖ + M * ∑ l, ‖b l‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hVal l) (norm_nonneg _)
    refine ⟨Fin.cons a b, ?_, ?_, fun _ => ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc
        _ ≤ ‖c₀‖ + (M + 1) * ∑ l, ‖b l‖ := by linarith [ha]
        _ ≤ ‖c₀‖ + (M + 1) * ((2*n) * ‖c₁‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hba (by linarith))
        _ ≤ Cf * (‖c₀‖ + ‖c₁‖) := by
          rw [mul_add]
          apply add_le_add
          · have hCf : 1 ≤ Cf := hM.trans (le_max_left _ _)
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hCf (norm_nonneg c₀)
          · have hCf : (M + 1) * (2 * n) ≤ Cf := by
              dsimp [Cf]
              refine le_trans ?_ (le_max_right _ _)
              linarith
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hCf (norm_nonneg c₁)
    · rw [Fin.sum_univ_succ]
      simp [a]
    · apply caseI_clm_ext_axis
      intro i
      let W : Fin (n + 1) → E n → ℂ := Fin.cons (fun _ => 1) U
      let coeff : Fin (n + 1) → ℂ := Fin.cons a b
      let f := fun x : E n => ∑ k : Fin (n + 1), coeff k * W k x
      have he : f = fun x => a + ∑ k, b k * U k x := by
        funext x
        unfold f W coeff
        rw [Fin.sum_univ_succ]
        simp
      change d1 f i z = _
      have hd (k : Fin n) : DifferentiableAt ℝ (fun x => b k * U k x) z :=
        (differentiableAt_const _).mul
          (((hU k).contDiffAt (C.Ω.isOpen.mem_nhds hz)).differentiableAt (by simp))
      rw [he, d1_add (f := fun _ => a) (g := fun x => ∑ k, b k * U k x)
        (differentiableAt_const _) (DifferentiableAt.fun_sum (u := Finset.univ) fun k _ => hd k)]
      rw [show d1 (fun _ : E n => a) i z = 0 by simp [d1], zero_add]
      rw [PU.d1_finsum Finset.univ (f := fun k x => b k * U k x)
        (fun k _ => (differentiableAt_const _).mul
          (((hU k).contDiffAt (C.Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)))]
      simp only [d1_const_mul]
      simpa only [Matrix.mulVec, dotProduct, A, w, mul_comm] using congrFun hAw i

private theorem caseI_jn_of_jet_le {u : E n → ℂ} {y : E n} {k : ℕ} {ε : ℝ}
    (h : ∀ a ≤ k, ‖iteratedFDeriv ℝ a u y‖ ≤ ε) : E7.jn k u y ≤ (k + 1 : ℕ) * ε := by
  unfold E7.jn
  calc
    _ ≤ ∑ _ ∈ Finset.range (k+1), ε := Finset.sum_le_sum fun a ha =>
      h a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    _ = _ := by simp

private theorem caseI_frame_close_jet {C : Collar n} {U : Fin n → E n → ℂ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) C.Ω) {R ε : ℝ}
    (hr : ∀ y ∈ C.Ω, ‖y‖ ≤ R)
    (h : ∀ y ∈ C.Ω, ∀ l, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun z => U l z - (z l : ℂ)) y‖ ≤ ε) :
    (∀ l y, y ∈ C.Ω → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (U l) y‖ ≤ 3 * ε + R + 1) ∧
      ∀ y ∈ C.Ω, ∀ i l, ‖d1 (U l) i y - (if i = l then 1 else 0 : ℂ)‖ ≤ ε := by
  have hd (l) {y : E n} (hy : y ∈ C.Ω) :
      ContDiffAt ℝ ∞ (fun z => U l z - (z l : ℂ)) y :=
    ((hU l).contDiffAt (C.Ω.isOpen.mem_nhds hy)).sub (E7.coordC l).contDiff.contDiffAt
  constructor
  · intro l y hy k hk
    have hEq : U l = fun z => (U l z - (z l : ℂ)) + (z l : ℂ) := funext fun z => (sub_add_cancel _ _).symm
    have hnorm := E7.norm_le_jn hk (U l) y
    refine hnorm.trans ?_
    rw [hEq]
    refine (E7.jn_add ((hd l hy).of_le (by simp)) ((E7.coordC l).contDiff.contDiffAt)).trans ?_
    have h₁ := caseI_jn_of_jet_le (h y hy l)
    have h₂ := (E7.jn_coord 2 l y).trans (by linarith [hr y hy] : ‖y‖ + 1 ≤ R+1)
    change E7.jn 2 (fun z => U l z - (z l : ℂ)) y + E7.jn 2 (fun z => (z l : ℂ)) y ≤ _
    norm_num at h₁
    linarith
  · intro y hy i l
    have ha : ‖(axis i : E n)‖ = 1 := by simp [axis, PiLp.norm_single]
    have he : d1 (fun z => U l z - (z l : ℂ)) i y =
        d1 (U l) i y - (if i = l then 1 else 0 : ℂ) := by
      rw [IH.d1_sub (((hU l).contDiffAt (C.Ω.isOpen.mem_nhds hy)).differentiableAt (by simp))
        (show DifferentiableAt ℝ (fun z : E n => (z l : ℂ)) y from (E7.coordC l).differentiableAt)]
      have hh := congrFun (E7.d1_coord_g l i) y
      exact congrArg (d1 (U l) i y - ·) hh
    rw [← he]
    apply le_trans ((fderiv ℝ (fun z => U l z - (z l : ℂ)) y).le_opNorm (axis i))
    rw [ha, mul_one, ← norm_iteratedFDeriv_one]
    exact h y hy l 1 (by norm_num)

theorem caseI_conv_frame_bounds (K : ℕ → ℝ) (hK : 0 < K 0) :
    ∃ Cf : ℝ, ∀ (Fs : ℕ → CaseI n), CaseI.Conv Fs → (∀ j, (Fs j).S.C.Bounded K) →
      ∀ᶠ j in atTop, (Fs j).S.C.JetFamily 1 Cf (Fs j).Vfam ∧ (Fs j).S.C.JetFamily 1 Cf (Fs j).Ufam := by
  let ε := (1 : ℝ) / (2 * (n+1))
  let M := 3 * ε + K 0 + 1
  have hε : 0 < ε := by positivity
  have hε' : (n : ℝ) * ε ≤ 1 / 2 := by
    dsimp [ε]
    field_simp [show 0 < (n : ℝ) + 1 by positivity]
    linarith
  have hM : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨max M (1 + 2 * n * (1 + M)), fun Fs hConv hKj => ?_⟩
  have he : ∀ᶠ j in atTop, ∀ k ∈ Finset.range 3, ∀ x ∈ (Fs j).S.C.Ω,
      (∀ a l, ‖iteratedFDeriv ℝ k
        (fun z => (Fs j).U a l z - (z l : ℂ)) x‖ ≤ ε) ∧
      (∀ a l, ‖iteratedFDeriv ℝ k
        (fun z => (Fs j).V a l z - (z l : ℂ)) x‖ ≤ ε) := by
    rw [Filter.eventually_all_finset]
    exact fun k _ => (hConv k ε hε).mono fun _ h x hx => (h x hx).2.2
  filter_upwards [he] with j hj
  have hr (y) (hy : y ∈ (Fs j).S.C.Ω) : ‖y‖ ≤ K 0 :=
    (mem_ball_zero_iff.mp ((hKj j).2.2.2.2.2.1 hy)).le
  obtain ⟨hU, hUf⟩ := caseI_frame_close_jet ((Fs j).smooth.2.2.1 1) hr
    (fun y hy l k hk => (hj k (Finset.mem_range.mpr (by omega)) y hy).1 1 l)
  obtain ⟨hV, hVf⟩ := caseI_frame_close_jet ((Fs j).smooth.2.2.2.1 0) hr
    (fun y hy l k hk => (hj k (Finset.mem_range.mpr (by omega)) y hy).2 0 l)
  exact ⟨caseI_jetFamily_of_close _ ((Fs j).smooth.2.2.2.1 0) hM hε' hV hVf,
    caseI_jetFamily_of_close _ ((Fs j).smooth.2.2.1 1) hM hε' hU hUf⟩

private theorem caseI_jn_difference {O : Opens (E n)} {u v w : E n → ℂ}
    (hu : ContDiffOn ℝ ∞ u O) (hv : ContDiffOn ℝ ∞ v O) (hw : ContDiffOn ℝ ∞ w O)
    (k : ℕ) {x : E n} (hx : x ∈ O) :
    E7.jn k (fun z => u z - v z) x ≤ E7.jn k (fun z => u z - w z) x + E7.jn k (fun z => v z - w z) x := by
  have hu' := ((hu.sub hw).contDiffAt (O.isOpen.mem_nhds hx)).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  have hv' := ((hv.sub hw).contDiffAt (O.isOpen.mem_nhds hx)).of_le (show (k : ℕ∞ω) ≤ ∞ by simp)
  have he : (fun z => u z - v z) = (fun z => (u z - w z) - (v z - w z)) := by
    funext z
    ring
  rw [he]
  exact E7.jn_sub hu' hv'

theorem caseI_conv_Jr_small (Fs : ℕ → CaseI n) (hConv : CaseI.Conv Fs) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ x ∈ (Fs j).S.C.Ω, (Fs j).Jr x ≤ η := by
  let B := 4 * (n : ℝ)^2 + 16 * n + 1
  let ε := η / B
  have hB : 0 < B := by positivity
  have hε : 0 < ε := div_pos hη hB
  have he : ∀ᶠ j in atTop, ∀ k ∈ Finset.range 4, ∀ x ∈ (Fs j).S.C.Ω,
      (∀ a i q, ‖iteratedFDeriv ℝ k
        (fun z => (Fs j).D a z i q - if i = q then (1 : ℂ) else 0) x‖ ≤ ε) ∧
      (∀ a l, ‖iteratedFDeriv ℝ k (fun z => (Fs j).U a l z - (z l : ℂ)) x‖ ≤ ε) ∧
      (∀ a l, ‖iteratedFDeriv ℝ k (fun z => (Fs j).V a l z - (z l : ℂ)) x‖ ≤ ε) := by
    rw [Filter.eventually_all_finset]
    exact fun k _ => (hConv k ε hε).mono fun _ h x hx => ⟨(h x hx).1, (h x hx).2.2⟩
  filter_upwards [he] with j hj
  intro x hx
  let F := Fs j
  have hD (i q : Fin n) : E7.jn 1 (fun z => F.D 1 z i q - F.D 0 z i q) x ≤ 4 * ε := by
    apply (caseI_jn_difference (w := fun _ => if i = q then 1 else 0)
      (F.smooth.1 1 i q) (F.smooth.1 0 i q) contDiffOn_const 1 hx).trans
    have hDb (a : Fin 2) := caseI_jn_of_jet_le (k := 1)
      (fun k hk => (hj k (Finset.mem_range.mpr (by omega)) x hx).1 a i q)
    norm_num at hDb
    dsimp only [F]
    linarith [hDb.1, hDb.2]
  have hU (l : Fin n) : E7.jn 3 (fun z => F.U 1 l z - F.U 0 l z) x ≤ 8 * ε := by
    apply (caseI_jn_difference (w := fun z => (z l : ℂ))
      (F.smooth.2.2.1 1 l) (F.smooth.2.2.1 0 l) ((E7.coordC l).contDiff.contDiffOn) 3 hx).trans
    have hUb (a : Fin 2) := caseI_jn_of_jet_le (k := 3)
      (fun k hk => (hj k (Finset.mem_range.mpr (by omega)) x hx).2.1 a l)
    norm_num at hUb
    dsimp only [F]
    linarith [hUb.1, hUb.2]
  have hV (l : Fin n) : E7.jn 3 (fun z => F.V 1 l z - F.V 0 l z) x ≤ 8 * ε := by
    apply (caseI_jn_difference (w := fun z => (z l : ℂ))
      (F.smooth.2.2.2.1 1 l) (F.smooth.2.2.2.1 0 l) ((E7.coordC l).contDiff.contDiffOn) 3 hx).trans
    have hVb (a : Fin 2) := caseI_jn_of_jet_le (k := 3)
      (fun k hk => (hj k (Finset.mem_range.mpr (by omega)) x hx).2.2 a l)
    norm_num at hVb
    dsimp only [F]
    linarith [hVb.1, hVb.2]
  change F.Jr x ≤ η
  rw [E7.Jr_eq]
  calc
    _ ≤ (∑ _i : Fin n, ∑ _k : Fin n, 4 * ε) + (∑ _l : Fin n, (8 * ε + 8 * ε)) :=
      add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hD i k)
        (Finset.sum_le_sum fun l _ => add_le_add (hU l) (hV l))
    _ ≤ B * ε := by simp [B, Finset.sum_const]; nlinarith
    _ = _ := mul_div_cancel₀ _ hB.ne'

theorem caseI_conv_Jone (Fs : ℕ → CaseI n) (hConv : CaseI.Conv Fs)
    (K : ℕ → ℝ) (hK : 0 < K 0) (hKj : ∀ j, (Fs j).S.C.Bounded K) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ y ∈ (Fs j).S.C.Y,
      (Fs j).Jr y ≤ rS m 1 ((Fs j).S.C.t y) ^ (((n : ℝ) + 1) / 2) := by
  let b := ((K 0)⁻¹ / 2)^m
  have hb : 0 < b := by positivity
  have hp : 0 < ((n : ℝ) + 1) / 2 := by positivity
  filter_upwards [caseI_conv_Jr_small Fs hConv (Real.rpow_pos_of_pos hb (((n : ℝ) + 1) / 2))] with j hj
  intro y hy
  refine (hj y ((Fs j).S.C.Y_sub_Ω hy)).trans (Real.rpow_le_rpow hb.le ?_ hp.le)
  have ht : -1 / 16 ≤ (Fs j).S.C.t y := by
    let C := (Fs j).S.C
    have hψ := (C.Y_def ▸ hy).2.2
    rw [abs_le] at hψ
    unfold Collar.t
    linarith [C.t₀_small, C.t₀_pos]
  have hsoft := half_lt_initial_softplus ht
  rw [show rS m 1 ((Fs j).S.C.t y) = wS 1 ((Fs j).S.C.t y)^m by simp [rS]]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_of_nonneg_right (hKj j).2.2.2.2.2.2.2.2.2.2.2.1 (by norm_num)).trans
      (by linarith [(Fs j).S.C.t₀_small])) _


open scoped Matrix.Norms.Elementwise in
theorem caseI_conv_tensor_close (Fs : ℕ → CaseI n) (hConv : CaseI.Conv Fs) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ (Fs j).S.C.Ω, ∀ a,
      (Fs j).D a x ∈ Metric.closedBall ((1 : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ) δ := by
  filter_upwards [hConv 0 δ hδ] with j hj
  intro x hx a
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (Matrix.norm_le_iff hδ.le).mpr fun i k => by
    have h := (hj x hx).1 a i k
    simpa [iteratedFDeriv_zero_eq_comp, Matrix.one_apply, eq_comm] using h

open scoped Matrix.Norms.Elementwise in
theorem CaseI.tensor_jet_bound (F : CaseI n) {x : E n} (hx : x ∈ F.S.C.Ω) :
    ‖(F.D 1 x - F.D 0 x : Fin n → Fin n → ℂ)‖ ≤ F.Jr x ∧
    ‖fderiv ℝ (fun (y : E n) (i k : Fin n) => F.D 1 y i k - F.D 0 y i k) x‖ ≤ F.Jr x := by
  have hterm (i k : Fin n) :
      ‖F.D 1 x i k - F.D 0 x i k‖ +
        ‖fderiv ℝ (fun z => F.D 1 z i k - F.D 0 z i k) x‖ ≤ F.Jr x := by
    unfold Jr
    have hpos (a b : Fin n) : 0 ≤ ‖F.D 1 x a b - F.D 0 x a b‖ +
        ‖fderiv ℝ (fun z => F.D 1 z a b - F.D 0 z a b) x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    exact (Finset.single_le_sum (fun b _ => hpos i b) (Finset.mem_univ k)).trans
      ((Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hpos a b) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun q _ => add_nonneg (norm_nonneg _) (norm_nonneg _))))
  have hJ : 0 ≤ F.Jr x := by
    unfold Jr
    exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨(Matrix.norm_le_iff hJ).mpr fun i k => ?_, ?_⟩
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hterm i k)
  · have hS := (caseI_matrix_contDiffOn (F.smooth.1 1)).sub (caseI_matrix_contDiffOn (F.smooth.1 0))
    exact caseI_matrix_fderiv_le ((hS.contDiffAt (F.S.C.Ω.isOpen.mem_nhds hx)).differentiableAt (by simp))
      hJ (fun i k => (le_add_of_nonneg_left (norm_nonneg _)).trans (hterm i k))


/-- The conformal multiplier for the inverse metric has a uniform first jet
on collars with a common coordinate and convexification bound. -/
theorem caseI_conformal_inverse_factor (C : Collar n) {K : ℕ → ℝ} (hK : 0 ≤ K 0)
    (hB : C.Bounded K) {x : E n} (hx : x ∈ C.Ω) :
    let q := fun z : E n => Real.exp (2 * (C.ε * z C.vert))
    DifferentiableAt ℝ q x ∧
    |q x| ≤ Real.exp (2 * (K 0)^2) ∧
    ‖fderiv ℝ q x‖ ≤ Real.exp (2 * (K 0)^2) * (2 * K 0) := by
  let a : E n →L[ℝ] ℝ := (EuclideanSpace.proj C.vert : E n →L[ℝ] ℝ)
  let B : E n →L[ℝ] ℝ := (2 * C.ε) • a
  have hBf (z : E n) : B z = 2 * (C.ε * z C.vert) := by
    change (2 * C.ε) * z C.vert = _
    ring
  have hε : C.ε ≤ K 0 := hB.2.2.2.2.2.2.1
  have hBa : ‖B‖ ≤ 2 * K 0 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [hBf, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul,
      abs_of_nonneg C.ε_pos.le]
    calc
      2 * (C.ε * |v C.vert|) ≤ 2 * (K 0 * ‖v‖) := by
        gcongr
        exact PiLp.norm_apply_le v C.vert
      _ = 2 * K 0 * ‖v‖ := by ring
  have hxK : ‖x‖ ≤ K 0 := (mem_ball_zero_iff.mp (hB.2.2.2.2.2.1 hx)).le
  have hBx : B x ≤ 2 * (K 0)^2 := by
    calc
      B x ≤ ‖B x‖ := le_abs_self _
      _ ≤ ‖B‖ * ‖x‖ := B.le_opNorm _
      _ ≤ (2 * K 0) * K 0 := mul_le_mul hBa hxK (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hd : HasFDerivAt (fun z => Real.exp (B z)) (Real.exp (B x) • B) x := B.hasFDerivAt.exp
  rw [show (fun z : E n => Real.exp (2 * (C.ε * z C.vert))) = fun z => Real.exp (B z) from
    funext fun z => congrArg Real.exp (hBf z).symm]
  refine ⟨hd.differentiableAt, ?_, ?_⟩
  · rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr hBx
  · rw [hd.fderiv, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr hBx) hBa (norm_nonneg _) (Real.exp_pos _).le


open scoped Matrix.Norms.Elementwise in
set_option maxHeartbeats 850000 in
theorem caseI_metric_gate (hn : 3 ≤ n) (K : ℕ → ℝ) (hK : 0 ≤ K 0) {Kc : ℝ} (hKc : 0 ≤ Kc) :
    ∃ δ > (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ (F : CaseI n),
      F.S.C.Bounded K → F.S.CoeffBound Kc →
      (∀ x ∈ F.S.C.Ω, ∀ a,
        F.D a x ∈ Metric.closedBall ((1 : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ) δ) →
      (∀ x ∈ F.S.C.Ω, ∀ a, ∃ w : ℂ, ‖w‖ = 1 ∧
        F.D a x = Dbal (fun _ => w) (F.S.C.gm a) x) →
      ∀ m s, s ∈ Ioc (0 : ℝ) 1 →
        (∀ y ∈ F.S.C.Y, F.Jr y ≤ F.S.C.r m s y ^ (((n : ℝ) + 1) / 2)) →
        F.S.C.MetricBound C₀ m s := by
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨δ, hδ, L, hL, hjet⟩ := caseI_recoverMetricInv_jet_bound i₀
  let E₀ := Real.exp (2 * (K 0)^2)
  let B := E₀ * L * ((1 + Kc) + 2 * K 0)
  have hE₀ : 0 ≤ E₀ := (Real.exp_pos _).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨δ, hδ, B, hB, fun F hBF hCoeff hClose hPhase m s hs hJ y hy i k => ?_⟩
  let C := F.S.C
  have hyΩ : y ∈ C.Ω := C.Y_sub_Ω hy
  have hΩy : (C.Ω : Set (E n)) ∈ 𝓝 y := C.Ω.isOpen.mem_nhds hyΩ
  let D (a : Fin 2) (x : E n) : Fin n → Fin n → ℂ := F.D a x
  have hd (a : Fin 2) : DifferentiableAt ℝ (D a) y :=
    ((caseI_matrix_contDiffOn (F.smooth.1 a)).contDiffAt hΩy).differentiableAt (by simp)
  have hd₀ : ‖fderiv ℝ (D 0) y‖ ≤ Kc := by
    refine caseI_matrix_fderiv_le (hd 0) hKc (fun a b => ?_)
    have h := (hCoeff y hyΩ a b).2.1
    rw [F.L₁_eq] at h
    exact h
  let f (a : Fin 2) (x : E n) := caseI_recoverMetricInv i₀ i k (D a x)
  let u (x : E n) := f 1 x - f 0 x
  let q (x : E n) := Real.exp (2 * (C.ε * x C.vert))
  have hf (a : Fin 2) : DifferentiableAt ℝ (f a) y := by
    obtain ⟨w, hω, heq⟩ := hPhase y hyΩ a
    have hωne : w ≠ 0 := by
      intro hz
      simp [hz] at hω
    have hR := caseI_recoverMetricInv_smooth (n := n) i₀ i k
    have hOpen : IsOpen {D : Matrix (Fin n) (Fin n) ℂ | D i₀ i₀ ≠ 0 ∧ D.det ≠ 0} := by
      have hdiag : Continuous (fun D : Matrix (Fin n) (Fin n) ℂ => D i₀ i₀) :=
        (continuous_apply i₀).comp (continuous_apply i₀)
      exact (isOpen_ne_fun hdiag continuous_const).inter
        (isOpen_ne_fun continuous_id.matrix_det continuous_const)
    have hPos := C.gm_posDef a y hyΩ
    have hJpos : 0 < Jg (C.gm a) y := Real.sqrt_pos.mpr hPos.det_pos
    have hDetInv : ((C.gm a y)⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hPos.det_pos.ne'
    apply (((hR.contDiffAt (hOpen.mem_nhds ?_)).differentiableAt (by simp)).comp y (hd a))
    rw [show D a y = F.D a y from rfl, heq]
    constructor
    · exact mul_ne_zero hωne (Complex.ofReal_ne_zero.mpr (mul_pos hJpos hPos.inv.diag_pos).ne')
    · unfold Dbal Dg
      rw [Matrix.det_smul, Fintype.card_fin,
        show (cplx (Jg (C.gm a) y • (C.gm a y)⁻¹)).det =
          Complex.ofRealHom ((Jg (C.gm a) y • (C.gm a y)⁻¹).det) from
          (RingHom.map_det Complex.ofRealHom _).symm, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hωne)
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hJpos.ne') hDetInv))
  have hu : DifferentiableAt ℝ u y := (hf 1).sub (hf 0)
  have hEq (x : E n) (hx : x ∈ C.Ω) :
      ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k = q x * u x := by
    have hh (a : Fin 2) : (C.gam a x)⁻¹ i k = q x * f a x := by
      obtain ⟨w, hω, heq⟩ := hPhase x hx a
      have hPos := C.gm_posDef a x hx
      change (D1.ccConf (C.gm a) (fun z => C.ε * z C.vert) x)⁻¹ i k = _
      rw [D1.cc_conf_inv _ _ _ hPos.det_pos.ne', Matrix.smul_apply, smul_eq_mul]
      congr 1
      unfold f D
      rw [heq, caseI_recoverMetricInv_Dbal hn hPos hω]
    change (C.gam 1 x)⁻¹ i k - (C.gam 0 x)⁻¹ i k = _
    rw [hh 1, hh 0, mul_sub]
  have he := hjet (hd 0) (hd 1) (hClose y hyΩ 0) (hClose y hyΩ 1) i k
  have hD := F.tensor_jet_bound hyΩ
  have hv : |u y| ≤ L * F.Jr y := he.1.trans (mul_le_mul_of_nonneg_left hD.1 hL)
  have hdu : ‖fderiv ℝ u y‖ ≤ L * (F.Jr y * (1 + Kc)) := by
    apply he.2.trans
    gcongr
    calc
      _ ≤ F.Jr y + F.Jr y * Kc := add_le_add hD.2 (mul_le_mul hD.1 hd₀ (norm_nonneg _) (hD.1.trans' (norm_nonneg _)))
      _ = _ := by ring
  obtain ⟨hq, hqv, hqd⟩ := caseI_conformal_inverse_factor C hK hBF hyΩ
  have hJnon : 0 ≤ F.Jr y := (norm_nonneg _).trans hD.1
  have hpow : F.Jr y ≤ C.r m s y ^ 2 := (hJ y hy).trans (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (BG.Collar_r_pos C hs.1 y)
      (E12.e12_r_le_one C hs hy) (by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn
        norm_num
        linarith))
  have hve : |q y * u y| ≤ B * F.Jr y := by
    rw [abs_mul]
    calc
      _ ≤ E₀ * (L * F.Jr y) := mul_le_mul hqv hv (abs_nonneg _) hE₀
      _ ≤ B * F.Jr y := by
        dsimp [B]
        nlinarith [mul_nonneg (mul_nonneg hE₀ (mul_nonneg hL hJnon))
          (show 0 ≤ Kc + 2 * K 0 by positivity)]
  have hdE : fderiv ℝ (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k) y =
      fderiv ℝ (fun x => q x * u x) y :=
    Filter.EventuallyEq.fderiv_eq (Filter.Eventually.mono (show ∀ᶠ x in 𝓝 y, x ∈ C.Ω from hΩy) fun x hx => hEq x hx)
  refine ⟨(hEq y hyΩ ▸ hve).trans (mul_le_mul_of_nonneg_left hpow hB), ?_⟩
  have hdqu : fderiv ℝ (fun x => q x * u x) y =
      q y • fderiv ℝ u y + u y • fderiv ℝ q y :=
    ((show DifferentiableAt ℝ q y from hq).hasFDerivAt.mul hu.hasFDerivAt).fderiv
  rw [hdE, hdqu]
  calc
    _ ≤ ‖q y • fderiv ℝ u y‖ + ‖u y • fderiv ℝ q y‖ := norm_add_le _ _
    _ ≤ E₀ * (L * (F.Jr y * (1 + Kc))) + (L * F.Jr y) * (E₀ * (2 * K 0)) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul hqv hdu (norm_nonneg _) hE₀)
        (mul_le_mul hv hqd (norm_nonneg _) (mul_nonneg hL hJnon))
    _ = B * F.Jr y := by dsimp [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow hB


theorem caseI_conv_drift_size (K : ℕ → ℝ) (hK : 0 ≤ K 0) {Kc : ℝ} (hKc : 0 ≤ Kc) :
    ∃ M ≥ (0 : ℝ), ∀ (Fs : ℕ → CaseI n), CaseI.Conv Fs → (∀ j, (Fs j).S.Std K Kc) →
      ∀ᶠ j in atTop, ∀ y ∈ (Fs j).S.C.Y, ∑ i, ‖caseIDrift (Fs j).D (Fs j).bb y i‖ ≤ M * (Fs j).Jr y := by
  let ε := (1 : ℝ) / (2 * (n+1))
  let H := 3 * ε + K 0 + 1
  have hε : 0 < ε := by positivity
  have hε' : (n : ℝ) * ε ≤ 1 / 2 := by
    dsimp [ε]
    field_simp [show 0 < (n : ℝ) + 1 by positivity]
    linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  let M := 2 * n * (H + (n : ℝ)^2 * Kc + n * Kc)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, fun Fs hConv hStd => ?_⟩
  have he : ∀ᶠ j in atTop, ∀ k ∈ Finset.range 3, ∀ x ∈ (Fs j).S.C.Ω,
      ∀ l, ‖iteratedFDeriv ℝ k (fun z => (Fs j).U 1 l z - (z l : ℂ)) x‖ ≤ ε := by
    rw [Filter.eventually_all_finset]
    exact fun k _ => (hConv k ε hε).mono fun _ h x hx l => (h x hx).2.2.1 1 l
  filter_upwards [he] with j hj
  let F := Fs j
  have hr (y) (hy : y ∈ F.S.C.Ω) : ‖y‖ ≤ K 0 :=
    (mem_ball_zero_iff.mp ((hStd j).bounded.2.2.2.2.2.1 hy)).le
  obtain ⟨hU, hUf⟩ := caseI_frame_close_jet (F.smooth.2.2.1 1) hr
    (fun y hy l k hk => hj k (Finset.mem_range.mpr (by omega)) y hy l)
  intro y hy
  have hyΩ := F.S.C.Y_sub_Ω hy
  apply F.drift_sum_of_frame hyΩ hKc hH hε' (hUf y hyΩ)
    (fun i k => ((hStd j).coeff y hyΩ i k).1)
    (fun i => ((hStd j).coeff y hyΩ i i).2.2.1)
  intro i k l
  have hNorm (a : Fin n) : ‖(axis a : E n)‖ = 1 := by simp [axis, PiLp.norm_single]
  let L := fderiv ℝ (fderiv ℝ (F.U 1 l)) y
  calc
    ‖L (axis i) (axis k)‖ ≤ ‖L (axis i)‖ := by simpa only [hNorm, mul_one] using (L (axis i)).le_opNorm (axis k)
    _ ≤ ‖L‖ := by simpa only [hNorm, mul_one] using L.le_opNorm (axis i)
    _ = ‖iteratedFDeriv ℝ 2 (F.U 1 l) y‖ := by
      dsimp [L]
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    _ ≤ H := hU l y hyΩ 2 le_rfl

#print axioms caseI_metric_gate

open MeasureTheory LocalCalderon.Thm21.PU _root_.LocalCalderon.Thm21.Cross
open scoped ENNReal

open LocalCalderon.Carleman in
set_option maxHeartbeats 1200000 in
/-- Positive quadratic margins on one compact support persist in a
continuous family of principal parts. The smooth Carleman constants are
chosen before the nearby principal part. -/
theorem caseI_carleman_smooth_uniform {Epar : Type*} [TopologicalSpace Epar]
    {p₀ : Epar} {a : Epar → Fin n → Fin n → E n → ℝ}
    {ψ μ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hμ : ContDiff ℝ ∞ μ)
    {K : Set (E n)} (hK : IsCompact K) {c m₁ n₁ : ℝ}
    (hc : 0 ≤ c) (hm₁ : 0 < m₁) (hn₁ : 0 < n₁)
    (ha : ∀ᶠ p in 𝓝 p₀, ∀ i k, ContDiff ℝ ∞ (a p i k))
    (hsym : ∀ᶠ p in 𝓝 p₀, ∀ i k, a p i k = a p k i)
    (hgrad : ∀ x ∈ K, ∀ ξ : Fin n → ℝ, m₁ * nsq ξ ≤
      E1 (a p₀) ψ x ξ + 4 * μ x * quad (a p₀) x ξ +
        2 * c * (∑ j, bv (a p₀) ψ j x * ξ j) ^ 2)
    (hzero : ∀ x ∈ K, n₁ ≤ 2 * Pf (a p₀) ψ x - 4 * μ x * Nf (a p₀) ψ x)
    (hGradC : ∀ x ∈ K, ∀ ξ ∈ Metric.sphere (0 : Fin n → ℝ) 1,
      ContinuousAt (fun p : Epar × E n × (Fin n → ℝ) =>
        E1 (a p.1) ψ p.2.1 p.2.2 + 4 * μ p.2.1 * quad (a p.1) p.2.1 p.2.2 +
          2 * c * (∑ j, bv (a p.1) ψ j p.2.1 * p.2.2 j) ^ 2) (p₀,x,ξ))
    (hZeroC : ∀ x ∈ K,
      ContinuousAt (fun p : Epar × E n => 2 * Pf (a p.1) ψ p.2 - 4 * μ p.2 * Nf (a p.1) ψ p.2) (p₀,x))
    (hRemC : ∀ x ∈ K, ContinuousAt (fun p : Epar × E n =>
      Lop (a p.1) (divV (bv (a p.1) ψ)) p.2 + Lop (a p.1) (fun z => 2 * μ z) p.2 +
        c * divV (bv (a p.1) ψ) p.2 ^ 2) (p₀,x)) :
    ∃ C τ₀ : ℝ, 0 < C ∧ ∀ᶠ p in 𝓝 p₀, ∀ τ ≥ τ₀, ∀ w : E n → ℝ,
      ContDiff ℝ ∞ w → tsupport w ⊆ K →
      τ ^ 3 * (∫ x, Real.exp (2 * τ * ψ x) * w x ^ 2) +
        τ * (∫ x, Real.exp (2 * τ * ψ x) * nsq (Carleman.grad w x)) ≤
        C * ∫ x, Real.exp (2 * τ * ψ x) * Lop (a p) w x ^ 2 := by
  let J := K ×ˢ Metric.sphere (0 : Fin n → ℝ) 1
  let A (p : Epar) (x : E n) (ξ : Fin n → ℝ) :=
    E1 (a p) ψ x ξ + 4 * μ x * quad (a p) x ξ + 2 * c * (∑ j, bv (a p) ψ j x * ξ j) ^ 2
  let B (p : Epar) (x : E n) := 2 * Pf (a p) ψ x - 4 * μ x * Nf (a p) ψ x
  let R (p : Epar) (x : E n) :=
    Lop (a p) (divV (bv (a p) ψ)) x + Lop (a p) (fun z => 2 * μ z) x + c * divV (bv (a p) ψ) x ^ 2
  have hJ : IsCompact J := hK.prod (isCompact_sphere _ _)
  have hBall : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ J, m₁ / 2 * nsq z.2 ≤ A p z.1 z.2 := by
    apply hJ.eventually_forall_of_forall_eventually
    rintro ⟨x,ξ⟩ ⟨hx,hξ⟩
    have hnon : 1 ≤ nsq ξ := by
      have hnorm : ‖ξ‖ = 1 := by simpa only [_root_.Metric.mem_sphere, dist_zero_right] using hξ
      simpa only [hnorm, one_pow] using sup_sq_le_nsq ξ
    have hstrict : m₁ / 2 * nsq ξ < A p₀ x ξ := by
      exact (mul_lt_mul_of_pos_right (half_lt_self hm₁) (zero_lt_one.trans_le hnon)).trans_le (hgrad x hx ξ)
    have hnsq : Continuous (fun p : Epar × E n × (Fin n → ℝ) => m₁ / 2 * nsq p.2.2) := by
      unfold nsq
      fun_prop
    exact (hnsq.continuousAt.eventually_lt (hGradC x hx ξ hξ) hstrict).mono fun _ h => h.le
  have hGain : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, ∀ ξ : Fin n → ℝ,
      m₁ / 2 * nsq ξ ≤ A p x ξ := by
    filter_upwards [hBall] with p hp
    have hhom (x : E n) (t : ℝ) (ξ : Fin n → ℝ) : A p x (t • ξ) = t^2 * A p x ξ := by
      dsimp [A]
      rw [E1_hom, quad_hom', show (∑ j, bv (a p) ψ j x * (t * ξ j)) =
          t * (∑ j, bv (a p) ψ j x * ξ j) by exact Sl_hom _ _ _ _ _]
      ring
    have hnsq (t : ℝ) (ξ : Fin n → ℝ) : nsq (t • ξ) = t^2 * nsq ξ := by
      simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    intro x hx ξ
    by_cases hξ : ξ = 0
    · subst ξ
      simp [nsq, quad_zero (A p) hhom x]
    · obtain ⟨hu, hEq⟩ := quad_unit (A p) hhom x hξ
      have hh := mul_le_mul_of_nonneg_left (hp (x, ‖ξ‖⁻¹ • ξ) ⟨hx, hu⟩)
        (sq_nonneg ‖ξ‖)
      change ‖ξ‖ ^ 2 * (m₁ / 2 * nsq (‖ξ‖⁻¹ • ξ)) ≤ ‖ξ‖ ^ 2 * A p x (‖ξ‖⁻¹ • ξ) at hh
      rw [hnsq, ← hEq] at hh
      have hcancel : ‖ξ‖ ^ 2 * (‖ξ‖⁻¹)^2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_pow]
      calc
        m₁ / 2 * nsq ξ = ‖ξ‖ ^ 2 * (m₁ / 2 * (‖ξ‖⁻¹ ^ 2 * nsq ξ)) := by
          conv_rhs => rw [show ‖ξ‖ ^ 2 * (m₁ / 2 * (‖ξ‖⁻¹ ^ 2 * nsq ξ)) =
            (‖ξ‖ ^ 2 * ‖ξ‖⁻¹ ^ 2) * (m₁ / 2 * nsq ξ) by ring, hcancel, one_mul]
        _ ≤ _ := hh
  have hZero : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, n₁ / 2 ≤ B p x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact (continuousAt_const.eventually_lt (hZeroC x hx)
      ((half_lt_self hn₁).trans_le (hzero x hx))).mono fun _ h => h.le
  have hRcf : ContinuousOn (R p₀) K := by
    intro x hx
    exact ((hRemC x hx).comp (show ContinuousAt (fun x : E n => (p₀, x)) x by fun_prop)).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := exists_upper_of_compact hK hRcf
  have hRem : ∀ᶠ p in 𝓝 p₀, ∀ x ∈ K, |R p x| ≤ M₁ + 1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    exact (((hRemC x hx).abs.eventually_lt continuousAt_const
      ((hM₁ x hx).trans_lt (lt_add_one _)))).mono fun _ h => h.le
  obtain ⟨M₂, hM₂⟩ := exists_upper_of_compact hK
    (show Continuous (fun x => 4 * μ x ^ 2) by fun_prop).continuousOn
  obtain ⟨G, hG⟩ := exists_upper_of_compact hK (contDiff_nsq_grad hψ).continuous.continuousOn
  let C := max (2 / (m₁ / 2)) (2 * (1 + 2 * |G|) / (n₁ / 2))
  let τ₀ := max (max 1 c) (4 * (|M₁ + 1| + |M₂|) / (n₁ / 2) + 1)
  have hC : 0 < C := (div_pos (by norm_num) (half_pos hm₁)).trans_le (le_max_left _ _)
  refine ⟨C, τ₀, hC, ?_⟩
  filter_upwards [ha, hsym, hGain, hZero, hRem] with p hpa hps hpg hpz hpr
  exact (carleman_smooth_weight_with_bounds hpa hps hψ hμ hK hc (half_pos hm₁) (half_pos hn₁)
    hpg hpz hpr hM₂ hG).2


open LocalCalderon.Carleman in
theorem caseI_contDiff_family_pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → E n → ℝ} (h : ContDiff ℝ ∞ (fun p : V × E n => f p.1 p.2)) (i : Fin n) :
    ContDiff ℝ ∞ (fun p : V × E n => Carleman.pd i (f p.1) p.2) := by
  let F := fun p : V × E n => f p.1 p.2
  have hEq (p : V × E n) : Carleman.pd i (f p.1) p.2 = fderiv ℝ F p (0, axis i) := by
    have hEmb : HasFDerivAt (fun z : E n => (p.1,z))
        (ContinuousLinearMap.inr ℝ V (E n)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hFin := (h.differentiable (by simp) p).hasFDerivAt.comp p.2 hEmb
    change fderiv ℝ (F ∘ fun z : E n => (p.1,z)) p.2 (axis i) = _
    rw [hFin.fderiv]
    rfl
  simp_rw [hEq]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

open LocalCalderon.Carleman in
set_option maxHeartbeats 3500000 in
private theorem caseI_smooth_family_carleman_expr
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → Fin n → Fin n → E n → ℝ} {ψ μ : E n → ℝ}
    (ha : ∀ i k, ContDiff ℝ ∞ (fun p : V × E n => a p.1 i k p.2))
    (hψ : ContDiff ℝ ∞ ψ) (hμ : ContDiff ℝ ∞ μ) (c : ℝ) :
    (Continuous (fun p : V × E n × (Fin n → ℝ) =>
      E1 (a p.1) ψ p.2.1 p.2.2 + 4 * μ p.2.1 * quad (a p.1) p.2.1 p.2.2 +
        2 * c * (∑ j, bv (a p.1) ψ j p.2.1 * p.2.2 j) ^ 2)) ∧
    (Continuous (fun p : V × E n => 2 * Pf (a p.1) ψ p.2 - 4 * μ p.2 * Nf (a p.1) ψ p.2)) ∧
    Continuous (fun p : V × E n =>
      Lop (a p.1) (divV (bv (a p.1) ψ)) p.2 + Lop (a p.1) (fun z => 2 * μ z) p.2 +
        c * divV (bv (a p.1) ψ) p.2 ^ 2) := by
  have hψd (i : Fin n) := contDiff_pd hψ (i := i)
  have hb (j : Fin n) : ContDiff ℝ ∞ (fun p : V × E n => bv (a p.1) ψ j p.2) := by
    exact ContDiff.sum fun k _ => (ha j k).mul ((hψd k).comp contDiff_snd)
  have hN : ContDiff ℝ ∞ (fun p : V × E n => Nf (a p.1) ψ p.2) := by
    exact ContDiff.sum fun j _ => (hb j).mul ((hψd j).comp contDiff_snd)
  have hNd (j : Fin n) := caseI_contDiff_family_pd (f := fun p x => Nf (a p) ψ x) hN j
  have hP : ContDiff ℝ ∞ (fun p : V × E n => Pf (a p.1) ψ p.2) := by
    exact ContDiff.sum fun j _ => (hb j).mul (hNd j)
  have hbd (i j : Fin n) := caseI_contDiff_family_pd (f := fun p x => bv (a p) ψ j x) (hb j) i
  have hdb : ContDiff ℝ ∞ (fun p : V × E n => divV (bv (a p.1) ψ) p.2) := by
    exact ContDiff.sum fun j _ => hbd j j
  have hLop {f : V → E n → ℝ} (hf : ContDiff ℝ ∞ (fun p : V × E n => f p.1 p.2)) :
      ContDiff ℝ ∞ (fun p : V × E n => Lop (a p.1) (f p.1) p.2) := by
    have hfd (k : Fin n) := caseI_contDiff_family_pd (f := f) hf k
    have hg (i : Fin n) : ContDiff ℝ ∞ (fun p : V × E n =>
      ∑ k, a p.1 i k p.2 * Carleman.pd k (f p.1) p.2) := ContDiff.sum fun k _ => (ha i k).mul (hfd k)
    have hgd (i : Fin n) := caseI_contDiff_family_pd (f := fun p z => ∑ k, a p i k z * Carleman.pd k (f p) z) (hg i) i
    exact ContDiff.sum fun i _ => hgd i
  have h₁ : ContDiff ℝ ∞ (fun p : V × E n => Lop (a p.1) (divV (bv (a p.1) ψ)) p.2) := hLop (f := fun p x => divV (bv (a p) ψ) x) hdb
  have h₂ : ContDiff ℝ ∞ (fun p : V × E n => Lop (a p.1) (fun z => 2 * μ z) p.2) := hLop (f := fun _ z => 2 * μ z) (contDiff_const.mul (hμ.comp contDiff_snd))
  have hE (i k j : Fin n) := caseI_contDiff_family_pd (f := fun p x => a p i k x) (ha i k) j
  let proj (p : V × E n × (Fin n → ℝ)) := (p.1,p.2.1)
  have hproj : Continuous proj := by unfold proj; fun_prop
  have ξ (j : Fin n) : Continuous (fun p : V × E n × (Fin n → ℝ) => p.2.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have hAa (i k : Fin n) := (ha i k).continuous.comp hproj
  have hBb (j : Fin n) := (hb j).continuous.comp hproj
  have hDb (i j : Fin n) := (hbd i j).continuous.comp hproj
  have hDa (i k j : Fin n) := (hE i k j).continuous.comp hproj
  have hE₁c : Continuous (fun p : V × E n × (Fin n → ℝ) => E1 (a p.1) ψ p.2.1 p.2.2) := by
    unfold E1
    refine (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => ?_)).sub
      (continuous_const.mul (continuous_finsetSum _ fun j _ => (hBb j).mul
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_)))
    · exact (((hAa i k).mul (ξ k)).mul (hDb i j)).mul (ξ j)
    · exact ((hDa i k j).mul (ξ i)).mul (ξ k)
  have hr : Continuous (fun p : V × E n × (Fin n → ℝ) => quad (a p.1) p.2.1 p.2.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ((hAa i k).mul (ξ i)).mul (ξ k)
  have hμ₁ := hμ.continuous.comp (continuous_fst.comp continuous_snd :
    Continuous (fun p : V × E n × (Fin n → ℝ) => p.2.1))
  have hμ₂ := hμ.continuous.comp (continuous_snd : Continuous (fun p : V × E n => p.2))
  exact ⟨(hE₁c.add ((continuous_const.mul hμ₁).mul hr)).add
      (continuous_const.mul ((continuous_finsetSum _ fun j _ => (hBb j).mul (ξ j)).pow 2)),
    (continuous_const.mul hP.continuous).sub ((continuous_const.mul hμ₂).mul hN.continuous),
    (h₁.continuous.add h₂.continuous).add (continuous_const.mul (hdb.continuous.pow 2))⟩

private theorem caseI_continuousAt_sum {X W I : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [AddCommMonoid W] [ContinuousAdd W] (s : Finset I) {f : I → X → W} {x : X}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (continuousAt_const : ContinuousAt (fun _ : X => (0 : W)) x)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

open LocalCalderon.Carleman in
set_option maxHeartbeats 1800000 in
/-- Uniform normalized Carleman bounds on a fixed crossing support, for the
affine dilations of a smooth real-principal operator with zero potential. -/
theorem caseI_carleman_atScale {L : Op n} {U Ω : Opens (E n)} (hL : L.Admissible U)
    {g : MetricField n} (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    (hLa : ∀ x ∈ U, L.a x = cplx (g x)⁻¹) (hc : ∀ x ∈ U, L.c x = 0)
    (hΩ : IsCompact (closure (Ω : Set (E n))))
    {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hstrict : ∀ x ∈ K, StrictAt (fun _ => g 0) ψ x) :
    ∃ C τ₀ : ℝ, 0 < C ∧ ∀ᶠ p : E n × ℝ in 𝓝 (0,0), 0 < p.2 →
      ∀ τ ≥ τ₀, ∀ w Dw D2w, H2Loc Ω w Dw D2w → tsupport w ⊆ K →
      τ ^ 3 * (∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) * ‖w x‖ ^ 2) +
        τ * (∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) *
          ∑ i, ‖Dw x (axis i) + (τ * d1 ψ i x : ℝ) * w x‖ ^ 2) ≤
      C * ∫ x in (Ω : Set (E n)), Real.exp (2 * τ * ψ x) * ‖(C8.opAtScale L p.1 p.2).jet w Dw D2w x‖ ^ 2 := by
  obtain ⟨R, hR, hRU⟩ := _root_.Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds h0)
  let Q := _root_.Metric.closedBall (0 : E n) (R / 2)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQU : Q ⊆ U := (_root_.Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hQg : (0 : E n) ∈ Q := _root_.Metric.mem_closedBall_self (half_pos hR).le
  have hgInv (i k : Fin n) : ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i k) U :=
    Global.GP.contDiffOn_inv_entry hg i k
  obtain ⟨ar, har, hsym, hnear⟩ := exists_global_principal U.isOpen hg hgInv hQ hQU
  let a (p : E n × ℝ) (i k : Fin n) (x : E n) := ar i k (GB.affine p.1 p.2 x)
  let f (p : (E n × ℝ) × E n) := GB.affine p.1.1 p.1.2 p.2
  have hf : ContDiff ℝ ∞ f := by unfold f GB.affine; fun_prop
  have ha (i k : Fin n) : ContDiff ℝ ∞ (fun p : (E n × ℝ) × E n => a p.1 i k p.2) :=
    (har i k).comp hf
  have has (p : E n × ℝ) (i k : Fin n) : ContDiff ℝ ∞ (a p i k) :=
    (har i k).comp (GB.affine_contDiff p.1 p.2)
  have haSym (p : E n × ℝ) (i k : Fin n) : a p i k = a p k i := by simp [a, hsym i k]
  have ha0 (x : E n) (i k : Fin n) : a (0,0) i k x = (g 0)⁻¹ i k := by
    simpa [a, GB.affine] using (hnear 0 hQg).self_of_nhds i k
  have hPt (x) (hx : x ∈ K) : 0 < Nf (a (0,0)) ψ x ∧
      ∀ ξ : Fin n → ℝ, ξ ≠ 0 → Sl (a (0,0)) ψ x ξ = 0 → 0 < Ht (a (0,0)) ψ x ξ := by
    exact strict_pointwise (has _) (haSym _) hψ (g := fun _ => g 0)
      (fun _ _ => differentiableAt_const _) (Eventually.of_forall fun _ => hg.2 0 h0)
      (Eventually.of_forall ha0) (hstrict x hx)
  obtain ⟨δ, hδ, hN, hStrict⟩ := coercive_thicken (has (0,0)) hψ hK
    (fun x hx => (hPt x hx).1) (fun x hx => (hPt x hx).2)
  let Kδ := _root_.Metric.cthickening δ K
  have hKδ : IsCompact Kδ := hK.cthickening
  obtain ⟨μ, hμ, c, m₁, n₁, hc', hm₁, hn₁, hgrad, hzero⟩ :=
    pointwise_gain (has (0,0)) hψ hKδ hN hStrict
  obtain ⟨hAcont, hBcont, hRcont⟩ := caseI_smooth_family_carleman_expr ha hψ hμ c
  obtain ⟨C₁, τ₁, hC₁, hCar⟩ := caseI_carleman_smooth_uniform hψ hμ hKδ hc' hm₁ hn₁
    (Eventually.of_forall has) (Eventually.of_forall haSym) hgrad hzero
    (fun _ _ _ _ => hAcont.continuousAt) (fun _ _ => hBcont.continuousAt) (fun _ _ => hRcont.continuousAt)
  have hNear : ∀ᶠ p : E n × ℝ in 𝓝 (0,0), ∀ x ∈ closure (Ω : Set (E n)), f (p,x) ∈ _root_.Metric.ball 0 (R/2) := by
    apply hΩ.eventually_forall_of_forall_eventually
    intro x hx
    have hz : f ((0,0),x) = 0 := by simp [f, GB.affine]
    have hv : _root_.Metric.ball (0 : E n) (R/2) ∈ 𝓝 (f ((0,0),x)) := by
      rw [hz]
      exact _root_.Metric.ball_mem_nhds 0 (half_pos hR)
    exact hf.continuous.continuousAt.eventually hv
  let d (p : (E n × ℝ) × E n) := ∑ k,
    ‖(p.1.2 : ℂ) * L.b (f p) k + ((∑ i, Carleman.pd i (a p.1 i k) p.2 : ℝ) : ℂ)‖
  have hd (x : E n) : ContinuousAt d ((0,0),x) := by
    have hb (k : Fin n) : ContinuousAt (fun x => L.b x k) 0 :=
      (hL.2.1 k).continuousOn.continuousAt (U.isOpen.mem_nhds h0)
    have hba (k : Fin n) : ContinuousAt (fun p : (E n × ℝ) × E n => L.b (f p) k) ((0,0), x) :=
      (show ContinuousAt (fun z => L.b z k) (f ((0,0),x)) from by simpa [f, GB.affine] using hb k).comp
        hf.continuous.continuousAt
    have hpd (i k : Fin n) : Continuous (fun p : (E n × ℝ) × E n => Carleman.pd i (a p.1 i k) p.2) :=
      (caseI_contDiff_family_pd (f := fun p x => a p i k x) (ha i k) i).continuous
    unfold d
    exact caseI_continuousAt_sum _ fun k _ =>
      (((show Continuous (fun p : (E n × ℝ) × E n => (p.1.2 : ℂ)) by fun_prop).continuousAt.mul (hba k)).add
        (Complex.continuous_ofReal.continuousAt.comp (caseI_continuousAt_sum _ fun i _ => (hpd i k).continuousAt))).norm
  have hd₀ : ContinuousOn (fun x => d ((0,0),x)) K := fun x _ =>
    ((hd x).comp (show ContinuousAt (fun x : E n => ((0,0),x)) x by fun_prop)).continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := exists_upper_of_compact hK hd₀
  have hDrift : ∀ᶠ p : E n × ℝ in 𝓝 (0,0), ∀ x ∈ K, d (p,x) ≤ B₀ + 1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hm : d ((0,0),x) < B₀ + 1 := ((le_abs_self _).trans (hB₀ x hx)).trans_lt (lt_add_one _)
    exact ((hd x).eventually_lt continuousAt_const hm).mono fun _ h => h.le
  obtain ⟨G₀, hG₀⟩ := exists_upper_of_compact hK (contDiff_nsq_grad hψ).continuous.continuousOn
  have hG₀' (x) (hx : x ∈ K) : |∑ i, (Carleman.pd i ψ x)^2| ≤ G₀ := hG₀ x hx
  let C := 4 * C₁ * (3 + 2 * |G₀|)
  let τ₀ := max (max τ₁ 1) (4 * C₁ * (2 * max ((max (B₀ + 1) 0)^2 * n) (0^2)))
  refine ⟨C, τ₀, by dsimp [C]; positivity, ?_⟩
  filter_upwards [hCar, hNear, hDrift] with p hpCar hpNear hpDrift hpr
  let La := C8.opAtScale L p.1 p.2
  have hpMap (x : E n) (hx : x ∈ Ω) : f (p,x) ∈ Q :=
    _root_.Metric.ball_subset_closedBall (hpNear x (subset_closure hx))
  have hAd : La.Admissible Ω :=
    Inhom.admissible_subset (C8.admissible_opAtScale hL p.1 hpr) (fun x hx => hQU (hpMap x hx))
  have hP (x) (hx : x ∈ K) (i k) : La.a x i k = ((a p i k x : ℝ) : ℂ) := by
    have hq := hpMap x (hKΩ hx)
    change L.a (f (p,x)) i k = _
    rw [hLa _ (hQU hq)]
    change ((g (f (p,x)))⁻¹ i k : ℂ) = _
    exact congrArg (fun z : ℝ => (z : ℂ)) ((hnear _ hq).self_of_nhds i k).symm
  have hc' : ∀ᵐ x ∂volume.restrict K, ‖La.c x‖ ≤ (0 : ℝ) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    change ‖(p.2 : ℂ)^2 * L.c (f (p,x))‖ ≤ 0
    rw [hc _ (hQU (hpMap x (hKΩ hx))), mul_zero, norm_zero]
  exact carleman_strict_with_bounds hAd hψ hK hKΩ (has p) hδ hC₁ hP hpCar
    (fun x hx => hpDrift x hx) le_rfl hc' hG₀'


open LocalCalderon.Thm21.IH in
set_option maxHeartbeats 700000 in
/-- The first interior estimate with one fixed cutoff and quantitative bounds
on the divergence-form principal coefficient. -/
theorem caseI_h1_with_bounds {m : E n → Matrix (Fin n) (Fin n) ℝ} {O S K : Set (E n)}
    (hK : IsCompact K) {ζ : E n → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (hζK : ∀ x ∈ K, ζ x = 1)
    (hζS : tsupport ζ ⊆ S) {δ M B₁ lam : ℝ} (hδ : 0 < δ)
    (hδO : ∀ x ∈ tsupport ζ, _root_.Metric.closedBall x δ ⊆ O)
    (hM : 0 ≤ M) (hPrincipal : ∀ x i k, |m x i k| ≤ M)
    (hB₁ : 0 ≤ B₁) (hζB : ∀ x, |ζ x| ≤ 1) (hζD : ∀ x i, |d1 ζ i x| ≤ B₁)
    (hlam : 0 < lam) (hEll : ∀ x ∈ tsupport ζ, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ)
    {v G : E n → ℂ} {H : Fin n → E n → ℂ} (hWeak : T1Hyp m v G H O) :
    let C := 4 * pwC n lam M 1 B₁ / (3 * lam)
    ∃ g : Fin n → E n → ℂ, (∀ k, MemLp (g k) 2 (volume.restrict K)) ∧
      (∀ V : Opens (E n), (V : Set (E n)) ⊆ K →
        TauCeti.HasWeakFDerivOn volume V v (fun x => ofCoords fun k => g k x)) ∧
      ∫ x in K, ∑ k, ‖g k x‖ ^ 2 ≤ C * ∫ x in S, (‖v x‖ ^ 2 + ‖G x‖ ^ 2 + ∑ i, ‖H i x‖ ^ 2) := by
  let C := 4 * pwC n lam M 1 B₁ / (3 * lam)
  have hC : 0 ≤ C := by dsimp [C, pwC]; positivity
  obtain ⟨g, hg₁, hg₂⟩ := exists_grad_limit hWeak hδ hζ hζc hM hPrincipal zero_le_one hB₁
    hζB hζD hlam hEll hδO hK hζK
  refine ⟨g, hg₁, fun V hV => ?_, ?_⟩
  · have hvl : LocallyIntegrable v volume := hWeak.hv.locallyIntegrable (by norm_num)
    exact weak_limit hWeak.hv (w := fun j => mol (kern δ hδ j) v)
      (fun j => contDiff_mol (kern_compact δ hδ j) (kern_smooth δ hδ j) hvl)
      (tendsto_mol hδ hWeak.hv) hK hg₁ hg₂ V hV
  · refine (grad_limit_estimate hWeak hδ hζ hζc hM hPrincipal zero_le_one hB₁ hζB hζD hlam hEll
      hδO hK hζK hg₁ hg₂).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hC
    have i1 := hWeak.hv.norm.integrable_sq
    have i2 := hWeak.hG.norm.integrable_sq
    have i3 : ∀ i ∈ Finset.univ, Integrable (fun x => ‖H i x‖ ^ 2) volume := fun i _ =>
      (hWeak.hH i).norm.integrable_sq
    have iall : Integrable (fun x => ‖v x‖ ^ 2 + ‖G x‖ ^ 2 + ∑ i, ‖H i x‖ ^ 2) volume :=
      (i1.add i2).add (integrable_finsetSum _ i3)
    exact setIntegral_mono_set iall.integrableOn
      (Eventually.of_forall fun x => by positivity) (Eventually.of_forall hζS)


open LocalCalderon.Thm21.IH in
set_option maxHeartbeats 850000 in
/-- The local first derivative estimate with the same fixed cutoff,
ellipticity and drift bounds for every member of a scaled family. -/
theorem caseI_stage1_with_bounds {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m)
    {zt : Fin n → E n → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (zt i)) (hzc : ∀ i, HasCompactSupport (zt i))
    {O : Set (E n)} {K S : Set (E n)} (hK : IsCompact K) (hS : IsCompact S)
    {ζ : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζK : ∀ x ∈ K, ζ x = 1) (hζS : tsupport ζ ⊆ S)
    {δ M B₁ lam B : ℝ} (hδ : 0 < δ)
    (hδO : ∀ x ∈ tsupport ζ, _root_.Metric.closedBall x δ ⊆ O)
    (hM : 0 ≤ M) (hPrincipal : ∀ x i k, |m x i k| ≤ M)
    (hB₁ : 0 ≤ B₁) (hζB : ∀ x, |ζ x| ≤ 1) (hζD : ∀ x i, |d1 ζ i x| ≤ B₁)
    (hlam : 0 < lam) (hEll : ∀ x ∈ tsupport ζ, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ)
    (_hB : 0 ≤ B) (hPM : ∀ x ∈ S, Phi m zt x ≤ B) :
    let C1 := 4 * pwC n lam M 1 B₁ / (3 * lam)
    let B1 := 3 + 2 * B ^ 2 + n * B ^ 2
    ∀ (u g : E n → ℂ), MemLp u 2 volume → MemLp g 2 volume →
      (∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
        ∫ x, u x * (-(Zt m ψ x) - ∑ i, d1 (fun z => zt i z * ψ z) i x) = ∫ x, g x * ψ x) →
      ∃ w : Fin n → E n → ℂ, (∀ k, MemLp (w k) 2 (volume.restrict K)) ∧
        (∀ V : TopologicalSpace.Opens (E n), (V : Set (E n)) ⊆ K →
          TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x)) ∧
        ∫ x in K, ∑ k, ‖w k x‖ ^ 2 ≤ (C1 * B1) * ∫ x in S, (‖u x‖ ^ 2 + ‖g x‖ ^ 2) := by
  dsimp only []
  intro u g hu hg hrel
  let C1 := 4 * pwC n lam M 1 B₁ / (3 * lam)
  have hC1 : 0 ≤ C1 := by dsimp [C1, pwC]; positivity
  let B1 := 3 + 2 * B ^ 2 + n * B ^ 2
  have hB10 : 0 ≤ B1 := by dsimp [B1]; positivity
  have hdz : ∀ i, Continuous (d1 (zt i) i) := fun i => (contDiff_d1_top (hz i) i).continuous
  have hdzc : ∀ i, HasCompactSupport (d1 (zt i) i) := fun i => hasCompactSupport_d1 (hzc i) i
  have hGc : MemLp (fun x => g x + (∑ i, d1 (zt i) i x) * u x) 2 volume := by
    refine hg.add (memLp_cmul_cs (c := fun x => ∑ i, d1 (zt i) i x)
      (continuous_finsetSum _ fun i _ => hdz i) (hcs_sumC _ fun i _ => hdzc i) hu)
  have hHc : ∀ i, MemLp (fun x => -(zt i x) * u x) 2 volume := fun i =>
    memLp_cmul_cs (c := fun x => -(zt i x)) (hz i).continuous.neg (hzc i).neg hu
  have hT1 : T1Hyp m u (fun x => g x + (∑ i, d1 (zt i) i x) * u x) (fun i x => -(zt i x) * u x) O :=
    { hm := hm, hv := hu, hG := hGc, hH := hHc
      weak := fun ψ hψ hψc hψO => weakAt_of_eq hm hz hu hg hrel hψ hψc hψO }
  obtain ⟨w, hw1, hw2, hw3⟩ := caseI_h1_with_bounds hK hζ hζc hζK hζS hδ hδO
    hM hPrincipal hB₁ hζB hζD hlam hEll hT1
  refine ⟨w, hw1, hw2, hw3.trans ?_⟩
  have hST : ∀ x ∈ S, ‖u x‖ ^ 2 + ‖g x + (∑ i, d1 (zt i) i x) * u x‖ ^ 2 +
      ∑ i, ‖-(zt i x) * u x‖ ^ 2 ≤ B1 * (‖u x‖ ^ 2 + ‖g x‖ ^ 2) := by
    intro x hx
    have hP := hPM x hx
    have hn1 : 0 ≤ ∑ i, ‖zt i x‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hn2 : 0 ≤ ∑ i, ∑ l, ‖d1 (zt i) l x‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
    have hn3 : 0 ≤ ∑ i, ∑ k, ∑ l, |d1 (fun y => m y i k) l x| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
        Finset.sum_nonneg fun l _ => abs_nonneg _
    have hP' : (∑ i, ‖zt i x‖) + (∑ i, ∑ l, ‖d1 (zt i) l x‖) +
        ∑ i, ∑ k, ∑ l, |d1 (fun y => m y i k) l x| ≤ B := hP
    have hA : ‖∑ i, d1 (zt i) i x‖ ≤ B := by
      refine (norm_sum_le _ _).trans ?_
      have : ∑ i, ‖d1 (zt i) i x‖ ≤ ∑ i, ∑ l, ‖d1 (zt i) l x‖ :=
        Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun l => ‖d1 (zt i) l x‖)
          (fun l _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    have hzk : ∀ k, ‖zt k x‖ ≤ B := fun k =>
      (Finset.single_le_sum (f := fun i => ‖zt i x‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ k)).trans (by linarith)
    have hGn : ‖g x + (∑ i, d1 (zt i) i x) * u x‖ ≤ ‖g x‖ + B * ‖u x‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have hGs : ‖g x + (∑ i, d1 (zt i) i x) * u x‖ ^ 2 ≤ 2 * ‖g x‖ ^ 2 + 2 * B ^ 2 * ‖u x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hGn 2
      nlinarith [sq_nonneg (‖g x‖ - B * ‖u x‖)]
    have hHs : ∑ i, ‖-(zt i x) * u x‖ ^ 2 ≤ n * (B ^ 2 * ‖u x‖ ^ 2) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun i => ‖-(zt i x) * u x‖ ^ 2)
        (B ^ 2 * ‖u x‖ ^ 2) (fun i _ => by
          rw [norm_mul, norm_neg, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hzk i) 2)
            (by positivity))
      simpa using this
    have h1 : 0 ≤ ‖u x‖ ^ 2 := by positivity
    have h2 : 0 ≤ ‖g x‖ ^ 2 := by positivity
    have h3 : 0 ≤ B ^ 2 * ‖u x‖ ^ 2 := by positivity
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [B1]
    have h4 : 0 ≤ B ^ 2 * ‖g x‖ ^ 2 := by positivity
    nlinarith [mul_nonneg hn h3, mul_nonneg hn h4]
  have iL : Integrable (fun x => ‖u x‖ ^ 2 + ‖g x + (∑ i, d1 (zt i) i x) * u x‖ ^ 2 +
      ∑ i, ‖-(zt i x) * u x‖ ^ 2) (volume.restrict S) :=
    ((hu.norm.integrable_sq.add hGc.norm.integrable_sq).add
      (integrable_finsetSum _ fun i _ => (hHc i).norm.integrable_sq)).integrableOn
  have iR : Integrable (fun x => B1 * (‖u x‖ ^ 2 + ‖g x‖ ^ 2)) (volume.restrict S) :=
    ((hu.norm.integrable_sq.add hg.norm.integrable_sq).const_mul B1).integrableOn
  have := setIntegral_mono_on iL iR hS.measurableSet hST
  rw [integral_const_mul] at this
  calc C1 * _ ≤ C1 * (B1 * ∫ x in S, (‖u x‖ ^ 2 + ‖g x‖ ^ 2)) := mul_le_mul_of_nonneg_left this hC1
    _ = _ := by ring



open LocalCalderon.Thm21.IH in
/-- Pass the coordinate gradient estimate to the already chosen weak
Fréchet jet on the smaller compact set. -/
theorem caseI_grad_of_coordinate_estimate {O : Opens (E n)} {K K₁ S : Set (E n)}
    (hKK₁ : K ⊆ interior K₁) (hK₁O : K₁ ⊆ O)
    {u w src : E n → ℂ} {Dw : E n → E n →L[ℝ] ℂ}
    (hDw : TauCeti.HasWeakFDerivOn volume O w Dw)
    (hDwK : MemLp Dw 2 (volume.restrict K)) (huw : u =ᵐ[volume.restrict (interior K₁)] w)
    {G : Fin n → E n → ℂ} (hG : ∀ k, MemLp (G k) 2 (volume.restrict K₁))
    (hGu : TauCeti.HasWeakFDerivOn volume (⟨interior K₁, isOpen_interior⟩ : Opens (E n)) u (DuOf G))
    {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∫ x in K₁, ∑ k, ‖G k x‖ ^ 2 ≤ C * ∫ x in S, (‖w x‖ ^ 2 + ‖src x‖ ^ 2))
    (hw : MemLp w 2 (volume.restrict S)) (hs : MemLp src 2 (volume.restrict S)) :
    (eLpNorm Dw 2 (volume.restrict K)).toReal ≤ Real.sqrt ((n : ℝ) * C) *
      ((eLpNorm w 2 (volume.restrict S)).toReal + (eLpNorm src 2 (volume.restrict S)).toReal) := by
  have hV : (⟨interior K₁, isOpen_interior⟩ : Opens (E n)) ≤ O :=
    interior_subset.trans hK₁O
  have hEq : Dw =ᵐ[volume.restrict K] DuOf G :=
    ae_restrict_of_ae_restrict_of_subset hKK₁ ((hDw.mono hV).ae_eq (hGu.congr_ae huw))
  have hInt₁ : Integrable (fun x => ∑ k, ‖G k x‖ ^ 2) (volume.restrict K₁) :=
    integrable_finsetSum _ fun k _ => (hG k).norm.integrable_sq
  have hIntK := hInt₁.mono_measure (Measure.restrict_mono (hKK₁.trans interior_subset) le_rfl)
  have hN : ∫ x in K, ‖Dw x‖ ^ 2 ≤ (n : ℝ) * ∫ x in K₁, ∑ k, ‖G k x‖ ^ 2 := by
    calc
      _ ≤ ∫ x in K, (n : ℝ) * ∑ k, ‖G k x‖ ^ 2 := by
        refine integral_mono_ae hDwK.norm.integrable_sq (hIntK.const_mul _) ?_
        filter_upwards [hEq] with x hx
        rw [hx]
        exact sq_DuOf_le G x
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hInt₁ (Eventually.of_forall fun _ => by positivity)
          (Eventually.of_forall (hKK₁.trans interior_subset))) (Nat.cast_nonneg n)
  have hSq := hN.trans (mul_le_mul_of_nonneg_left hBound (Nat.cast_nonneg n))
  rw [integral_add hw.norm.integrable_sq hs.norm.integrable_sq, int_sq_eq_gen hDwK,
    int_sq_eq_gen hw, int_sq_eq_gen hs, ← mul_assoc] at hSq
  refine (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine hSq.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg n) hC))
  nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := eLpNorm w 2 (volume.restrict S)))
    (ENNReal.toReal_nonneg (a := eLpNorm src 2 (volume.restrict S)))]


private theorem caseI_contDiff_family_d1 {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → E n → F} (h : ContDiff ℝ ∞ (fun p : V × E n => f p.1 p.2)) (i : Fin n) :
    ContDiff ℝ ∞ (fun p : V × E n => d1 (f p.1) i p.2) := by
  let G := fun p : V × E n => f p.1 p.2
  have hEq (p : V × E n) : d1 (f p.1) i p.2 = fderiv ℝ G p (0, axis i) := by
    have hEmb : HasFDerivAt (fun z : E n => (p.1,z))
        (ContinuousLinearMap.inr ℝ V (E n)) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hFin := (h.differentiable (by simp) p).hasFDerivAt.comp p.2 hEmb
    change fderiv ℝ (G ∘ fun z : E n => (p.1,z)) p.2 (axis i) = _
    rw [hFin.fderiv]
    rfl
  simp_rw [hEq]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

open LocalCalderon.Thm21.IH in
set_option maxHeartbeats 6000000 in
/-- A uniform interior gradient bound for the normalized crossing factors.
The cutoff and coercivity are chosen on compact sets before the dilation. -/
theorem caseI_gradient_atScale_inhom {L : Op n} {U Ω : Opens (E n)} (hL : L.Admissible U)
    {g : MetricField n} (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    (hLa : ∀ x ∈ U, L.a x = cplx (g x)⁻¹) (hc : ∀ x ∈ U, L.c x = 0)
    (hΩ : IsCompact (closure (Ω : Set (E n))))
    {K S : Set (E n)} (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hSΩ : S ⊆ Ω) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ p : E n × ℝ in 𝓝 (0,0), 0 < p.2 →
      ∀ w src Dw D2w, MemLp w 2 (volume.restrict Ω) → MemLp src 2 (volume.restrict Ω) →
      VeryWeakSol (C8.opAtScale L p.1 p.2) Ω w src → H2Loc Ω w Dw D2w →
      (eLpNorm Dw 2 (volume.restrict K)).toReal ≤ C *
        ((eLpNorm w 2 (volume.restrict S)).toReal + (eLpNorm src 2 (volume.restrict S)).toReal) := by
  obtain ⟨S₀, hS₀, hKS₀, hS₀S⟩ := exists_compact_between hK hS hKS
  obtain ⟨K₁, hK₁, hKK₁, hK₁S₀⟩ := exists_compact_between hK isOpen_interior hKS₀
  obtain ⟨K₃, hK₃, hS₀K₃, hK₃Ω⟩ := exists_compact_between hS₀ Ω.isOpen (hS₀S.trans hSΩ)
  obtain ⟨χ, hχ, hχRange, hχ1, hχc, hχΩ⟩ := hK₃.exists_contDiff_cutoff Ω.isOpen hK₃Ω
  obtain ⟨ζ, hζ, hζRange, hζ1, hζc, hζS⟩ := hK₁.exists_contDiff_cutoff isOpen_interior hK₁S₀
  have hζK₁ (x) (hx : x ∈ K₁) : ζ x = 1 := interior_subset (hζ1 hx)
  have hζB (x : E n) : |ζ x| ≤ 1 := by
    have hh : ζ x ∈ Icc (0 : ℝ) 1 := hζRange ⟨x, rfl⟩
    rw [abs_of_nonneg hh.1]
    exact hh.2
  obtain ⟨δ, hδ, hδS⟩ := hζc.isCompact.exists_cthickening_subset_open isOpen_interior hζS
  have hδO : ∀ x ∈ tsupport ζ, _root_.Metric.closedBall x δ ⊆ interior K₃ := fun x hx =>
    (_root_.Metric.closedBall_subset_cthickening hx δ).trans (hδS.trans (interior_subset.trans hS₀K₃))
  obtain ⟨B₁, hB₁, hζD⟩ := exists_d1_bound hζ hζc
  obtain ⟨R, hR, hRU⟩ := _root_.Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds h0)
  let Q := _root_.Metric.closedBall (0 : E n) (R/2)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQU : Q ⊆ U := (_root_.Metric.closedBall_subset_ball (half_lt_self hR)).trans hRU
  have hginv (i k : Fin n) : ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i k) U :=
    Global.GP.contDiffOn_inv_entry hg i k
  obtain ⟨ar, har, hsym, hareq⟩ :=
    Carleman.exists_global_principal U.isOpen hg hginv hQ hQU
  let f (p : (E n × ℝ) × E n) := GB.affine p.1.1 p.1.2 p.2
  have hf : ContDiff ℝ ∞ f := by unfold f GB.affine; fun_prop
  have hNear : ∀ᶠ p : E n × ℝ in 𝓝 (0,0), ∀ x ∈ closure (Ω : Set (E n)), f (p,x) ∈ Q := by
    apply hΩ.eventually_forall_of_forall_eventually
    intro x hx
    have hz : f ((0,0),x) = 0 := by simp [f, GB.affine]
    have hv : _root_.Metric.ball (0 : E n) (R/2) ∈ 𝓝 (f ((0,0),x)) := by
      rw [hz]
      exact _root_.Metric.ball_mem_nhds 0 (half_pos hR)
    exact (hf.continuous.continuousAt.eventually hv).mono fun _ hx => _root_.Metric.ball_subset_closedBall hx
  let a (p : E n × ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i k => ar i k (f (p,x)))
  have ha (p : E n × ℝ) (i k : Fin n) : ContDiff ℝ ∞ (fun x => a p x i k) :=
    (har i k).comp (GB.affine_contDiff p.1 p.2)
  have haSym (p : E n × ℝ) (x : E n) (i k : Fin n) : a p x i k = a p x k i :=
    congrFun (hsym i k) (f (p,x))
  let m (p : E n × ℝ) := mt χ (a p)
  have hm (p : E n × ℝ) : MCoef (m p) :=
    mcoef_mt Ω.isOpen hχ hχc hχΩ (fun i k => (ha p i k).contDiffOn) (fun x _ => haSym p x)
  have hmC (i k : Fin n) : ContDiff ℝ ∞ (fun p : (E n × ℝ) × E n => m p.1 p.2 i k) :=
    (hχ.comp contDiff_snd).mul ((har i k).comp hf)
  let N (x : E n) := Matrix.of (fun i k => ar i k x)
  have hNpd (x : E n) (hx : x ∈ Q) : (N x).PosDef := by
    have he : N x = (g x)⁻¹ := by ext i k; exact (hareq x hx).self_of_nhds i k
    rw [he]
    exact (hg.2 x (hQU hx)).inv
  obtain ⟨lam, hlam, hEll⟩ := exists_coerc (m := N) (fun i k => (har i k).continuous) hQ hNpd
  have hArC (x : E n) : Continuous (fun y : E n => ∑ i, ∑ k, |ar i k y|) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => (har i k).continuous.abs
  obtain ⟨M₀, hM₀⟩ := Carleman.exists_upper_of_compact hQ (hArC 0).continuousOn
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hM' (p : E n × ℝ) (hp : ∀ x ∈ closure (Ω : Set (E n)), f (p,x) ∈ Q) (x : E n) (i k : Fin n) :
      |m p x i k| ≤ M := by
    by_cases hx : x ∈ tsupport χ
    · have hxQ := hp x (subset_closure (hχΩ hx))
      have hχB : |χ x| ≤ 1 := by
        have hh : χ x ∈ Icc (0 : ℝ) 1 := hχRange ⟨x, rfl⟩
        rw [abs_of_nonneg hh.1]
        exact hh.2
      have hA : |ar i k (f (p,x))| ≤ M := by
        calc
          _ ≤ ∑ k, |ar i k (f (p,x))| :=
            Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
          _ ≤ ∑ i, ∑ k, |ar i k (f (p,x))| :=
            Finset.single_le_sum (f := fun i : Fin n => ∑ k : Fin n, |ar i k (f (p,x))|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          _ ≤ M := (le_abs_self _).trans ((hM₀ _ hxQ).trans (le_max_right _ _))
      change |χ x * ar i k (f (p,x))| ≤ M
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hχB).trans hA
    · simp [m, IH.mt, image_eq_zero_of_notMem_tsupport hx, hM]
  let La (p : E n × ℝ) := C8.opAtScale L p.1 p.2
  let zt' (p : E n × ℝ) := zt χ (a p) (La p) (fun _ => 1)
  obtain ⟨χr, hχr, _, hχr1, _, hχrU⟩ := hQ.exists_contDiff_cutoff U.isOpen hQU
  let br (i : Fin n) (x : E n) : ℂ := (χr x : ℂ) * L.b x i
  have hbr (i : Fin n) : ContDiff ℝ ∞ (br i) :=
    contDiff_of_ts U.isOpen ((Complex.ofRealCLM.contDiff.comp hχr).contDiffOn.mul (hL.2.1 i))
      (tsupport_mul_subset_left.trans ((tsupport_comp_subset Complex.ofReal_zero χr).trans hχrU))
  let z (p : E n × ℝ) (i : Fin n) (x : E n) : ℂ :=
    (nuv (m p) i x : ℂ) + (χ x : ℂ) * (p.2 : ℂ) * br i (f (p,x))
  have hzEq (p : E n × ℝ) (hp : ∀ x ∈ closure (Ω : Set (E n)), f (p,x) ∈ Q) :
      z p = zt' p := by
    funext i x
    by_cases hx : x ∈ tsupport χ
    · have hχOne : χr (f (p,x)) = 1 := interior_subset (hχr1 (hp x (subset_closure (hχΩ hx))))
      simp [z, zt', zt, m, bt, La, C8.opAtScale, br, f, hχOne, mul_assoc]
    · simp [z, zt', zt, m, bt, image_eq_zero_of_notMem_tsupport hx]
  have hzC (i : Fin n) : ContDiff ℝ ∞ (fun p : (E n × ℝ) × E n => z p.1 i p.2) := by
    have hmd (k i : Fin n) := caseI_contDiff_family_d1 (f := fun p x => m p x i k) (hmC i k) k
    have hd : ContDiff ℝ ∞ (fun p : (E n × ℝ) × E n => nuv (m p.1) i p.2) := by
      unfold nuv
      exact ContDiff.sum (fun k _ => hmd k i)
    exact (Complex.ofRealCLM.contDiff.comp hd).add
      (((Complex.ofRealCLM.contDiff.comp (hχ.comp contDiff_snd)).mul
        (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst))).mul ((hbr i).comp hf))
  let phi (p : (E n × ℝ) × E n) := Phi (m p.1) (z p.1) p.2
  have hPhiC : Continuous phi := by
    change Continuous (fun p : (E n × ℝ) × E n => Phi (m p.1) (z p.1) p.2)
    have hzd (i k : Fin n) := caseI_contDiff_family_d1 (f := fun p x => z p i x) (hzC i) k
    have hmd (i k l : Fin n) := caseI_contDiff_family_d1 (f := fun p x => m p x i k) (hmC i k) l
    unfold Phi
    exact ((continuous_finsetSum _ fun i _ => (hzC i).continuous.norm).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => (hzd i k).continuous.norm)).add
      (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        continuous_finsetSum _ fun l _ => (hmd i k l).continuous.abs)
  let f₀ (x : E n) : (E n × ℝ) × E n := ((0,0),x)
  have hf₀ : Continuous f₀ := continuous_const.prodMk continuous_id
  have hPhi₀ : Continuous (phi ∘ f₀) := Continuous.comp hPhiC hf₀
  obtain ⟨B₀, hB₀⟩ := Carleman.exists_upper_of_compact hS₀ hPhi₀.continuousOn
  let B := max 0 B₀ + 1
  have hB : 0 ≤ B := by dsimp [B]; exact add_nonneg (le_max_left _ _) zero_le_one
  have hPhi : ∀ᶠ p : E n × ℝ in 𝓝 (0,0), ∀ x ∈ S₀, Phi (m p) (z p) x ≤ B := by
    apply hS₀.eventually_forall_of_forall_eventually
    intro x hx
    have hh : Phi (m (0,0)) (z (0,0)) x < B :=
      ((le_abs_self _).trans ((hB₀ x hx).trans (le_max_right _ _))).trans_lt (lt_add_one _)
    have hlt : phi ((0,0),x) < B := hh
    exact (hPhiC.continuousAt.eventually_lt continuousAt_const hlt).mono fun _ h => h.le
  let C1 := 4 * pwC n lam M 1 B₁ / (3 * lam)
  let C2 := 3 + 2 * B ^ 2 + n * B ^ 2
  have hC1 : 0 ≤ C1 := by dsimp [C1, pwC]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  refine ⟨Real.sqrt ((n : ℝ) * (C1 * C2)), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hNear, hPhi] with p hpNear hpPhi hpr w src Dw D2w hw hsrc hWeak hH2
  have hmap (x : E n) (hx : x ∈ Ω) : f (p,x) ∈ U := hQU (hpNear x (subset_closure hx))
  have hAd : (La p).Admissible Ω :=
    Inhom.admissible_subset (C8.admissible_opAtScale hL p.1 hpr) hmap
  have hLa' (x) (hx : x ∈ Ω) (i k) : (La p).a x i k = (1 : ℂ) * (a p x i k : ℂ) := by
    change L.a (f (p,x)) i k = _
    rw [hLa _ (hmap x hx), one_mul]
    exact congrArg (fun v : ℝ => (v : ℂ)) ((hareq _ (hpNear x (subset_closure hx))).self_of_nhds i k).symm
  have hcz (x) (hx : x ∈ Ω) : (La p).c x = 0 := by
    change (p.2 : ℂ)^2 * L.c (f (p,x)) = 0
    rw [hc _ (hmap x hx), mul_zero]
  have hzt (i : Fin n) : ContDiff ℝ ∞ (zt' p i) := by
    rw [← hzEq p hpNear]
    let slice (x : E n) : (E n × ℝ) × E n := (p,x)
    have hs : ContDiff ℝ ∞ slice := contDiff_const.prodMk contDiff_id
    change ContDiff ℝ ∞ ((fun q : (E n × ℝ) × E n => z q.1 i q.2) ∘ slice)
    exact ContDiff.comp (hzC i) hs
  have hztc (i : Fin n) : HasCompactSupport (zt' p i) := hasCompactSupport_zt (hm p) hχc (La p) _ i
  have hℓ (x) (hx : x ∈ tsupport ζ) (ξ : Fin n → ℝ) : lam * ∑ k, ξ k ^ 2 ≤ qf (m p) x ξ := by
    have hx₀ : x ∈ S₀ := interior_subset (hζS hx)
    have hx₃ : x ∈ K₃ := interior_subset (hS₀K₃ hx₀)
    have hχx : χ x = 1 := interior_subset (hχ1 hx₃)
    have he : m p x = N (f (p,x)) := by simp [m, IH.mt, hχx, a, N]
    unfold qf
    rw [he]
    exact hEll _ (hpNear x (subset_closure (hK₃Ω hx₃))) ξ
  let V : Opens (E n) := ⟨interior K₃, isOpen_interior⟩
  let u := K₃.indicator w
  let g₀ := K₃.indicator src
  have hu : MemLp u 2 volume := memLp_ind hK₃ (hw.mono_measure (Measure.restrict_mono hK₃Ω le_rfl))
  have hg₀ : MemLp g₀ 2 volume := memLp_ind hK₃ (hsrc.mono_measure (Measure.restrict_mono hK₃Ω le_rfl))
  have hcu : (fun x => (La p).c x * u x) = 0 := by
    funext x
    by_cases hx : x ∈ K₃
    · simp [hcz x (hK₃Ω hx)]
    · simp [u, hx]
  have hrel (ψ : E n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψV : tsupport ψ ⊆ V) :
      ∫ x, u x * (-(Zt (m p) ψ x) - ∑ i, d1 (fun z => zt' p i z * ψ z) i x) =
        ∫ x, g₀ x * ψ x := by
    have hf0 : MemLp (K₃.indicator (fun x : E n => src x / 1)) 2 volume := by
      simpa only [div_one] using hg₀
    have hcu0 : MemLp (fun x => (La p).c x / 1 * K₃.indicator w x) 2 volume := by
      simpa only [div_one, ← show u = K₃.indicator w from rfl, hcu] using
        (MemLp.zero : MemLp (0 : E n → ℂ) 2 volume)
    have H := hrel_of_vws (L := La p) Ω.isOpen (κ := fun _ => (1 : ℂ))
      contDiffOn_const (fun _ _ => one_ne_zero) hAd.2.1 hLa' hχ hχc hχΩ (hm p)
      (fun x hx => interior_subset (hχ1 (interior_subset hx))) (K₁ := K₃) interior_subset
      (u := w) (f := src) hWeak.2 hu hf0 hcu0 hψ hψc hψV
    change (∫ x, u x * (-(Zt (m p) ψ x) - ∑ i, d1 (fun z => zt' p i z * ψ z) i x)) =
      ∫ x, (K₃.indicator (fun x : E n => src x / 1) x - (La p).c x / 1 * u x) * ψ x at H
    have hcu' (x : E n) : (La p).c x * u x = 0 := congrFun hcu x
    simpa only [div_one, hcu', sub_zero] using H
  obtain ⟨Du, hDu, hDuWeak, hDuBound⟩ := caseI_stage1_with_bounds (hm p) hzt hztc (O := V)
    hK₁ hS₀ hζ hζc hζK₁ (hζS.trans interior_subset) hδ hδO hM (hM' p hpNear)
    hB₁ hζB hζD hlam hℓ hB (fun x hx => by rw [← hzEq p hpNear]; exact hpPhi x hx)
    u g₀ hu hg₀ hrel
  have hK₁₃ : K₁ ⊆ K₃ := (hK₁S₀.trans interior_subset).trans (hS₀K₃.trans interior_subset)
  have huw : u =ᵐ[volume.restrict (interior K₁)] w :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun x hx => indicator_of_mem (hK₁₃ (interior_subset hx)) _
  have hD : MemLp Dw 2 (volume.restrict K) := hH2.1.2.1 _ (hKS.trans hSΩ) hK
  have hwS₀ := hw.mono_measure (Measure.restrict_mono (hS₀S.trans hSΩ) le_rfl)
  have hsS₀ := hsrc.mono_measure (Measure.restrict_mono (hS₀S.trans hSΩ) le_rfl)
  have hWBound : ∫ x in K₁, ∑ k, ‖Du k x‖ ^ 2 ≤ C1 * C2 * ∫ x in S₀, (‖w x‖ ^ 2 + ‖src x‖ ^ 2) := by
    apply hDuBound.trans_eq
    congr 1
    refine setIntegral_congr_fun hS₀.measurableSet fun x hx => ?_
    simp [u, g₀, interior_subset (hS₀K₃ hx)]
  exact (caseI_grad_of_coordinate_estimate hKK₁ (hK₁₃.trans hK₃Ω) hH2.1.2.2
    hD huw hDu (hDuWeak _ interior_subset) (mul_nonneg hC1 hC2) hWBound hwS₀ hsS₀).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (PG.toReal_eLpNorm_mono hS₀S (hw.mono_measure (Measure.restrict_mono hSΩ le_rfl)))
      (PG.toReal_eLpNorm_mono hS₀S (hsrc.mono_measure (Measure.restrict_mono hSΩ le_rfl)))) (Real.sqrt_nonneg _))

/-- The homogeneous crossing estimate is the zero-source specialization. -/
theorem caseI_gradient_atScale {L : Op n} {U Ω : Opens (E n)} (hL : L.Admissible U)
    {g : MetricField n} (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    (hLa : ∀ x ∈ U, L.a x = cplx (g x)⁻¹) (hc : ∀ x ∈ U, L.c x = 0)
    (hΩ : IsCompact (closure (Ω : Set (E n))))
    {K S : Set (E n)} (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) (hSΩ : S ⊆ Ω) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ p : E n × ℝ in 𝓝 (0,0), 0 < p.2 →
      ∀ w Dw D2w, L2Sol (C8.opAtScale L p.1 p.2).appT Ω w → H2Loc Ω w Dw D2w →
      (eLpNorm Dw 2 (volume.restrict K)).toReal ≤ C * (eLpNorm w 2 (volume.restrict S)).toReal := by
  obtain ⟨C,hC,hI⟩ := caseI_gradient_atScale_inhom hL hg h0 hLa hc hΩ hK hS hKS hSΩ
  refine ⟨C,hC,hI.mono ?_⟩
  intro p hp hr w Dw D2w hw hH2
  simpa only [eLpNorm_zero, ENNReal.toReal_zero, add_zero] using
    hp hr w 0 Dw D2w hw.1 MemLp.zero (PG.vws_of_l2sol hw) hH2

#print axioms caseI_gradient_atScale_inhom

/-- Uniform quantitative interpolation on a fixed normalized cutoff. -/
theorem caseI_interp_atScale {L : Op n} {U Ω : Opens (E n)} (hL : L.Admissible U)
    {g : MetricField n} (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    (hLa : ∀ x ∈ U, L.a x = cplx (g x)⁻¹) (hc : ∀ x ∈ U, L.c x = 0)
    (hΩ : IsCompact (closure (Ω : Set (E n)))) {ψ χ : E n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ)
    {K Sc O S : Set (E n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hχK : tsupport χ ⊆ K) (hO : IsOpen O) (hOΩ : O ⊆ Ω)
    (hSc : IsCompact Sc) (hS : IsOpen S) (hSΩ : S ⊆ Ω) (hScS : Sc ⊆ S)
    {bbot bO btop : ℝ} (h1 : bbot < bO) (h2 : bO < btop)
    (hχO : ∀ x ∈ O, χ x = 1) (hψO : ∀ x ∈ O, bO ≤ ψ x)
    (hψK : ∀ x ∈ K, ψ x ≤ btop)
    (hcut : ∀ x ∈ K, x ∉ Sc → bbot < ψ x →
      fderiv ℝ χ x = 0 ∧ fderiv ℝ (fderiv ℝ χ) x = 0)
    (hstrict : ∀ x ∈ K, StrictAt (fun _ => g 0) ψ x) :
    ∃ C > (0 : ℝ), ∀ᶠ p : E n × ℝ in 𝓝 (0,0), 0 < p.2 →
      ∀ w, L2Sol (C8.opAtScale L p.1 p.2).appT Ω w →
        (eLpNorm w 2 (volume.restrict O)).toReal ≤ C *
        (eLpNorm w 2 (volume.restrict S)).toReal ^ ((bO - bbot) / (btop - bbot)) *
        (eLpNorm w 2 (volume.restrict (Ω : Set (E n)))).toReal ^
          (1 - (bO - bbot) / (btop - bbot)) := by
  obtain ⟨Cc, τ₀, hCc, hCar⟩ := caseI_carleman_atScale hL hg h0 hLa hc hΩ hψ hK hKΩ hstrict
  obtain ⟨C₁, hC₁, hGrad₁⟩ := caseI_gradient_atScale hL hg h0 hLa hc hΩ hSc hS hScS hSΩ
  obtain ⟨C₂, hC₂, hGrad₂⟩ := caseI_gradient_atScale hL hg h0 hLa hc hΩ hK Ω.isOpen hKΩ
    (Subset.rfl : (Ω : Set (E n)) ⊆ Ω)
  let f (p : (E n × ℝ) × E n) := GB.affine p.1.1 p.1.2 p.2
  have hf : Continuous f := by unfold f GB.affine; fun_prop
  have hf0 (x : E n) : f ((0,0),x) = 0 := by simp [f, GB.affine]
  have hNear : ∀ᶠ p : E n × ℝ in 𝓝 (0,0), ∀ x ∈ closure (Ω : Set (E n)), f (p,x) ∈ U := by
    apply hΩ.eventually_forall_of_forall_eventually
    intro x _
    exact hf.continuousAt.eventually (U.isOpen.mem_nhds (by rw [hf0]; exact h0))
  let La (p : E n × ℝ) := C8.opAtScale L p.1 p.2
  let Mfun (p : (E n × ℝ) × E n) := PG.commBd (La p.1) χ p.2
  have hMfun (x : E n) : ContinuousAt Mfun ((0,0),x) := by
    have ha (i k : Fin n) : ContinuousAt (fun p : (E n × ℝ) × E n => La p.1 |>.a p.2 i k) ((0,0),x) := by
      change ContinuousAt (fun p => L.a (f p) i k) ((0,0),x)
      exact ((hL.1 i k).continuousOn.continuousAt (U.isOpen.mem_nhds (by rw [hf0]; exact h0))).comp hf.continuousAt
    have hb (i : Fin n) : ContinuousAt (fun p : (E n × ℝ) × E n => La p.1 |>.b p.2 i) ((0,0),x) := by
      change ContinuousAt (fun p => (p.1.2 : ℂ) * L.b (f p) i) ((0,0),x)
      exact (show Continuous (fun p : (E n × ℝ) × E n => (p.1.2 : ℂ)) by fun_prop).continuousAt.mul
        (((hL.2.1 i).continuousOn.continuousAt (U.isOpen.mem_nhds (by rw [hf0]; exact h0))).comp hf.continuousAt)
    have hd := (hχ.fderiv_right (m := ∞) (by simp)).continuous
    have hdd := ((hχ.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous
    have hd' := (hd.comp (continuous_snd : Continuous (Prod.snd : (E n × ℝ) × E n → E n))).continuousAt
      (x := ((0,0),x))
    have hdd' := (hdd.comp (continuous_snd : Continuous (Prod.snd : (E n × ℝ) × E n → E n))).continuousAt
      (x := ((0,0),x))
    unfold Mfun PG.commBd
    exact (caseI_continuousAt_sum _ fun i _ => caseI_continuousAt_sum _ fun k _ =>
      (ha i k).norm.mul ((continuousAt_const.mul hd'.norm).add hdd'.norm)).add
        (caseI_continuousAt_sum _ fun i _ => (hb i).norm.mul hd'.norm)
  have hMfun₀ : ContinuousOn (fun x : E n => Mfun ((0,0),x)) K := fun x _ =>
    ((hMfun x).comp (show ContinuousAt (fun x : E n => ((0,0),x)) x by fun_prop)).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := Carleman.exists_upper_of_compact hK hMfun₀
  let M := M₀ + 1
  have hM : ∀ᶠ p : E n × ℝ in 𝓝 (0,0), ∀ x ∈ K, ‖Mfun (p,x)‖ ≤ M := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hm : ‖Mfun ((0,0),x)‖ < M := by
      rw [Real.norm_eq_abs]
      exact (hM₀ x hx).trans_lt (lt_add_one _)
    exact ((hMfun x).norm.eventually_lt continuousAt_const hm).mono fun _ h => h.le
  let D := max Cc 0 * (2 * M ^ 2) * (max C₁ 0 ^ 2 + max C₂ 0 ^ 2 + 1)
  let C := max (2 * Real.sqrt D) (Real.exp ((bO - bbot) * max (max τ₀ 1) 0))
  refine ⟨C, lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _), ?_⟩
  filter_upwards [hNear, hCar, hGrad₁, hGrad₂, hM] with p hpNear hpCar hpG₁ hpG₂ hpM hpr
  have hAd : (La p).Admissible Ω :=
    Inhom.admissible_subset (C8.admissible_opAtScale hL p.1 hpr)
      (fun x hx => hpNear x (subset_closure hx))
  apply PG.interp_cutoff_with_bounds hAd hψ hχ hK hKΩ hχK hO hOΩ hSc hSΩ hScS
    h1 h2 hχO hψO hψK hcut (hpCar hpr) ?_ hpM
  intro w Dw D2w hw hH2
  rw [max_eq_left hC₁, max_eq_left hC₂]
  exact ⟨hpG₁ hpr w Dw D2w hw hH2, hpG₂ hpr w Dw D2w hw hH2⟩

/-- Changing the sign of the divergence-free drift gives the transposed
balanced equation after affine scaling. -/
theorem caseI_scaled_balanced_l2sol_transpose {U Ω : Opens (E n)}
    {D : E n → Matrix (Fin n) (Fin n) ℂ} {b : E n → Fin n → ℂ}
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun x => D x i k) U)
    (hs : ∀ x ∈ U, ∀ i k, D x i k = D x k i)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U)
    (hdiv : ∀ x ∈ U, ∑ i, d1 (fun w => b w i) i x = 0)
    {a : E n} {r : ℝ} (hr : r ≠ 0) (hmap : MapsTo (GB.affine a r) Ω U)
    {w : E n → ℂ} (hw : L2Sol (C8.opAtScale (balancedOp D b) a r).app Ω w) :
    L2Sol (C8.opAtScale (balancedOp D (-b)) a r).appT Ω w := by
  refine ⟨hw.1, fun φ hφ hφc hφs => ?_⟩
  have he : (C8.opAtScale (balancedOp D (-b)) a r).appT φ =
      (C8.opAtScale (balancedOp D b) a r).app φ := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [← caseI_balanced_eq_atScale D (-b) a hr, ← caseI_balanced_eq_atScale D b a hr]
      let Dr := D ∘ GB.affine a r
      let br (x : E n) (i : Fin n) := (r : ℂ) * b (GB.affine a r x) i
      have hDr (i k : Fin n) : ContDiffOn ℝ ∞ (fun z => Dr z i k) Ω :=
        (hD i k).comp (GB.affine_contDiff a r).contDiffOn hmap
      have hbr (i : Fin n) : ContDiffOn ℝ ∞ (fun z => (-br) z i) Ω := by
        simpa only [Pi.neg_apply, br, Function.comp_apply] using
          ((contDiffOn_const (c := (r : ℂ))).mul ((hb i).comp (GB.affine_contDiff a r).contDiffOn hmap)).neg
      have hd (x : E n) (hx : x ∈ Ω) : ∑ i, d1 (fun z => (-br) z i) i x = 0 := by
        simp only [Pi.neg_apply, PU.d1_neg', Finset.sum_neg_distrib, neg_eq_zero]
        exact caseI_div_free_atScale hb hdiv a r (hmap hx)
      have hneg : (fun x i => (r : ℂ) * (-b) (GB.affine a r x) i) = -br := by
        funext x i
        simp [br]
      rw [hneg]
      simpa only [neg_neg] using caseI_balanced_appT_neg hDr
        (fun z hz => hs _ (hmap hz)) hbr hd hx (hφ.contDiffAt.of_le (by simp))
    · rw [Global.Thm21.appT_eq_zero_of_not_mem_tsupport _ (fun h => hx (hφs h)),
        ← app_local _ (ev_zero_of_notMem (fun h => hx (hφs h)))]
  rw [he]
  exact hw.2 φ hφ hφc hφs

/-- With the physical balanced operator supplied, retain a numerical
interpolation constant for either crossing factor after scaling. -/
theorem caseI_balanced_interp_atScale {U Ω : Opens (E n)}
    {g : MetricField n} (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    {κ : E n → ℂ} (hκ : ContDiffOn ℝ ∞ κ U) (hκ0 : ∀ x ∈ U, κ x ≠ 0)
    {b : E n → Fin n → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U)
    (hdiv : ∀ x ∈ U, ∑ i, d1 (fun z => b z i) i x = 0) (transposeTest : Bool)
    (hΩ : IsCompact (closure (Ω : Set (E n)))) {ψ χ : E n → ℝ} {K Sc O S : Set (E n)}
    {a₀ b₀ c₀ : ℝ} (cut : PG.CutData (fun _ => g 0) ψ χ Ω K Sc O S a₀ b₀ c₀) :
    let L := balancedOp (Dbal κ g) b
    let σ := (b₀ - a₀) / (c₀ - a₀)
    ∃ C > (0 : ℝ), ∀ᶠ p : E n × ℝ in 𝓝 (0,0), 0 < p.2 →
      ∀ w, L2Sol (if transposeTest then (C8.opAtScale L p.1 p.2).appT
                    else (C8.opAtScale L p.1 p.2).app) Ω w →
        (eLpNorm w 2 (volume.restrict O)).toReal ≤ C *
        (eLpNorm w 2 (volume.restrict S)).toReal ^ σ *
        (eLpNorm w 2 (volume.restrict (Ω : Set (E n)))).toReal ^ (1 - σ) := by
  dsimp only
  let bn := if transposeTest then b else -b
  let Lb := balancedOp (Dbal κ g) bn
  have hbn : ∀ i, ContDiffOn ℝ ∞ (fun x => bn x i) U := by
    intro i
    cases transposeTest
    · simpa [bn] using (hb i).neg
    · simpa [bn] using hb i
  have hLb : Lb.Admissible U := caseI_balanced_admissible hg hκ hκ0 hbn
  let μ : E n → ℂ := fun x => κ x * (Jg g x : ℂ)
  have hμ : ContDiffOn ℝ ∞ μ U :=
    hκ.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_Jg hg))
  have hμ0 (x : E n) (hx : x ∈ U) : μ x ≠ 0 :=
    mul_ne_zero (hκ0 x hx) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne')
  let N := Nrm μ Lb
  have hN : N.Admissible U := PG.nrm_admissible hLb hμ hμ0
  have hpr (x : E n) (_ : x ∈ U) : Lb.a x = μ x • cplx (g x)⁻¹ := by
    ext i k
    simp [Lb, balancedOp, Dbal, Dg, μ, cplx, Matrix.smul_apply, mul_assoc]
  have hNa (x : E n) (hx : x ∈ U) : N.a x = cplx (g x)⁻¹ :=
    PG.nrm_a hpr hμ0 x hx
  obtain ⟨C, hC, hI⟩ := caseI_interp_atScale hN hg h0 hNa (fun x _ => mul_zero _)
    hΩ cut.hψ cut.hχ cut.hK cut.hKΩ cut.hχK cut.hO cut.hOΩ cut.hSc cut.hS cut.hSΩ
    cut.hScS cut.h1 cut.h2 cut.hχO cut.hψO cut.hψK cut.hcut cut.hstrict
  refine ⟨C, hC, ?_⟩
  filter_upwards [hI, C8.mapped_compact_near_zero hΩ U.isOpen h0] with p hp hpNear hr w hw
  have hmap : MapsTo (GB.affine p.1 p.2) Ω U := fun x hx => hpNear x (subset_closure hx)
  have hw' : L2Sol (C8.opAtScale Lb p.1 p.2).appT Ω w := by
    cases transposeTest
    · exact caseI_scaled_balanced_l2sol_transpose (caseI_tensor_smooth hg hκ)
        (fun _ hx => caseI_tensor_symm hg κ hx) hb hdiv hr.ne' hmap hw
    · exact hw
  have hScaleN : C8.opAtScale N p.1 p.2 =
      Nrm (μ ∘ GB.affine p.1 p.2) (C8.opAtScale Lb p.1 p.2) := by
    unfold C8.opAtScale N Nrm
    congr
    · funext x
      change (p.2 : ℂ) • ((μ (GB.affine p.1 p.2 x))⁻¹ • Lb.b (GB.affine p.1 p.2 x)) = _
      exact smul_comm (p.2 : ℂ) ((μ (GB.affine p.1 p.2 x))⁻¹) (Lb.b (GB.affine p.1 p.2 x))
    · funext x
      simp [Function.comp_apply, mul_left_comm]
  apply hp hr w
  rw [hScaleN]
  exact PG.l2sol_nrm (hμ.comp (GB.affine_contDiff _ _).contDiffOn hmap)
    (fun x hx => hμ0 _ (hmap hx)) hw'

#print axioms caseI_balanced_interp_atScale

/-- The two numerical interpolation estimates associated with a fixed crossing. -/
structure CaseICrossEstimates (X : C8.CrossPlan n) (L₁ L₂ : Op n) where
  σ₁ : ℝ
  σ₂ : ℝ
  C₁ : ℝ
  C₂ : ℝ
  σ₁_mem : σ₁ ∈ Ioo (0 : ℝ) 1
  σ₂_mem : σ₂ ∈ Ioo (0 : ℝ) 1
  σ_sum : 1 < σ₁ + σ₂
  estimate₁ : ∀ w, L2Sol L₁.appT X.Ω₁ w →
    (eLpNorm w 2 (volume.restrict X.O₁)).toReal ≤
      C₁ * (eLpNorm w 2 (volume.restrict X.S₁)).toReal ^ σ₁ *
        (eLpNorm w 2 (volume.restrict X.Ω₁)).toReal ^ (1 - σ₁)
  estimate₂ : ∀ w, L2Sol L₂.app X.Ω₂ w →
    (eLpNorm w 2 (volume.restrict X.O₂)).toReal ≤
      C₂ * (eLpNorm w 2 (volume.restrict X.S₂)).toReal ^ σ₂ *
        (eLpNorm w 2 (volume.restrict X.Ω₂)).toReal ^ (1 - σ₂)

@[expose] noncomputable def CaseICrossEstimates.const {X : C8.CrossPlan n} {L₁ L₂ : Op n}
    (G : CaseICrossEstimates X L₁ L₂) : ℝ :=
  let Kc := ENNReal.ofReal G.C₁ ^ (2 : ℝ) * ENNReal.ofReal G.C₂ ^ (2 : ℝ)
  let K₀ := 1 + 3 * Real.sqrt Kc.toReal / (1 - (1 / 2 : ℝ) ^ (G.σ₁ + G.σ₂ - 1))
  max K₀ 0 + 1

theorem caseI_cut_exponent {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (b - a) / (c - a) ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc)),
    (div_lt_one (sub_pos.mpr (hab.trans hbc))).mpr (sub_lt_sub_right hbc a)⟩

/-- Numerical C2 on the exact two cutoff supports frozen by the crossing
geometry. The common bound is chosen before affine scaling. -/
theorem caseI_cross_interp_atScale {X : C8.CrossPlan n} {U : Opens (E n)}
    {g : Fin 2 → MetricField n} {κ : Fin 2 → E n → ℂ} {b : Fin 2 → E n → Fin n → ℂ}
    (hg : ∀ j, SmoothElliptic U (g j)) (h0 : (0 : E n) ∈ U)
    (hκ : ∀ j, ContDiffOn ℝ ∞ (κ j) U) (hκ0 : ∀ j, ∀ x ∈ U, κ j x ≠ 0)
    (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) U)
    (hdiv : ∀ j, ∀ x ∈ U, ∑ i, d1 (fun z => b j z i) i x = 0)
    (W : C8.CrossCut X (fun _ => g 0 0) (fun _ => g 1 0)) :
    let L := fun j => balancedOp (Dbal (κ j) (g j)) (b j)
    ∃ K > (0 : ℝ), ∀ᶠ p : E n × ℝ in 𝓝 (0,0), 0 < p.2 →
        ∃ G : CaseICrossEstimates X (C8.opAtScale (L 0) p.1 p.2) (C8.opAtScale (L 1) p.1 p.2),
          G.const ≤ K := by
  let Ω₁ : Opens (E n) := ⟨X.Ω₁, X.open₁⟩
  let Ω₂ : Opens (E n) := ⟨X.Ω₂, X.open₂⟩
  obtain ⟨C₁, _, hI₁⟩ := caseI_balanced_interp_atScale (Ω := Ω₁)
    (hg 0) h0 (hκ 0) (hκ0 0) (hb 0) (hdiv 0) true X.bd₁.isCompact_closure W.cut₁
  obtain ⟨C₂, _, hI₂⟩ := caseI_balanced_interp_atScale (Ω := Ω₂)
    (hg 1) h0 (hκ 1) (hκ0 1) (hb 1) (hdiv 1) false X.bd₂.isCompact_closure W.cut₂
  let σ₁ := (W.b₁ - W.a₁) / (W.c₁ - W.a₁)
  let σ₂ := (W.b₂ - W.a₂) / (W.c₂ - W.a₂)
  let Kc := ENNReal.ofReal C₁ ^ (2 : ℝ) * ENNReal.ofReal C₂ ^ (2 : ℝ)
  let K₀ := 1 + 3 * Real.sqrt Kc.toReal / (1 - (1 / 2 : ℝ) ^ (σ₁ + σ₂ - 1))
  refine ⟨max K₀ 0 + 1, by positivity, ?_⟩
  filter_upwards [hI₁, hI₂] with p hp₁ hp₂ hr
  exact ⟨⟨σ₁, σ₂, C₁, C₂, caseI_cut_exponent W.cut₁.h1 W.cut₁.h2,
    caseI_cut_exponent W.cut₂.h1 W.cut₂.h2, W.exponents, hp₁ hr, hp₂ hr⟩, le_rfl⟩

#print axioms caseI_cross_interp_atScale

#print axioms caseI_interp_atScale

#print axioms caseI_gradient_atScale

#print axioms caseI_carleman_atScale

#print axioms caseI_carleman_smooth_uniform

/-- Affine covariance of a very weak equation with its source scaled by
the square of the dilation. -/
theorem caseI_veryWeak_affine {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {D : Set (E n)} (hDU : D ⊆ U) {w f : E n → ℂ} (hW : VeryWeakSol L D w f)
    (a : E n) {r : ℝ} (hr : 0 < r) :
    VeryWeakSol (C8.opAtScale L a r) (GB.affine a r ⁻¹' D)
      (w ∘ GB.affine a r) (fun x => (r : ℂ)^2 * f (GB.affine a r x)) := by
  let A := GB.affine a r
  let B := GB.affine (C8.inverseCentre a r) r⁻¹
  let m := ENNReal.ofReal ((r^n)⁻¹)
  have hAB (z : E n) : A (B z) = z := C8.affine_inverse_right a hr.ne' z
  have hBA (z : E n) : B (A z) = z := C8.affine_inverse_left a hr.ne' z
  refine ⟨?_, fun φ hφ hφc hφs => ?_⟩
  · intro K hKD hK
    have h := GB.affine_memLp_pullback (x := a) hr
      (hW.1 (A '' K) (image_subset_iff.mpr hKD) (hK.image (GB.affine_contDiff a r).continuous))
    exact h.mono_measure (Measure.restrict_mono (subset_preimage_image _ _) le_rfl)
  let ψ := φ ∘ B
  let e : E n ≃ₜ E n :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit).trans
      (Homeomorph.addRight (C8.inverseCentre a r))
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (GB.affine_contDiff _ _)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e
  have hψs : tsupport ψ ⊆ D := by
    rw [show ψ = φ ∘ e from rfl, tsupport_comp_eq_preimage]
    intro z hz
    have h : B z ∈ A ⁻¹' D := hφs hz
    change A (B z) ∈ D at h
    rwa [hAB] at h
  have hφeq : ψ ∘ A = φ := funext fun z => congrArg φ (hBA z)
  have hScale (z : E n) : (C8.opAtScale L a r).appT φ z = (r : ℂ)^2 * L.appT ψ (A z) := by
    by_cases hz : A z ∈ D
    · rw [← hφeq]
      have hzU := U.isOpen.mem_nhds (hDU hz)
      exact C8.opAtScale_appT (fun i k => ((hL.1 i k).contDiffAt hzU).of_le (by simp))
        (fun i => ((hL.2.1 i).contDiffAt hzU).differentiableAt (by simp)) (hψ.contDiffAt.of_le (by simp))
    · rw [Global.Thm21.appT_eq_zero_of_not_mem_tsupport _ (fun h => hz (hφs h)),
        Global.Thm21.appT_eq_zero_of_not_mem_tsupport _ (fun h => hz (hψs h)), mul_zero]
  have hcv (g : E n → ℂ) : (∫ z, g (A z)) = m.toReal • ∫ z, g z := by
    rw [← (GB.affine_measurableEmbedding a hr.ne').integral_map, GB.map_volume_affine a hr,
      integral_smul_measure]
  have hEq := hW.2 ψ hψ hψc hψs
  simp_rw [Function.comp_apply, hScale, mul_left_comm (w _)]
  have hPt (z : E n) : φ z = ψ (A z) := (congrFun hφeq z).symm
  simp_rw [hPt, mul_assoc]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  calc
    _ = m.toReal • (∫ z, w z * L.appT ψ z) := hcv _
    _ = m.toReal • (∫ z, f z * ψ z) := congrArg (fun x : ℂ => m.toReal • x) hEq
    _ = _ := (hcv _).symm

/-- The scalar change of variables in the L² norm on any Euclidean chart. -/
theorem caseI_eLpNorm_affine {F : Type*} [NormedAddCommGroup F] {a : E n} {r : ℝ} (hr : 0 < r)
    (Q : Set (E n)) (u : E n → F) :
    eLpNorm (u ∘ GB.affine a r) 2 (volume.restrict (GB.affine a r ⁻¹' Q)) =
      ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / 2 : ℝ) * eLpNorm u 2 (volume.restrict Q) := by
  rw [← (GB.affine_measurableEmbedding a hr.ne').eLpNorm_map_measure, GB.map_restrict_affine a hr,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
  norm_num [smul_eq_mul]

#print axioms caseI_veryWeak_affine
#print axioms caseI_eLpNorm_affine

set_option maxHeartbeats 850000 in
/-- The quantitative first-jet bound on a small physical ball. The
multipliers (r) and (r^2) are the derivative and operator dilations. -/
theorem caseI_gradient_physical {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {g : MetricField n} (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    (hLa : ∀ x ∈ U, L.a x = cplx (g x)⁻¹) (hc : ∀ x ∈ U, L.c x = 0) :
    ∃ C ≥ (0 : ℝ), ∃ R > 0, ∀ a : E n, ‖a‖ < R → ∀ r ∈ Ioo 0 R,
      ∀ (w f : E n → ℂ) Dw D2w,
      let O : Opens (E n) := ⟨_root_.Metric.ball a r,_root_.Metric.isOpen_ball⟩
      (O : Set (E n)) ⊆ U → VeryWeakSol L O w f → H2Loc O w Dw D2w →
      MemLp w 2 (volume.restrict O) → MemLp f 2 (volume.restrict O) →
      r * (eLpNorm Dw 2 (volume.restrict (_root_.Metric.closedBall a (r/2)))).toReal ≤ C *
        ((eLpNorm w 2 (volume.restrict O)).toReal + r^2 * (eLpNorm f 2 (volume.restrict O)).toReal) := by
  let Ω : Opens (E n) := ⟨_root_.Metric.ball 0 1,_root_.Metric.isOpen_ball⟩
  let K := _root_.Metric.closedBall (0 : E n) (1/2)
  have hΚ : IsCompact K := isCompact_closedBall _ _
  have hKΩ : K ⊆ Ω := _root_.Metric.closedBall_subset_ball (by norm_num)
  have hΩ : IsCompact (closure (Ω : Set (E n))) :=
    (isCompact_closedBall (0 : E n) 1).of_isClosed_subset isClosed_closure
      _root_.Metric.closure_ball_subset_closedBall
  obtain ⟨C,hC,hEst⟩ := caseI_gradient_atScale_inhom hL hg h0 hLa hc hΩ hΚ Ω.isOpen hKΩ
    (Subset.rfl : (Ω : Set (E n)) ⊆ Ω)
  obtain ⟨R,hR,hRb⟩ := _root_.Metric.mem_nhds_iff.mp hEst
  refine ⟨C,hC,R,hR,fun a ha r hr w f Dw D2w hOU hV hH2 hw hf => ?_⟩
  let A := GB.affine a r
  let O : Opens (E n) := ⟨_root_.Metric.ball a r,_root_.Metric.isOpen_ball⟩
  have hAΩ : A ⁻¹' (O : Set (E n)) = Ω := by
    change A ⁻¹' _root_.Metric.ball a r = _root_.Metric.ball 0 1
    simpa only [mul_one] using GB.affine_preimage_ball a hr.1 1
  have hAK : A ⁻¹' _root_.Metric.closedBall a (r/2) = K := by
    change GB.affine a r ⁻¹' _root_.Metric.closedBall a (r/2) = _root_.Metric.closedBall 0 (1/2)
    rw [show r/2 = r*(1/2) by ring]
    exact GB.affine_preimage_closedBall a hr.1 (1/2)
  have hSmall : (a,r) ∈ _root_.Metric.ball (((0 : E n),(0 : ℝ))) R := by
    simp only [_root_.Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff, Real.norm_eq_abs,
      abs_of_pos hr.1]
    exact ⟨ha,hr.2⟩
  have hV' := caseI_veryWeak_affine hL hOU hV a hr.1
  rw [hAΩ] at hV'
  have hH2' := GB.affine_h2 hr.1 (U := Ω) (V := O)
    (show MapsTo A Ω O from fun x hx => by change x ∈ A ⁻¹' (O : Set (E n)); rwa [hAΩ]) hH2
  have hpw := GB.affine_memLp_pullback (x := a) hr.1 hw
  have hpf := (GB.affine_memLp_pullback (x := a) hr.1 hf).const_mul ((r : ℂ)^2)
  rw [hAΩ] at hpw hpf
  have h := hRb hSmall hr.1 (w ∘ A) (fun x => (r : ℂ)^2 * f (A x))
    (fun x => r • Dw (A x)) (fun x => r^2 • D2w (A x)) hpw hpf hV' hH2'
  change (eLpNorm (r • (Dw ∘ A)) 2 (volume.restrict K)).toReal ≤
    C * ((eLpNorm (w ∘ A) 2 (volume.restrict Ω)).toReal +
      (eLpNorm (((r : ℂ)^2) • (f ∘ A)) 2 (volume.restrict Ω)).toReal) at h
  let J := ENNReal.ofReal ((r ^ n)⁻¹) ^ (1/2 : ℝ)
  have hJbase : 0 < (r^n)⁻¹ := inv_pos.mpr (pow_pos hr.1 n)
  have hJ : 0 < J.toReal := by
    dsimp only [J]
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hJbase.le]
    exact Real.rpow_pos_of_pos hJbase _
  have hDW := caseI_eLpNorm_affine (a := a) hr.1 (_root_.Metric.closedBall a (r/2)) Dw
  have hW := caseI_eLpNorm_affine (a := a) hr.1 (O : Set (E n)) w
  have hF := caseI_eLpNorm_affine (a := a) hr.1 (O : Set (E n)) f
  change eLpNorm (Dw ∘ A) 2 (volume.restrict (A ⁻¹' _root_.Metric.closedBall a (r/2))) = _ at hDW
  rw [hAK] at hDW
  change eLpNorm (w ∘ A) 2 (volume.restrict (A ⁻¹' (O : Set (E n)))) = _ at hW
  change eLpNorm (f ∘ A) 2 (volume.restrict (A ⁻¹' (O : Set (E n)))) = _ at hF
  rw [hAΩ] at hW hF
  rw [eLpNorm_const_smul ((r : ℂ)^2) (f ∘ A) 2 (volume.restrict Ω),
    eLpNorm_const_smul (𝕜 := ℝ) r (Dw ∘ A) 2 (volume.restrict K), hDW, hW, hF] at h
  simp only [ENNReal.toReal_mul, toReal_eNorm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le] at h
  apply (mul_le_mul_iff_of_pos_left hJ).mp
  exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

#print axioms caseI_gradient_physical

end LocalCalderon.Thm21.Geom
