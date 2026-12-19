module

public import Proof.LocalCalderon.ENodeSetupISource
import Proof.LocalCalderon.Thm21LeavesMag
import Proof.LocalCalderon.ENodeC8Cone
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.InteriorH2Calc
public import Proof.LocalCalderon.ENodeSetupIIIChartMag
public import Proof.LocalCalderon.ENodeSetupIIIChartJet
import Proof.LocalCalderon.GlobalG11JetIBP
import Proof.LocalCalderon.GlobalPatchG3Ibp
import Proof.LocalCalderon.GreenB0Setup
import Proof.LocalCalderon.ENodeE1Reg
import Proof.LocalCalderon.Thm21CrossOps

public section

namespace LocalCalderon.Thm21.Geom

open Set TopologicalSpace MeasureTheory Filter LocalCalderon.Thm21
open scoped ContDiff Topology Matrix ENNReal Matrix.Norms.Elementwise

variable {n : ℕ}

/-- Smoothness of each entry of the balanced principal tensor on its root chart. -/
theorem caseI_tensor_smooth {U : Opens (E n)} {g : MetricField n} (hg : SmoothElliptic U g)
    {om : E n → ℂ} (hom : ContDiffOn ℝ ∞ om U) (i k : Fin n) :
    ContDiffOn ℝ ∞ (fun x => Dbal om g x i k) U := by
  exact hom.mul (contDiffOn_Dg_cplx hg i k)

theorem caseI_tensor_symm {U : Opens (E n)} {g : MetricField n} (hg : SmoothElliptic U g)
    (om : E n → ℂ) {x : E n} (hx : x ∈ U) (i k : Fin n) :
    Dbal om g x i k = Dbal om g x k i := by
  have hh := (hg.2 x hx).inv.isHermitian.eq
  have he : (g x)⁻¹ i k = (g x)⁻¹ k i := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      (congrFun (congrFun hh i) k).symm
  simp only [Dbal, Dg, Matrix.smul_apply, cplx, Matrix.map_apply, he]

theorem caseI_balanced_admissible {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) {om : E n → ℂ} (hom : ContDiffOn ℝ ∞ om U)
    (hom₀ : ∀ x ∈ U, om x ≠ 0) {b : E n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U) :
    (balancedOp (Dbal om g) b).Admissible U := by
  refine ⟨caseI_tensor_smooth hg hom, fun i => ?_, PU.lInfLoc_of_continuousOn continuousOn_const,
    om, Dg g, hom, hom₀, ⟨fun i k => contDiffOn_Dg hg i k, fun x hx => ?_⟩, fun _ _ => rfl⟩
  · exact (ContDiffOn.sum fun k _ =>
      PU.contDiffOn_d1 U.isOpen (caseI_tensor_smooth hg hom k i) k).neg.add (hb i)
  · exact ((hg.2 x hx).inv).smul (Real.sqrt_pos.mpr (hg.2 x hx).det_pos)

theorem caseI_density_det (g : MetricField n) (x : E n) (hn : 3 ≤ n) (hg : (g x).PosDef) :
    (Dg g x).det = (Jg g x) ^ (n - 2) := by
  unfold Dg
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hsq : (Jg g x)^2 = (g x).det := Real.sq_sqrt hg.det_pos.le
  have hn₂ : n = (n - 2) + 2 := by omega
  rw [congrArg (fun k : ℕ => (Jg g x) ^ k) hn₂, pow_add, hsq]
  field_simp [hg.det_pos.ne']

theorem caseI_metric_eq_of_density_eq (hn : 3 ≤ n)
    {g₀ g₁ : MetricField n} {x : E n}
    (h₀ : (g₀ x).PosDef) (h₁ : (g₁ x).PosDef)
    (hD : Dg g₀ x = Dg g₁ x) : g₀ x = g₁ x := by
  have hJ (g : MetricField n) (hg : (g x).PosDef) :
      (Dg g x).det = (Jg g x) ^ (n - 2) := caseI_density_det g x hn hg
  have hpow : (Jg g₀ x) ^ (n - 2) = (Jg g₁ x) ^ (n - 2) := by
    rw [← hJ g₀ h₀, ← hJ g₁ h₁, hD]
  have hJ₀ : 0 < Jg g₀ x := Real.sqrt_pos.mpr h₀.det_pos
  have hJ₁ : 0 < Jg g₁ x := Real.sqrt_pos.mpr h₁.det_pos
  have hJe := (pow_left_inj₀ hJ₀.le hJ₁.le (show n - 2 ≠ 0 by omega)).mp hpow
  have h_inv : (g₀ x)⁻¹ = (g₁ x)⁻¹ := by
    change Jg g₀ x • (g₀ x)⁻¹ = Jg g₁ x • (g₁ x)⁻¹ at hD
    rw [← hJe] at hD
    simpa [smul_smul, hJ₀.ne'] using congrArg (fun M => (Jg g₀ x)⁻¹ • M) hD
  rw [← Matrix.nonsing_inv_nonsing_inv _ (Ne.isUnit h₀.det_pos.ne'), h_inv,
    Matrix.nonsing_inv_nonsing_inv _ (Ne.isUnit h₁.det_pos.ne')]

theorem caseI_metrics_agree_at_root (hn : 3 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hom0 : ∀ j, om j 0 = 1)
    (hW : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x) :
    g 0 0 = g 1 0 := by
  have hc : I.W ⊆ (I.U : Set (E n)) := fun _ hx => hx.1
  have hz := (C8.zero_mem_frontier_W I).1
  apply caseI_metric_eq_of_density_eq hn (hg 0 |>.2 0 I.zero_mem) (hg 1 |>.2 0 I.zero_mem)
  ext i k
  have hEq : Set.EqOn (fun x => Dbal (om 0) (g 0) x i k)
      (fun x => Dbal (om 1) (g 1) x i k) I.W := fun x hx => congrFun (congrFun (hW x hx) i) k
  have hT : I.W ⊆ (I.U : Set (E n)) ∩ closure I.W := fun _ hx => ⟨hc hx, subset_closure hx⟩
  have hC (j : Fin 2) : ContinuousOn (fun x => Dbal (om j) (g j) x i k)
      ((I.U : Set (E n)) ∩ closure I.W) :=
    (caseI_tensor_smooth (hg j) (hω j) i k).continuousOn.mono inter_subset_left
  have h := hEq.of_subset_closure (hC 0) (hC 1) hT inter_subset_right ⟨I.zero_mem, hz⟩
  simpa [Dbal, hom0, cplx] using h

theorem caseI_balanced_transpose_coeff {U : Opens (E n)}
    {D : E n → Matrix (Fin n) (Fin n) ℂ}
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun x => D x i k) U)
    (hs : ∀ x ∈ U, ∀ i k, D x i k = D x k i)
    {b : E n → Fin n → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U)
    (hdiv : ∀ x ∈ U, ∑ i, d1 (fun w => b w i) i x = 0) {x : E n} (hx : x ∈ U) :
    (PU.Lt (balancedOp D b)).b x = (balancedOp D (-b)).b x ∧
      (PU.Lt (balancedOp D b)).c x = 0 := by
  let a (i k : Fin n) := fun z => D z i k
  have hsymm (i k : Fin n) : a i k =ᶠ[nhds x] a k i := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact hs y hy i k
  constructor
  · funext k
    have e (i : Fin n) : d1 (a k i) i x = d1 (a i k) i x :=
      congrArg (fun L : E n →L[ℝ] ℂ => L (axis i)) (hsymm k i).fderiv_eq
    change -(∑ i, (d1 (a i k) i x + d1 (a k i) i x)) -
      (-(∑ i, d1 (a i k) i x) + b x k) = -(∑ i, d1 (a i k) i x) + -b x k
    simp only [e, Finset.sum_add_distrib]
    ring
  · have e (i : Fin n) :
        d1 (fun z => (balancedOp D b).b z i) i x =
          -(∑ k, d2 (a k i) i k x) + d1 (fun z => b z i) i x := by
      change d1 (fun z => -(∑ k, d1 (a k i) k z) + b z i) i x = _
      have ei (k : Fin n) : DifferentiableAt ℝ (d1 (a k i) k) x :=
        PU.differentiableAt_d1
          (((hD k i).contDiffAt (U.isOpen.mem_nhds hx)).of_le (by simp)) k
      rw [d1_add (f := fun z => -(∑ k, d1 (a k i) k z)) (g := fun z => b z i)
        (DifferentiableAt.neg (DifferentiableAt.fun_sum (u := Finset.univ) fun k _ => ei k))
        (((hb i).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)),
        PU.d1_neg', PU.d1_finsum Finset.univ (fun k _ => ei k)]
      rfl
    have e₂ (i k : Fin n) : d2 (a k i) i k x = d2 (a i k) i k x :=
      congrArg (fun L : E n →L[ℝ] ℂ => L (axis i))
        ((hsymm k i).fderiv (𝕜 := ℝ) |>.fun_comp (fun L => L (axis k))).fderiv_eq
    change 0 - ∑ i, ∑ k, d2 (a i k) i k x -
      ∑ i, d1 (fun z => (balancedOp D b).b z i) i x = 0
    simp only [e, e₂, Finset.sum_add_distrib, Finset.sum_neg_distrib, hdiv x hx]
    ring

theorem caseI_balanced_cT_smooth {U : Opens (E n)}
    {D : E n → Matrix (Fin n) (Fin n) ℂ}
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun x => D x i k) U)
    (hs : ∀ x ∈ U, ∀ i k, D x i k = D x k i)
    {b : E n → Fin n → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U)
    (hdiv : ∀ x ∈ U, ∑ i, d1 (fun w => b w i) i x = 0) :
    ContDiffOn ℝ ∞ (PU.Lt (balancedOp D b)).c U :=
  (contDiffOn_const (c := (0 : ℂ))).congr fun _ hx =>
    (caseI_balanced_transpose_coeff hD hs hb hdiv hx).2

theorem CaseI.transpose_drift_sum_le (F : CaseI n) {M : ℝ} {y : E n}
    (hy : y ∈ F.S.C.Ω)
    (hM : (∑ i, ‖caseIDrift F.D F.bb y i‖) ≤ M * F.Jr y) :
    (∑ i, ‖caseIDrift F.D (fun j => -F.bb j) y i‖) ≤ (2 + M) * F.Jr y := by
  let Q (i k : Fin n) := fun z => F.D 1 z i k - F.D 0 z i k
  have hQ (i k : Fin n) :
      d1 (Q i k) i y = d1 (fun z => F.D 1 z i k) i y - d1 (fun z => F.D 0 z i k) i y := by
    exact IH.d1_sub
      (((F.smooth.1 1 i k).contDiffAt (F.S.C.Ω.isOpen.mem_nhds hy)).differentiableAt (by simp))
      (((F.smooth.1 0 i k).contDiffAt (F.S.C.Ω.isOpen.mem_nhds hy)).differentiableAt (by simp)) i
  have hδ (k : Fin n) : caseIDrift F.D (fun j => -F.bb j) y k =
      -(2 * ∑ i, d1 (Q i k) i y) - caseIDrift F.D F.bb y k := by
    simp only [hQ, caseIDrift, balancedOp, Pi.neg_apply, Finset.sum_sub_distrib]
    ring
  have hD : (∑ k, ∑ i, ‖d1 (Q i k) i y‖) ≤ F.Jr y := by
    rw [Finset.sum_comm]
    unfold CaseI.Jr
    apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _)))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    apply le_trans _ (le_add_of_nonneg_left (norm_nonneg _))
    unfold d1
    exact ((fderiv ℝ (Q i k) y).le_opNorm (axis i)).trans (by rw [axis, PiLp.norm_single, norm_one, mul_one])
  calc
    _ ≤ ∑ k, ((2 * ∑ i, ‖d1 (Q i k) i y‖) + ‖caseIDrift F.D F.bb y k‖) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hδ]
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_neg, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ = 2 * (∑ k, ∑ i, ‖d1 (Q i k) i y‖) + ∑ k, ‖caseIDrift F.D F.bb y k‖ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (2 + M) * F.Jr y := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num)) hM

theorem caseI_root_geometry (hn : 3 ≤ n) (I : Interface n)
    {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    (hom0 : ∀ j, om j 0 = 1)
    (hW : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x) :
    ∃ e : E n ≃L[ℝ] E n,
      (∀ j, SmoothElliptic (Interface.linearPull I e).U (linearPullMetric e (g j))) ∧
      (∀ j, linearPullMetric e (g j) 0 = 1) ∧
      ∃ a > (0 : ℝ), ∀ x : E n,
        fderiv ℝ (Interface.linearPull I e).ρ 0 x = a * x ⟨n - 1, by omega⟩ := by
  have h0 := caseI_metrics_agree_at_root hn I hg hω hom0 hW
  obtain ⟨e, _, he, htan⟩ := caseIII_root_geometry (by omega) I (g 0) (hg 0)
  refine ⟨e, fun j => linearPullMetric_elliptic (hg j) e, ?_, htan⟩
  intro j
  fin_cases j
  · exact he
  · simpa [linearPullMetric, h0] using he

theorem CaseI.transpose_source_norm_le (F : CaseI n) {M B : ℝ} {y : E n}
    (hy : y ∈ F.S.C.Ω) {u : E n → ℂ} (hu : ContDiffAt ℝ 2 u y)
    (hB : 0 ≤ B)
    (hM : (∑ i, ‖caseIDrift F.D F.bb y i‖) ≤ M * F.Jr y)
    (h₁ : ∀ i, ‖d1 u i y‖ ≤ B)
    (h₂ : ∀ i k, ‖(fderiv ℝ (fderiv ℝ u) y) (axis i) (axis k)‖ ≤ B) :
    ‖F.S.L₂.appT u y - F.S.L₁.appT u y‖ ≤ (3 + M) * F.Jr y * B := by
  have ht (j : Fin 2) :
      (balancedOp (F.D j) (F.bb j)).appT u y = (balancedOp (F.D j) (-F.bb j)).app u y := by
    have hb (i : Fin n) :
        ContDiffOn ℝ ∞ (fun x => (balancedOp (F.D j) (F.bb j)).b x i) F.S.C.Ω :=
      (ContDiffOn.sum fun k _ =>
        PU.contDiffOn_d1 F.S.C.Ω.isOpen (F.smooth.1 j k i) k).neg.add (F.smooth.2.1 j i)
    rw [PU.Op.appT_eq _ F.S.C.Ω.isOpen (F.smooth.1 j) hb hu hy]
    obtain ⟨hb', hc'⟩ := caseI_balanced_transpose_coeff (F.smooth.1 j) (F.symm j)
      (F.smooth.2.1 j) (F.divb j) hy
    unfold Op.app Op.jet
    have ha' : (PU.Lt (balancedOp (F.D j) (F.bb j))).a y =
        (balancedOp (F.D j) (-F.bb j)).a y := rfl
    rw [ha', hb', hc']
    rfl
  rw [F.L₂_eq, F.L₁_eq, ht 1, ht 0, show (3 + M) * F.Jr y = F.Jr y + (2 + M) * F.Jr y by ring]
  exact caseI_balanced_difference_norm_le F.D (fun j => -F.bb j) hB
    (F.tensor_norm_sum_le y) (F.transpose_drift_sum_le hy hM) h₁ h₂

theorem caseI_normalized_principal {U : Opens (E n)} {g : MetricField n}
    (hg : SmoothElliptic U g) {om : E n → ℂ}
    (hω : ∀ x ∈ U, om x ≠ 0) (b : E n → Fin n → ℂ)
    {x : E n} (hx : x ∈ U) :
    (PU.Nrm (fun y => om y * (Jg g y : ℂ)) (balancedOp (Dbal om g) b)).a x =
      cplx (g x)⁻¹ := by
  have hn : (Jg g x : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hg.2 x hx).det_pos).ne'
  ext i k
  simp [PU.Nrm, balancedOp, Dbal, Dg, cplx, Matrix.smul_apply, hn, hω x hx, mul_assoc]

theorem CaseI.drift_sum_of_frame (F : CaseI n) {y : E n} (hy : y ∈ F.S.C.Ω)
    {K H ε : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hε : (n : ℝ) * ε ≤ 1 / 2)
    (hA : ∀ i l, ‖d1 (F.U 1 l) i y - (if i = l then 1 else 0 : ℂ)‖ ≤ ε)
    (hK₁ : ∀ i k, ‖F.S.L₁.a y i k‖ ≤ K)
    (hK₂ : ∀ i, ‖F.S.L₁.b y i‖ ≤ K)
    (hH₂ : ∀ i k l, ‖(fderiv ℝ (fderiv ℝ (F.U 1 l)) y) (axis i) (axis k)‖ ≤ H) :
    (∑ i, ‖caseIDrift F.D F.bb y i‖) ≤
      (2 * n * (H + (n : ℝ) ^ 2 * K + n * K)) * F.Jr y := by
  let J := F.Jr y
  let δ := caseIDrift F.D F.bb y
  let UΔ (l : Fin n) := fun x => F.U 1 l x - F.U 0 l x
  have hnaxis (i : Fin n) : ‖(axis i : E n)‖ = 1 := by simp [axis, PiLp.norm_single]
  have hJ (l : Fin n) (k : ℕ) (hk : k < 4) :
      ‖iteratedFDeriv ℝ k (UΔ l) y‖ ≤ J := by
    unfold J CaseI.Jr
    apply le_trans (le_add_of_nonneg_right (norm_nonneg (iteratedFDeriv ℝ k
      (fun z => F.V 1 l z - F.V 0 l z) y)))
    have hk' : k ∈ Finset.range 4 := Finset.mem_range.mpr hk
    apply le_trans (Finset.single_le_sum (fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hk')
    have hl : l ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    apply le_trans (Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) hl)
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hJ₁ (l i : Fin n) : ‖d1 (UΔ l) i y‖ ≤ J := by
    apply le_trans ((fderiv ℝ (UΔ l) y).le_opNorm (axis i))
    rw [hnaxis, mul_one, ← norm_iteratedFDeriv_one]
    exact hJ l 1 (by norm_num)
  have hJ₂ (l i k : Fin n) :
      ‖(fderiv ℝ (fderiv ℝ (UΔ l)) y) (axis i) (axis k)‖ ≤ J := by
    apply le_trans (((fderiv ℝ (fderiv ℝ (UΔ l)) y) (axis i)).le_opNorm (axis k))
    rw [hnaxis, mul_one]
    apply le_trans ((fderiv ℝ (fderiv ℝ (UΔ l)) y).le_opNorm (axis i))
    rw [hnaxis, mul_one, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hJ l 2 (by norm_num)
  have hc : F.S.L₁.c y = 0 := by rw [F.L₁_eq]; rfl
  have hL (l : Fin n) : ‖F.S.L₁.app (UΔ l) y‖ ≤ ((n : ℝ)^2 * K + n * K) * J := by
    unfold Op.app Op.jet
    simp only [hc, zero_mul, add_zero]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, add_mul]
    apply add_le_add
    · refine (norm_sum_le _ _).trans ?_
      have hs (i : Fin n) : ‖∑ k, F.S.L₁.a y i k *
          (fderiv ℝ (fderiv ℝ (UΔ l)) y) (axis i) (axis k)‖ ≤ n * (K * J) := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ k : Fin n, K * J := Finset.sum_le_sum fun k _ => by
            rw [norm_mul]
            exact mul_le_mul (hK₁ i k) (hJ₂ l i k) (norm_nonneg _) hK
          _ = _ := by simp
      calc
        _ ≤ ∑ i : Fin n, (n : ℝ) * (K * J) := Finset.sum_le_sum fun i _ => hs i
        _ = _ := by simp; ring
    · refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ i : Fin n, K * J := Finset.sum_le_sum fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (hK₂ i) (hJ₁ l i) (norm_nonneg _) hK
        _ = _ := by simp; ring
  have hT (l : Fin n) :
      ‖∑ i, ∑ k, caseITensor F.D y i k *
        (fderiv ℝ (fderiv ℝ (F.U 1 l)) y) (axis i) (axis k)‖ ≤ H * J := by
    have ht := mul_le_mul_of_nonneg_left (F.tensor_norm_sum_le y) hH
    rw [Finset.mul_sum] at ht
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ht)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, mul_comm H]
    exact mul_le_mul_of_nonneg_left (hH₂ i k l) (norm_nonneg _)
  calc
    _ ≤ 2 * ∑ l, ‖∑ i, δ i * d1 (F.U 1 l) i y‖ := caseI_frame_sum_le hε hA
    _ ≤ 2 * ∑ l : Fin n, (H + (n : ℝ) ^ 2 * K + n * K) * J := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine Finset.sum_le_sum fun l _ => ?_
      change ‖∑ i, caseIDrift F.D F.bb y i * d1 (F.U 1 l) i y‖ ≤ _
      rw [F.drift_mul_frame hy]
      rw [show H + (n : ℝ) ^ 2 * K + n * K = H + ((n : ℝ) ^ 2 * K + n * K) by ring,
        add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hT l) (hL l))
    _ = _ := by simp [J]; ring

@[expose] noncomputable def caseI_linearPullVector (e : E n ≃L[ℝ] E n)
    (b : E n → Fin n → ℂ) (x : E n) : Fin n → ℂ :=
  (chartJacobian e : ℂ) • (cplx (chartMatrix e.symm)).mulVec (b (e x))

theorem caseI_linearPullVector_smooth (e : E n ≃L[ℝ] E n) {U : Set (E n)}
    {b : E n → Fin n → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x => caseI_linearPullVector e b x i) (e ⁻¹' U) := by
  change ContDiffOn ℝ ∞ (fun x => (chartJacobian e : ℂ) *
    ∑ j, (chartMatrix e.symm i j : ℂ) * b (e x) j) (e ⁻¹' U)
  exact contDiffOn_const.mul (ContDiffOn.sum fun j _ =>
    contDiffOn_const.mul ((hb j).comp e.contDiff.contDiffOn (fun _ hx => hx)))

theorem caseI_linearPullVector_div (e : E n ≃L[ℝ] E n)
    {b : E n → Fin n → ℂ} {x : E n}
    (hb : ∀ i, DifferentiableAt ℝ (fun y => b y i) (e x)) :
    (∑ i, d1 (fun z => caseI_linearPullVector e b z i) i x) =
      (chartJacobian e : ℂ) * ∑ j, d1 (fun z => b z j) j (e x) := by
  let N := cplx (chartMatrix e.symm)
  let M := cplx (chartMatrix e)
  have h (i : Fin n) :
      d1 (fun z => caseI_linearPullVector e b z i) i x =
        (chartJacobian e : ℂ) * ∑ j, N i j * ∑ k, M k i * d1 (fun z => b z j) k (e x) := by
    change d1 (fun z => (chartJacobian e : ℂ) * ∑ j, N i j * b (e z) j) i x = _
    rw [d1_const_mul]
    congr 1
    rw [PU.d1_finsum Finset.univ (f := fun j z => N i j * b (e z) j) (fun j _ => (differentiableAt_const _).mul
      ((hb j).comp x e.toContinuousLinearMap.differentiableAt))]
    apply Finset.sum_congr rfl
    intro j _
    rw [d1_const_mul]
    exact congrArg (N i j * ·) (chart_d1 e (hb j) i)
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ k, (∑ i, M k i * N i j) * d1 (fun z => b z j) k (e x)
  · apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have he (k : Fin n) : (∑ i, M k i * N i j) = if k = j then 1 else 0 :=
      (congrFun (congrFun (chart_cplx_mul_symm e) k) j).trans (by simp [Matrix.one_apply])
    simp [he, ite_mul]

theorem caseI_linearPullVector_pair (e : E n ≃L[ℝ] E n) (b : E n → Fin n → ℂ)
    {u : E n → ℂ} {x : E n} (hu : DifferentiableAt ℝ u (e x)) :
    (∑ i, caseI_linearPullVector e b x i * d1 (u ∘ e) i x) =
      (chartJacobian e : ℂ) * ∑ j, b (e x) j * d1 u j (e x) := by
  let N := cplx (chartMatrix e.symm)
  let M := cplx (chartMatrix e)
  let v : Fin n → ℂ := fun i => d1 u i (e x)
  have h (i : Fin n) : d1 (u ∘ e) i x = Mᵀ.mulVec v i := chart_d1 e hu i
  have hpair : (∑ i, (N.mulVec (b (e x))) i * (Mᵀ.mulVec v) i) = ∑ j, b (e x) j * v j := by
    change dotProduct (N.mulVec (b (e x))) (Mᵀ.mulVec v) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose N, Matrix.vecMul_vecMul]
    have hNM : Nᵀ * Mᵀ = 1 := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
        congrArg Matrix.transpose (chart_cplx_mul_symm e)
    rw [hNM, Matrix.vecMul_one]
    rfl
  simp only [h]
  change (∑ i, ((chartJacobian e : ℂ) * (N.mulVec (b (e x))) i) * (Mᵀ.mulVec v) i) = _
  simp only [mul_assoc, ← Finset.mul_sum, hpair, v]

@[expose] noncomputable def caseI_flux
    (D : E n → Matrix (Fin n) (Fin n) ℂ) (u : E n → ℂ) (y : E n) : Fin n → ℂ :=
  (D y).mulVec (fun i => d1 u i y)

theorem caseI_balanced_app_flux {D : E n → Matrix (Fin n) (Fin n) ℂ}
    {b : E n → Fin n → ℂ} {u : E n → ℂ} {x : E n}
    (hD : ∀ i k, DifferentiableAt ℝ (fun z => D z i k) x) (hu : ContDiffAt ℝ 2 u x) :
    (balancedOp D b).app u x = -(∑ i, d1 (fun z => caseI_flux D u z i) i x) +
      ∑ i, b x i * d1 u i x := by
  have hF (i : Fin n) : d1 (fun z => caseI_flux D u z i) i x =
      ∑ k, (d1 (fun z => D z i k) i x * d1 u k x + D x i k * d2 u i k x) := by
    change d1 (fun z => ∑ k, D z i k * d1 u k z) i x = _
    rw [PU.d1_finsum Finset.univ (f := fun k z => D z i k * d1 u k z)
      (fun k _ => (hD i k).mul (PU.differentiableAt_d1 hu k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact d1_mul (hD i k) (PU.differentiableAt_d1 hu k) i
  rw [PU.Op.app_eq_d _ hu]
  simp only [balancedOp, hF, Finset.sum_add_distrib, add_mul, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul, zero_mul, add_zero]
  rw [Finset.sum_comm (f := fun i k => d1 (fun z => D z i k) i x * d1 u k x)]
  ring

private theorem caseI_flux_pull (e : E n ≃L[ℝ] E n) (g : MetricField n) (om : E n → ℂ)
    {u : E n → ℂ} {x : E n} (hu : DifferentiableAt ℝ u (e x)) :
    caseI_flux (Dbal (om ∘ e) (linearPullMetric e g)) (u ∘ e) x =
      caseI_linearPullVector e (caseI_flux (Dbal om g) u) x := by
  let M := cplx (chartMatrix e)
  let N := cplx (chartMatrix e.symm)
  let v := fun i => d1 u i (e x)
  have hv : (fun i => d1 (u ∘ e) i x) = Mᵀ.mulVec v := funext fun i => chart_d1 e hu i
  have hNT : Nᵀ * Mᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose (chart_cplx_mul_symm e)
  unfold caseI_flux caseI_linearPullVector Dbal
  rw [chart_cplx_Dg, hv]
  simp only [Function.comp_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mul]
  rw [← chartJacobian_eq e]
  change om (e x) • ((chartJacobian e : ℂ) •
    ((N * cplx (Dg g (e x)) * Nᵀ * Mᵀ).mulVec v)) =
    (chartJacobian e : ℂ) • (om (e x) • (N * cplx (Dg g (e x))).mulVec v)
  rw [Matrix.mul_assoc (N * _) Nᵀ Mᵀ, hNT, Matrix.mul_one, smul_comm]

theorem caseI_balanced_app_linearPull (e : E n ≃L[ℝ] E n)
    {O : Opens (E n)} {g : MetricField n} (hg : SmoothElliptic O g)
    {om : E n → ℂ} (hω : ContDiffOn ℝ ∞ om O)
    (b : E n → Fin n → ℂ) {u : E n → ℂ} {x : E n} (hx : e x ∈ O)
    (hu : ContDiffAt ℝ 2 u (e x)) :
    (balancedOp (Dbal (om ∘ e) (linearPullMetric e g)) (caseI_linearPullVector e b)).app (u ∘ e) x =
      (chartJacobian e : ℂ) * (balancedOp (Dbal om g) b).app u (e x) := by
  let O' : Opens (E n) := ⟨e ⁻¹' (O : Set (E n)), O.isOpen.preimage e.continuous⟩
  have hx' : x ∈ O' := hx
  have hω' : ContDiffOn ℝ ∞ (om ∘ e) O' :=
    hω.comp e.contDiff.contDiffOn (fun _ hy => hy)
  have hD (i k : Fin n) : DifferentiableAt ℝ (fun z => Dbal om g z i k) (e x) :=
    ((caseI_tensor_smooth hg hω i k).contDiffAt (O.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hD' (i k : Fin n) :
      DifferentiableAt ℝ (fun z => Dbal (om ∘ e) (linearPullMetric e g) z i k) x :=
    ((caseI_tensor_smooth (linearPullMetric_elliptic hg e) hω' i k).contDiffAt
      (O'.isOpen.mem_nhds hx')).differentiableAt (by simp)
  have hF (i : Fin n) : DifferentiableAt ℝ (fun z => caseI_flux (Dbal om g) u z i) (e x) := by
    change DifferentiableAt ℝ (fun z => ∑ k, Dbal om g z i k * d1 u k z) (e x)
    exact DifferentiableAt.fun_sum fun k _ => (hD i k).mul (PU.differentiableAt_d1 hu k)
  have hF' (i : Fin n) :
      (fun z => caseI_flux (Dbal (om ∘ e) (linearPullMetric e g)) (u ∘ e) z i) =ᶠ[𝓝 x]
        (fun z => caseI_linearPullVector e (caseI_flux (Dbal om g) u) z i) := by
    filter_upwards [e.continuous.continuousAt.eventually (hu.eventually (by simp))] with z hz
    exact congrFun (caseI_flux_pull e g om (hz.differentiableAt (by norm_num))) i
  have he : ContDiffAt ℝ 2 (e : E n → E n) x := e.contDiff.contDiffAt
  have hu' : ContDiffAt ℝ 2 (u ∘ e) x := hu.comp x he
  rw [caseI_balanced_app_flux hD' hu',
    caseI_balanced_app_flux hD hu, caseI_linearPullVector_pair e b (hu.differentiableAt (by norm_num))]
  have hder (i : Fin n) :
      d1 (fun z => caseI_flux (Dbal (om ∘ e) (linearPullMetric e g)) (u ∘ e) z i) i x =
        d1 (fun z => caseI_linearPullVector e (caseI_flux (Dbal om g) u) z i) i x :=
    congrArg (fun L : E n →L[ℝ] ℂ => L (axis i)) (hF' i).fderiv_eq
  simp only [hder]
  rw [caseI_linearPullVector_div e hF]
  ring

theorem caseI_balanced_appT_neg {O : Opens (E n)}
    {D : E n → Matrix (Fin n) (Fin n) ℂ}
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun x => D x i k) O)
    (hs : ∀ x ∈ O, ∀ i k, D x i k = D x k i)
    {b : E n → Fin n → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) O)
    (hdiv : ∀ x ∈ O, ∑ i, d1 (fun w => b w i) i x = 0) {x : E n} (hx : x ∈ O)
    {u : E n → ℂ} (hu : ContDiffAt ℝ 2 u x) :
    (balancedOp D b).appT u x = (balancedOp D (-b)).app u x := by
  have hb' (i : Fin n) : ContDiffOn ℝ ∞ (fun y => (balancedOp D b).b y i) O :=
    (ContDiffOn.sum fun k _ => PU.contDiffOn_d1 O.isOpen (hD k i) k).neg.add (hb i)
  rw [PU.Op.appT_eq _ O.isOpen hD hb' hu hx]
  obtain ⟨hbb, hc⟩ := caseI_balanced_transpose_coeff hD hs hb hdiv hx
  have ha : ((PU.Lt (balancedOp D b)).a x) = (balancedOp D (-b)).a x := rfl
  unfold Op.app Op.jet
  rw [ha, hbb, hc]
  rfl

theorem caseI_balanced_appT_linearPull (e : E n ≃L[ℝ] E n)
    {O : Opens (E n)} {g : MetricField n} (hg : SmoothElliptic O g)
    {om : E n → ℂ} (hω : ContDiffOn ℝ ∞ om O)
    {b : E n → Fin n → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) O)
    (hdiv : ∀ x ∈ O, ∑ i, d1 (fun z => b z i) i x = 0)
    {u : E n → ℂ} {x : E n} (hx : e x ∈ O) (hu : ContDiffAt ℝ 2 u (e x)) :
    (balancedOp (Dbal (om ∘ e) (linearPullMetric e g)) (caseI_linearPullVector e b)).appT (u ∘ e) x =
      (chartJacobian e : ℂ) * (balancedOp (Dbal om g) b).appT u (e x) := by
  let O' : Opens (E n) := ⟨e ⁻¹' (O : Set (E n)), O.isOpen.preimage e.continuous⟩
  have hg' : SmoothElliptic O' (linearPullMetric e g) := linearPullMetric_elliptic hg e
  have hω' : ContDiffOn ℝ ∞ (om ∘ e) O' := hω.comp e.contDiff.contDiffOn (fun _ hy => hy)
  have hb' (i : Fin n) : ContDiffOn ℝ ∞ (fun z => caseI_linearPullVector e b z i) O' :=
    caseI_linearPullVector_smooth e hb i
  have hdiv' (y) (hy : y ∈ O') : ∑ i, d1 (fun z => caseI_linearPullVector e b z i) i y = 0 := by
    rw [caseI_linearPullVector_div e (fun i =>
      ((hb i).contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by simp)), hdiv _ hy, mul_zero]
  have he : ContDiffAt ℝ 2 (e : E n → E n) x := e.contDiff.contDiffAt
  rw [caseI_balanced_appT_neg (caseI_tensor_smooth hg' hω')
    (fun _ hy => caseI_tensor_symm hg' (om ∘ e) hy) hb' hdiv' (show x ∈ O' from hx) (hu.comp x he),
    caseI_balanced_appT_neg (caseI_tensor_smooth hg hω)
      (fun _ hy => caseI_tensor_symm hg om hy) hb hdiv hx hu]
  have hneg : -caseI_linearPullVector e b = caseI_linearPullVector e (-b) := by
    funext y
    simp [caseI_linearPullVector, Matrix.mulVec_neg]
  rw [hneg]
  exact caseI_balanced_app_linearPull e hg hω (-b) hx hu

theorem caseI_appT_linearPull_test (e : E n ≃L[ℝ] E n) (U : Opens (E n))
    {g : MetricField n} (hg : SmoothElliptic U g)
    {om : E n → ℂ} (hω : ContDiffOn ℝ ∞ om U)
    {b : E n → Fin n → ℂ} (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U)
    (hdiv : ∀ x ∈ U, ∑ i, d1 (fun z => b z i) i x = 0)
    {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) (x : E n) :
    (balancedOp (Dbal (om ∘ e) (linearPullMetric e g)) (caseI_linearPullVector e b)).appT (ψ ∘ e) x =
      (chartJacobian e : ℂ) * (balancedOp (Dbal om g) b).appT ψ (e x) := by
  by_cases hx : e x ∈ U
  · exact caseI_balanced_appT_linearPull e hg hω hb hdiv hx (hψ.contDiffAt.of_le (by simp))
  · have h₁ : x ∉ tsupport (ψ ∘ e) := by
      rw [chart_tsupport]
      exact fun h => hx (hψU h)
    have h₂ : e x ∉ tsupport ψ := fun h => hx (hψU h)
    rw [Thm21.Cross.appT_local _ (notMem_tsupport_iff_eventuallyEq.mp h₁),
      Thm21.Cross.appT_local _ (notMem_tsupport_iff_eventuallyEq.mp h₂), mul_zero]

private theorem caseI_jet_L2Loc {U : Opens (E n)} {L : Op n} (hL : L.Admissible U)
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : H2Loc U u Du D2u) : L2Loc (U : Set (E n)) (L.jet u Du D2u) :=
  fun K hKU hK =>
    GK0.memLp_jet hL hK hKU (hu.1.1 K hKU hK) (hu.1.2.1 K hKU hK) (hu.2.1 K hKU hK)

private theorem caseI_jet_locInt {U : Opens (E n)} {f : E n → ℂ}
    (h : L2Loc (U : Set (E n)) f) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
  intro K hKU hc
  let _ : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
  exact (h K hKU hc).integrable one_le_two

set_option maxHeartbeats 900000 in
/-- A transpose intertwining on supported tests transports the nondivergence
jet on actual local H² witnesses. -/
theorem caseI_jet_linearPull [NeZero n] (e : E n ≃L[ℝ] E n)
    {U : Opens (E n)} {L L' : Op n} (hL : L.Admissible U)
    (hL' : L'.Admissible (e ⁻¹' (U : Set (E n))))
    (hPull : ∀ {ψ : E n → ℂ}, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U → ∀ x,
      L'.appT (ψ ∘ e) x = (chartJacobian e : ℂ) * L.appT ψ (e x))
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : H2Loc U u Du D2u) :
    L'.jet (u ∘ e) (fun x => chartDerivative e (Du (e x)))
      (fun x => (chartDerivative e).comp ((D2u (e x)).comp e.toContinuousLinearMap))
      =ᵐ[volume.restrict (e ⁻¹' (U : Set (E n)))] fun x => (chartJacobian e : ℂ) * L.jet u Du D2u (e x) := by
  let V : Opens (E n) := ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩
  let c : ℂ := (chartJacobian e : ℂ)
  let w := u ∘ e
  let Dw := fun x => chartDerivative e (Du (e x))
  let D2w := fun x => (chartDerivative e).comp ((D2u (e x)).comp e.toContinuousLinearMap)
  let j := L.jet u Du D2u
  let j' := L'.jet w Dw D2w
  change j' =ᵐ[volume.restrict V] (fun x => c * j (e x))
  have hw : H2Loc V w Dw D2w := chart_h2 e hu
  have hj : LocallyIntegrableOn (fun x => c * j (e x)) V volume :=
    caseI_jet_locInt (fun K hKU hK => (chart_l2 e (caseI_jet_L2Loc hL hu) K hKU hK).const_mul c)
  have hj' : LocallyIntegrableOn j' V volume := caseI_jet_locInt (caseI_jet_L2Loc hL' hw)
  let difference := fun x => j' x - c * j (e x)
  have hd : LocallyIntegrableOn difference V volume := hj'.sub hj
  have hz := V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hd ?_
  · have hz' := ae_restrict_iff' V.isOpen.measurableSet |>.mpr hz
    filter_upwards [hz'] with x hx
    exact sub_eq_zero.mp hx
  · intro θ hθ hθc hθV
    let φ := fun x => (θ x : ℂ)
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hθ
    have hφc : HasCompactSupport φ := hθc.comp_left Complex.ofReal_zero
    have hφV : tsupport φ ⊆ V := (tsupport_comp_subset Complex.ofReal_zero _).trans hθV
    let ψ := φ ∘ e.symm
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp e.symm.contDiff
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e.symm.toHomeomorph
    have hψU : tsupport ψ ⊆ U := by
      change tsupport (φ ∘ e.symm) ⊆ _
      rw [chart_tsupport]
      intro x hx
      have h := hφV hx
      change e (e.symm x) ∈ U at h
      simpa using h
    have hφψ : ψ ∘ e = φ := funext fun x => by simp [ψ]
    have ht (x : E n) : L'.appT φ x = c * L.appT ψ (e x) := by
      rw [← hφψ]
      exact hPull hψ hψU x
    have h₁ : (∫ x, j' x * φ x) = ∫ x, w x * L'.appT φ x :=
      (Global.G11.ibp_jet_appT hL' hw hφ hφc hφV).symm
    have h₂ : (∫ x, j x * ψ x) = ∫ x, u x * L.appT ψ x :=
      (Global.G11.ibp_jet_appT hL hu hψ hψc hψU).symm
    have transfer (F : E n → ℂ) :
        (∫ x, c * F (e x)) = c * ((chartJacobian e)⁻¹ • ∫ x, F x) := by
      rw [integral_const_mul, chart_integral_univ e volume F]
    have heq : (∫ x, j' x * φ x) = ∫ x, (c * j (e x)) * φ x := by
      rw [h₁]
      calc
        _ = ∫ x, c * (u (e x) * L.appT ψ (e x)) := by
          congr 1
          funext x
          rw [ht]
          dsimp [w]
          ring
        _ = ∫ x, c * (j (e x) * ψ (e x)) := by rw [transfer (fun x => u x * L.appT ψ x), transfer (fun x => j x * ψ x), h₂]
        _ = _ := by
          congr 1
          funext x
          rw [← hφψ]
          simp only [Function.comp_apply, mul_assoc]
    have integrableMul {F : E n → ℂ} (hF : LocallyIntegrableOn F V volume) :
        Integrable (fun x => F x * φ x) := by
      have h := Global.GP.integrable_mul_cts hF hφ.continuous hφc hφV
      exact h.congr (Eventually.of_forall fun x => mul_comm _ _)
    change (∫ x, θ x • difference x) = 0
    have heq' : (fun x => θ x • difference x) =
        fun x => j' x * φ x - (c * j (e x)) * φ x := by
      funext x
      simp only [Complex.real_smul, difference, φ]
      ring
    rw [heq', integral_sub (integrableMul hj') (integrableMul hj), heq, sub_self]

attribute [local instance] ENodeE1Reg.instAddHaarP

private theorem caseI_chart_norm_two (e : E n ≃L[ℝ] E n) (Q : Set (E n)) (u : E n → ℂ) :
    eLpNorm (u ∘ e) 2 (volume.restrict (e ⁻¹' Q)) =
      ENNReal.ofReal (chartJacobian e)⁻¹ ^ (1 / 2 : ℝ) * eLpNorm u 2 (volume.restrict Q) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  rw [← he.eLpNorm_map_measure, chart_map_restrict,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num)]
  norm_num [smul_eq_mul]

set_option maxHeartbeats 1200000 in
/-- Transport a two-sided Green inverse using the transpose and the induced H² jet. -/
theorem caseI_greenKernel_linearPull [NeZero n] (e : E n ≃L[ℝ] E n)
    {U : Opens (E n)} {L L' : Op n} (hL : L.Admissible U)
    (hL' : L'.Admissible (e ⁻¹' (U : Set (E n))))
    (hPull : ∀ {ψ : E n → ℂ}, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ U → ∀ x,
      L'.appT (ψ ∘ e) x = (chartJacobian e : ℂ) * L.appT ψ (e x))
    {G : P n → ℂ} (hG : GreenKernel L U G) :
    GreenKernel L' ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩ (G ∘ pairChart e) := by
  let V : Opens (E n) := ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩
  let G' := G ∘ pairChart e
  let c : ℂ := (chartJacobian e : ℂ)
  let d : ℂ := c⁻¹
  have hd : d * c = 1 :=
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (chartJacobian_pos e).ne')
  have hsU : e.symm ⁻¹' (V : Set (E n)) = U := by
    ext x
    change e (e.symm x) ∈ U ↔ x ∈ U
    rw [e.apply_symm_apply]
  have hc (z : ℂ) : (chartJacobian e)⁻¹ • z = d * z := by simp [d, c, Complex.real_smul]
  have kernel (f : E n → ℂ) (x : E n) :
      kernelOp V G' f x = d * kernelOp U G (f ∘ e.symm) (e x) := by
    change (∫ y in e ⁻¹' (U : Set (E n)), G' (x, y) * f y) = _
    have hi := chart_integral e volume (U : Set (E n)) (fun y => G (e x, y) * f (e.symm y))
    simpa only [kernelOp, G', Function.comp_apply, pairChart_apply,
      ContinuousLinearEquiv.symm_apply_apply, hc] using hi
  have Bmem {f : E n → ℂ} (hf : MemLp f 2 volume) : MemLp (f ∘ e.symm) 2 volume := by
    have h := chart_memLp e.symm (Q := (univ : Set (E n))) (by simpa using hf)
    simpa only [preimage_univ, Measure.restrict_univ] using h
  change GreenKernel L' V G'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q hQ hQc
    let Q' := e '' Q
    have hQ' : Q' ⊆ U := image_subset_iff.mpr hQ
    have hQ'c : IsCompact Q' := hQc.image e.continuous
    obtain ⟨C, hC⟩ := hG.bounded Q' hQ' hQ'c
    let c₁ : ENNReal := ENNReal.ofReal (chartJacobian e)⁻¹ ^ (1 / 2 : ℝ)
    let c₂ : ENNReal := ENNReal.ofReal (chartJacobian e.symm)⁻¹ ^ (1 / 2 : ℝ)
    let D : ENNReal := ‖d‖ₑ * c₁ * ENNReal.ofReal C * c₂
    have hD : D ≠ ⊤ := by
      apply ne_of_lt
      dsimp [D, c₁, c₂]
      repeat' apply ENNReal.mul_lt_top
      all_goals first | exact ENNReal.ofReal_lt_top | exact eNorm_lt_top |
        exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    refine ⟨D.toReal, fun f hf hfs => ?_⟩
    have hf' : ∀ x ∉ Q', (f ∘ e.symm) x = 0 := fun x hx =>
      hfs (e.symm x) (fun h => hx ⟨e.symm x, h, e.apply_symm_apply x⟩)
    obtain ⟨hi, hb⟩ := hC (f ∘ e.symm) (Bmem hf) hf'
    have hpre : e ⁻¹' Q' = Q := e.injective.preimage_image Q
    constructor
    · have hi' := chart_ae e hi
      rw [hpre] at hi'
      filter_upwards [hi'] with x hx
      have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
      have hcomp := he.integrable_map_iff.mp
        (show Integrable (fun y => G (e x,y) * f (e.symm y)) (Measure.map e (volume.restrict V)) by
          change Integrable _ (Measure.map e (volume.restrict (e ⁻¹' (U : Set (E n)))))
          rw [chart_map_restrict]
          exact hx.smul_measure ENNReal.ofReal_ne_top)
      change Integrable (fun y => G (e x, e y) * f (e.symm (e y))) (volume.restrict V) at hcomp
      simpa only [G', Function.comp_apply, pairChart_apply, ContinuousLinearEquiv.symm_apply_apply]
        using hcomp
    · have h₁ := caseI_chart_norm_two e Q' (kernelOp U G (f ∘ e.symm))
      rw [hpre] at h₁
      have h₂ := caseI_chart_norm_two e.symm univ f
      simp only [preimage_univ, Measure.restrict_univ] at h₂
      rw [show kernelOp V G' f = d • ((kernelOp U G (f ∘ e.symm)) ∘ e) from funext (kernel f),
        eLpNorm_const_smul, h₁, ENNReal.ofReal_toReal hD]
      calc
        _ ≤ ‖d‖ₑ * (c₁ * (ENNReal.ofReal C * eLpNorm (f ∘ e.symm) 2 volume)) := by gcongr
        _ = _ := by rw [h₂]; simp only [D, c₂, mul_assoc]
  · intro f hf hfc hfs φ hφ hφc hφs
    let ψ := φ ∘ e.symm
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp e.symm.contDiff
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e.symm.toHomeomorph
    have hψs : tsupport ψ ⊆ U := by
      change tsupport (φ ∘ e.symm) ⊆ _
      rw [chart_tsupport, ← hsU]
      exact preimage_mono hφs
    have hfs' : tsupport (f ∘ e.symm) ⊆ U := by
      rw [chart_tsupport, ← hsU]
      exact preimage_mono hfs
    have hright := hG.right_inv (f ∘ e.symm) (Bmem hf) (hfc.comp_homeomorph e.symm.toHomeomorph)
      hfs' ψ hψ hψc hψs
    have htest : ψ ∘ e = φ := funext fun x => by simp [ψ]
    have ht (x : E n) : L'.appT φ x = c * L.appT ψ (e x) := by
      rw [← htest]
      exact hPull hψ hψs x
    calc
      (∫ x, kernelOp V G' f x * L'.appT φ x) =
          ∫ x, (fun y => kernelOp U G (f ∘ e.symm) y * L.appT ψ y) (e x) := by
        congr 1
        funext x
        rw [kernel, ht, mul_mul_mul_comm, hd, one_mul]
      _ = ∫ x, (fun y => (f ∘ e.symm) y * ψ y) (e x) := by
        rw [chart_integral_univ e volume (fun y => kernelOp U G (f ∘ e.symm) y * L.appT ψ y),
          chart_integral_univ e volume (fun y => (f ∘ e.symm) y * ψ y), hright]
      _ = ∫ x, f x * φ x := by simp [ψ]
  · intro u Du D2u hu huc hus
    let w := u ∘ e.symm
    let Dw := fun x => chartDerivative e.symm (Du (e.symm x))
    let D2w := fun x => (chartDerivative e.symm).comp ((D2u (e.symm x)).comp e.symm.toContinuousLinearMap)
    have hw : H2Loc U w Dw D2w := by
      have h := chart_h2 e.symm hu
      have heq : (⟨e.symm ⁻¹' (V : Set (E n)), V.isOpen.preimage e.symm.continuous⟩ :
          Opens (E n)) = U := Opens.ext hsU
      rwa [heq] at h
    have hws : tsupport w ⊆ U := by
      change tsupport (u ∘ e.symm) ⊆ _
      rw [chart_tsupport, ← hsU]
      exact preimage_mono hus
    have hinv := hG.left_inv w Dw D2w hw (huc.comp_homeomorph e.symm.toHomeomorph) hws
    have hp := chart_ae e hinv
    have hj0 := caseI_jet_linearPull e hL hL' hPull hw
    have hu' : w ∘ e = u := funext fun x => by simp [w]
    have hD (x : E n) : chartDerivative e (Dw (e x)) = Du x := by
      ext v
      simp only [chartDerivative_apply, Dw, ContinuousLinearEquiv.symm_apply_apply]
    have hD2 (x : E n) :
        (chartDerivative e).comp ((D2w (e x)).comp e.toContinuousLinearMap) = D2u x := by
      ext v z
      simp only [ContinuousLinearMap.comp_apply, chartDerivative_apply, D2w,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    have hj : ∀ᵐ x ∂volume.restrict V,
        L'.jet u Du D2u x = c * L.jet w Dw D2w (e x) := by
      rw [hu', funext hD, funext hD2] at hj0
      exact hj0
    have hj' := chart_ae e.symm hj
    rw [hsU] at hj'
    have jk (x : E n) :
        kernelOp U G ((L'.jet u Du D2u) ∘ e.symm) (e x) =
          c * kernelOp U G (L.jet w Dw D2w) (e x) := by
      unfold kernelOp
      rw [← integral_const_mul]
      refine integral_congr_ae (hj'.mono fun y hy => ?_)
      change L'.jet u Du D2u (e.symm y) = _ at hy
      simp only [Function.comp_apply, hy, ContinuousLinearEquiv.apply_symm_apply]
      ring
    filter_upwards [hp] with x hx
    rw [kernel, jk, ← mul_assoc, hd, one_mul, hx]
    simp [w]
  · have hpre : pairChart e ⁻¹' (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) =
        ((V : Set (E n)) ×ˢ (V : Set (E n))) ∩ offDiag := by
      rw [preimage_inter, pairChart_offDiag]
      rfl
    have h := chart_l2 (pairChart e) hG.offDiag_l2
    rwa [hpre] at h

set_option maxHeartbeats 900000 in
theorem caseI_mixed_linearPull (I : Interface n) (e : E n ≃L[ℝ] E n)
    {g : Fin 2 → MetricField n} (hg : ∀ j, SmoothElliptic I.U (g j))
    {om : Fin 2 → E n → ℂ} (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
    {b : Fin 2 → E n → Fin n → ℂ} (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
    (hdiv : ∀ j x, x ∈ I.U → ∑ i, d1 (fun z => b j z i) i x = 0)
    {G H : P n → ℂ} :
    let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
    let Le := fun j => balancedOp (Dbal (om j ∘ e) (linearPullMetric e (g j))) (caseI_linearPullVector e (b j))
    WeakMixed (L 0) (L 1) (fun φ => (L 1).app φ - (L 0).app φ) I.X G H →
    WeakMixed (Le 0) (Le 1) (fun φ => (Le 1).app φ - (Le 0).app φ)
      (Interface.linearPull I e).X (G ∘ pairChart e) (H ∘ pairChart e) := by
  dsimp only
  intro hH
  let L := fun j => balancedOp (Dbal (om j) (g j)) (b j)
  let Le := fun j => balancedOp (Dbal (om j ∘ e) (linearPullMetric e (g j)))
    (caseI_linearPullVector e (b j))
  let B := fun φ => (L 1).app φ - (L 0).app φ
  let Be := fun φ => (Le 1).app φ - (Le 0).app φ
  change WeakMixed (Le 0) (Le 1) Be (Interface.linearPull I e).X (G ∘ pairChart e) (H ∘ pairChart e)
  rw [linearPull_X]
  refine ⟨chart_l2 (pairChart e) hH.1, fun φ hφ => ?_⟩
  let F := pairChart e
  let ψ := φ ∘ F.symm
  let c : ℂ := (chartJacobian e : ℂ)
  have hψ : TestOn I.X ψ := by
    refine ⟨hφ.1.comp F.symm.contDiff, hφ.2.1.comp_homeomorph F.symm.toHomeomorph, ?_⟩
    change tsupport (φ ∘ F.symm) ⊆ _
    rw [chart_tsupport F.symm]
    intro p hp
    have h := hφ.2.2 hp
    change F (F.symm p) ∈ I.X at h
    simpa using h
  have hφψ (p : P n) : φ p = ψ (F p) := by simp [ψ]
  have hs (p : P n) (hp : p ∈ tsupport φ) : e p.1 ∈ I.U ∧ e p.2 ∈ I.U := by
    have h := hφ.2.2 hp
    change F p ∈ ((I.W ×ˢ (I.U : Set (E n)) ∪ I.U ×ˢ I.W) ∩ offDiag : Set (P n)) at h
    rcases h.1 with h | h
    · exact ⟨h.1.1, h.2⟩
    · exact ⟨h.1, h.2.1⟩
  have hgerm (p : P n) (hp : p ∉ tsupport φ) : F p ∉ tsupport ψ := by
    change F p ∉ tsupport (φ ∘ F.symm)
    rw [chart_tsupport F.symm]
    simpa using hp
  have hXt (p : P n) : inX (Le 0).appT φ p = c * inX (L 0).appT ψ (F p) := by
    by_cases hp : p ∈ tsupport φ
    · let u := fun z : E n => ψ (z, e p.2)
      have hu : ContDiff ℝ ∞ u := hψ.1.comp (contDiff_id.prodMk contDiff_const)
      have heq : (fun z => φ (z, p.2)) = u ∘ e := funext fun z => hφψ (z, p.2)
      unfold inX
      rw [heq]
      exact caseI_balanced_appT_linearPull e (hg 0) (hω 0) (hb 0) (hdiv 0)
        (hs p hp).1 (hu.contDiffAt.of_le (by simp))
    · unfold inX
      rw [Thm21.Cross.appT_local _ (Thm21.Cross.ev_slice_x hp),
        Thm21.Cross.appT_local _ (Thm21.Cross.ev_slice_x (hgerm p hp)), mul_zero]
  have hY (j : Fin 2) (p : P n) : inY (Le j).app φ p = c * inY (L j).app ψ (F p) := by
    by_cases hp : p ∈ tsupport φ
    · let u := fun z : E n => ψ (e p.1, z)
      have hu : ContDiff ℝ ∞ u := hψ.1.comp (contDiff_const.prodMk contDiff_id)
      have heq : (fun z => φ (p.1, z)) = u ∘ e := funext fun z => hφψ (p.1, z)
      unfold inY
      rw [heq]
      exact caseI_balanced_app_linearPull e (hg j) (hω j) (b j)
        (hs p hp).2 (hu.contDiffAt.of_le (by simp))
    · unfold inY
      rw [Thm21.Cross.app_local _ (Thm21.Cross.ev_slice_y hp),
        Thm21.Cross.app_local _ (Thm21.Cross.ev_slice_y (hgerm p hp)), mul_zero]
  have hsource (p : P n) : inY Be φ p = c * inY B ψ (F p) := by
    change inY (Le 1).app φ p - inY (Le 0).app φ p =
      c * (inY (L 1).app ψ (F p) - inY (L 0).app ψ (F p))
    rw [hY, hY, mul_sub]
  obtain ⟨h₁, h₂⟩ := hH.2 ψ hψ
  have transfer (u v : P n → ℂ) :
      (∫ p, (u ∘ F) p * (c * v (F p))) =
        c * ((chartJacobian F)⁻¹ • ∫ p, u p * v p) := by
    simp only [Function.comp_apply, show ∀ a b : ℂ, a * (c * b) = c * (a * b) from fun a b => by ring]
    rw [integral_const_mul, chart_integral_univ F volume (fun p => u p * v p)]
  constructor
  · simp only [hXt]
    rw [transfer H (inX (L 0).appT ψ), h₁, smul_zero, mul_zero]
  · simp only [hY, hsource]
    rw [transfer H (inY (L 1).app ψ), transfer G (inY B ψ), h₂]

@[expose] noncomputable def caseI_frame_linearPull (e : E n ≃L[ℝ] E n)
    (U : Fin n → E n → ℂ) (l : Fin n) (x : E n) : ℂ :=
  ∑ k, (chartMatrix e.symm l k : ℂ) * U k (e x)

theorem caseI_frame_linearPull_smooth (e : E n ≃L[ℝ] E n) {O : Set (E n)}
    {U : Fin n → E n → ℂ} (hU : ∀ k, ContDiffOn ℝ ∞ (U k) O) (l : Fin n) :
    ContDiffOn ℝ ∞ (caseI_frame_linearPull e U l) (e ⁻¹' O) :=
  ContDiffOn.sum fun i _ => contDiffOn_const.mul ((hU i).comp e.contDiff.contDiffOn fun _ hx => hx)

theorem caseI_frame_linearPull_re (e : E n ≃L[ℝ] E n) {O : Set (E n)}
    {U : Fin n → E n → ℂ} (hU : ∀ k x, x ∈ O → (U k x).re = x k)
    (l : Fin n) {x : E n} (hx : e x ∈ O) :
    (caseI_frame_linearPull e U l x).re = x l := by
  simp only [caseI_frame_linearPull, Complex.re_sum, Complex.re_ofReal_mul, hU _ _ hx]
  exact (congrFun (chartMatrix_mulVec e.symm (e x)) l).trans
    (congrArg (fun y : E n => y l) (e.symm_apply_apply x))

theorem caseI_frame_linearPull_jet (e : E n ≃L[ℝ] E n) {U : Fin n → E n → ℂ}
    (hU : ∀ k, DifferentiableAt ℝ (U k) 0)
    (hU0 : ∀ k, U k 0 = 0 ∧ ∀ i, d1 (U k) i 0 = if k = i then 1 else 0) (l : Fin n) :
    caseI_frame_linearPull e U l 0 = 0 ∧
      ∀ i, d1 (caseI_frame_linearPull e U l) i 0 = if l = i then 1 else 0 := by
  constructor
  · simp [caseI_frame_linearPull, (hU0 _).1]
  · intro i
    have hd (k : Fin n) : DifferentiableAt ℝ (U k) (e 0) := by simpa using hU k
    unfold caseI_frame_linearPull
    rw [PU.d1_finsum Finset.univ (f := fun k x => (chartMatrix e.symm l k : ℂ) * U k (e x))
      (fun k _ => (differentiableAt_const _).mul ((hd k).comp 0 e.toContinuousLinearMap.differentiableAt))]
    have hd' (k : Fin n) :
        d1 (fun z => (chartMatrix e.symm l k : ℂ) * U k (e z)) i 0 =
          (chartMatrix e.symm l k : ℂ) * ∑ j, (chartMatrix e j i : ℂ) * d1 (U k) j (e 0) := by
      rw [d1_const_mul]
      exact congrArg ((chartMatrix e.symm l k : ℂ) * ·) (chart_d1 e (hd k) i)
    simp only [hd']
    simp only [e.map_zero, (hU0 _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have he := congrFun (congrFun (chart_cplx_mul_symm e.symm) l) i
    simpa only [Matrix.mul_apply, cplx, Matrix.map_apply, e.symm_symm, Matrix.one_apply] using he

private theorem caseI_d2_sum {ι : Type*} (s : Finset ι) {f : ι → E n → ℂ} {x : E n}
    (h : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x) (i k : Fin n) :
    d2 (fun z => ∑ j ∈ s, f j z) i k x = ∑ j ∈ s, d2 (f j) i k x := by
  have hN : ∀ᶠ z in 𝓝 x, ∀ j ∈ s, DifferentiableAt ℝ (f j) z := by
    rw [Filter.eventually_all_finset]
    intro j hj
    exact ((h j hj).eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have he : d1 (fun z => ∑ j ∈ s, f j z) k =ᶠ[𝓝 x] (fun z => ∑ j ∈ s, d1 (f j) k z) :=
    hN.mono fun z hz => PU.d1_finsum s hz k
  change fderiv ℝ (d1 (fun z => ∑ j ∈ s, f j z) k) x (axis i) = _
  rw [he.fderiv_eq]
  exact PU.d1_finsum s (fun j hj => PU.differentiableAt_d1 (h j hj) k) i

private theorem caseI_app_sum {ι : Type*} (L : Op n) (s : Finset ι) {f : ι → E n → ℂ}
    {x : E n} (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) x) :
    L.app (fun z => ∑ j ∈ s, f j z) x = ∑ j ∈ s, L.app (f j) x := by
  have hR : (∑ j ∈ s, L.app (f j) x) = ∑ j ∈ s, (
      -(∑ i, ∑ k, L.a x i k * d2 (f j) i k x) +
        (∑ i, L.b x i * d1 (f j) i x) + L.c x * f j x) :=
    Finset.sum_congr rfl fun j hj => PU.Op.app_eq_d _ (hf j hj)
  rw [PU.Op.app_eq_d _ (ContDiffAt.sum hf), hR]
  simp only [PU.d1_finsum s (fun j hj => (hf j hj).differentiableAt (by norm_num)),
    caseI_d2_sum s hf, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h₂ :
      (∑ i, ∑ k, ∑ j ∈ s, L.a x i k * d2 (f j) i k x) =
        ∑ j ∈ s, ∑ i, ∑ k, L.a x i k * d2 (f j) i k x := by
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  have h₁ :
      (∑ i, ∑ j ∈ s, L.b x i * d1 (f j) i x) = ∑ j ∈ s, ∑ i, L.b x i * d1 (f j) i x :=
    Finset.sum_comm
  rw [h₂, h₁]

theorem caseI_frame_linearPull_app (e : E n ≃L[ℝ] E n)
    {O : Opens (E n)} {g : MetricField n} (hg : SmoothElliptic O g)
    {om : E n → ℂ} (hω : ContDiffOn ℝ ∞ om O)
    (b : E n → Fin n → ℂ) {U : Fin n → E n → ℂ}
    (hU : ∀ l, ContDiffOn ℝ ∞ (U l) O)
    (hUeq : ∀ l y, y ∈ O → (balancedOp (Dbal om g) b).app (U l) y = 0)
    (l : Fin n) {x : E n} (hx : e x ∈ O) :
    (balancedOp (Dbal (om ∘ e) (linearPullMetric e g)) (caseI_linearPullVector e b)).app
      (caseI_frame_linearPull e U l) x = 0 := by
  have hsm (k : Fin n) : ContDiffAt ℝ 2 (U k) (e x) :=
    ((hU k).contDiffAt (O.isOpen.mem_nhds hx)).of_le (by simp)
  have he : ContDiffAt ℝ 2 (e : E n → E n) x := e.contDiff.contDiffAt
  unfold caseI_frame_linearPull
  rw [caseI_app_sum _ Finset.univ
    (f := fun k y => (chartMatrix e.symm l k : ℂ) * U k (e y))
    (fun k _ => contDiffAt_const.mul ((hsm k).comp x he))]
  apply Finset.sum_eq_zero
  intro k _
  rw [Thm21.Cross.app_cmul]
  change (chartMatrix e.symm l k : ℂ) *
    (balancedOp (Dbal (om ∘ e) (linearPullMetric e g)) (caseI_linearPullVector e b)).app
      ((U k) ∘ e) x = 0
  rw [caseI_balanced_app_linearPull e hg hω b hx (hsm k), hUeq k _ hx, mul_zero, mul_zero]

theorem caseI_frame_linearPull_appT (e : E n ≃L[ℝ] E n)
    {O : Opens (E n)} {g : MetricField n} (hg : SmoothElliptic O g)
    {om : E n → ℂ} (hω : ContDiffOn ℝ ∞ om O) {b : E n → Fin n → ℂ}
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => b x i) O)
    (hdiv : ∀ x ∈ O, ∑ i, d1 (fun z => b z i) i x = 0)
    {V : Fin n → E n → ℂ} (hV : ∀ l, ContDiffOn ℝ ∞ (V l) O)
    (hVeq : ∀ l y, y ∈ O → (balancedOp (Dbal om g) b).appT (V l) y = 0)
    (l : Fin n) {x : E n} (hx : e x ∈ O) :
    (balancedOp (Dbal (om ∘ e) (linearPullMetric e g)) (caseI_linearPullVector e b)).appT
      (caseI_frame_linearPull e V l) x = 0 := by
  let O' : Opens (E n) := ⟨e ⁻¹' (O : Set (E n)), O.isOpen.preimage e.continuous⟩
  have hg' : SmoothElliptic O' (linearPullMetric e g) := linearPullMetric_elliptic hg e
  have hω' : ContDiffOn ℝ ∞ (om ∘ e) O' := hω.comp e.contDiff.contDiffOn (fun _ hy => hy)
  have hb' (i : Fin n) : ContDiffOn ℝ ∞ (fun z => caseI_linearPullVector e b z i) O' :=
    caseI_linearPullVector_smooth e hb i
  have hdiv' (y) (hy : y ∈ O') : ∑ i, d1 (fun z => caseI_linearPullVector e b z i) i y = 0 := by
    rw [caseI_linearPullVector_div e (fun i =>
      ((hb i).contDiffAt (O.isOpen.mem_nhds hy)).differentiableAt (by simp)), hdiv _ hy, mul_zero]
  have he : ContDiffAt ℝ 2 (caseI_frame_linearPull e V l) x :=
    ((caseI_frame_linearPull_smooth e hV l).contDiffAt (O'.isOpen.mem_nhds hx)).of_le (by simp)
  rw [caseI_balanced_appT_neg (caseI_tensor_smooth hg' hω')
    (fun _ hy => caseI_tensor_symm hg' (om ∘ e) hy) hb' hdiv' (show x ∈ O' from hx) he]
  have hneg : -caseI_linearPullVector e b = caseI_linearPullVector e (-b) := by
    funext y
    simp [caseI_linearPullVector, Matrix.mulVec_neg]
  rw [hneg]
  apply caseI_frame_linearPull_app e hg hω (-b) hV _ l hx
  intro k y hy
  rw [← caseI_balanced_appT_neg (caseI_tensor_smooth hg hω)
    (fun _ hz => caseI_tensor_symm hg om hz) hb hdiv hy
    (((hV k).contDiffAt (O.isOpen.mem_nhds hy)).of_le (by simp))]
  exact hVeq k y hy

theorem caseI_tensor_linearPull (e : E n ≃L[ℝ] E n) (g : MetricField n) (om : E n → ℂ)
    (x : E n) :
    Dbal (om ∘ e) (linearPullMetric e g) x =
      (chartJacobian e : ℂ) • (cplx (chartMatrix e.symm) * Dbal om g (e x) *
        (cplx (chartMatrix e.symm))ᵀ) := by
  rw [Dbal, chart_cplx_Dg, ← chartJacobian_eq]
  simp only [Dbal, Function.comp_apply, Matrix.mul_smul, Matrix.smul_mul]
  exact smul_comm _ _ _

theorem caseI_germ_of_linearPull (e : E n ≃L[ℝ] E n)
    {g : Fin 2 → MetricField n} {om : Fin 2 → E n → ℂ} {b : Fin 2 → E n → Fin n → ℂ}
    {V : Set (E n)} (hV : V ∈ 𝓝 (0 : E n))
    (h : ∀ x ∈ V, Dbal (om 0 ∘ e) (linearPullMetric e (g 0)) x =
        Dbal (om 1 ∘ e) (linearPullMetric e (g 1)) x ∧
      caseI_linearPullVector e (b 0) x = caseI_linearPullVector e (b 1) x) :
    ∃ W ∈ 𝓝 (0 : E n), ∀ x ∈ W,
      Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x := by
  let M := cplx (chartMatrix e)
  let N := cplx (chartMatrix e.symm)
  have hMN : M * N = 1 := chart_cplx_mul_symm e
  have hNT : Nᵀ * Mᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose hMN
  have hc : (chartJacobian e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chartJacobian_pos e).ne'
  have hcancel (T : Matrix (Fin n) (Fin n) ℂ) : M * (N * T * Nᵀ) * Mᵀ = T := by
    calc
      _ = (M * N) * T * (Nᵀ * Mᵀ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMN, hNT, Matrix.one_mul, Matrix.mul_one]
  let W := e.symm ⁻¹' V
  have hW : W ∈ 𝓝 (0 : E n) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
  refine ⟨W, hW, fun x hx => ?_⟩
  obtain ⟨hD, hb⟩ := h (e.symm x) hx
  have hx' : e (e.symm x) = x := e.apply_symm_apply x
  rw [caseI_tensor_linearPull, caseI_tensor_linearPull, hx'] at hD
  change (chartJacobian e : ℂ) • (N * Dbal (om 0) (g 0) x * Nᵀ) =
    (chartJacobian e : ℂ) • (N * Dbal (om 1) (g 1) x * Nᵀ) at hD
  have hDt := congrArg (fun T => M * T * Mᵀ) ((smul_right_injective _ hc) hD)
  simp only [hcancel] at hDt
  change (chartJacobian e : ℂ) • N.mulVec (b 0 (e (e.symm x))) =
    (chartJacobian e : ℂ) • N.mulVec (b 1 (e (e.symm x))) at hb
  rw [hx'] at hb
  have hbt := congrArg M.mulVec ((smul_right_injective _ hc) hb)
  simp only [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec] at hbt
  exact ⟨hDt, hbt⟩

@[expose] noncomputable def caseI_recoverMetricInv (i₀ i k : Fin n)
    (D : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (D i k * (starRingEnd ℂ) (D i₀ i₀)).re / (‖D i₀ i₀‖ * ‖D.det‖ ^ (((n - 2 : ℕ) : ℝ)⁻¹))

theorem caseI_recoverMetricInv_Dbal (hn : 3 ≤ n) {g : MetricField n}
    {om : E n → ℂ} {x : E n} (hg : (g x).PosDef) (hω : ‖om x‖ = 1)
    (i₀ i k : Fin n) :
    caseI_recoverMetricInv i₀ i k (Dbal om g x) = (g x)⁻¹ i k := by
  have hJ : 0 < Jg g x := Real.sqrt_pos.mpr hg.det_pos
  have hdiag : 0 < Dg g x i₀ i₀ := mul_pos hJ hg.inv.diag_pos
  have hnorm : ‖Dbal om g x i₀ i₀‖ = Dg g x i₀ i₀ := by
    simp [Dbal, cplx, hω, Real.norm_eq_abs, abs_of_pos hdiag]
  have hdet : ‖(Dbal om g x).det‖ = (Jg g x) ^ (n - 2) := by
    unfold Dbal
    rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, hω, one_pow, one_mul,
      show (cplx (Dg g x)).det = Complex.ofRealHom ((Dg g x).det) from
        (RingHom.map_det Complex.ofRealHom (Dg g x)).symm, caseI_density_det g x hn hg]
    simp [Complex.norm_real, abs_of_pos hJ]
  have hpow : ‖(Dbal om g x).det‖ ^ (((n - 2 : ℕ) : ℝ)⁻¹) = Jg g x := by
    have hp : ((n - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - 2 ≠ 0 by omega)
    rw [hdet, ← Real.rpow_natCast, ← Real.rpow_mul hJ.le, mul_inv_cancel₀ hp, Real.rpow_one]
  have hnum : (Dbal om g x i k * (starRingEnd ℂ) (Dbal om g x i₀ i₀)).re =
      Dg g x i k * Dg g x i₀ i₀ := by
    have hω' : om x * (starRingEnd ℂ) (om x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
    simp only [Dbal, Matrix.smul_apply, smul_eq_mul, cplx, Matrix.map_apply,
      map_mul, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, hω', one_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [caseI_recoverMetricInv, hnum, hnorm, hpow]
  have hD : Dg g x i k = Jg g x * (g x)⁻¹ i k := rfl
  rw [hD]
  field_simp [hdiag.ne', hJ.ne']

private theorem caseI_matrix_apply_contDiff {i k : Fin n} :
    ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℂ => A i k) := by
  let π₁ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) := ContinuousLinearMap.proj i
  let π₂ : (Fin n → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj k
  exact (π₂.comp π₁).contDiff

private theorem caseI_matrix_det_contDiff :
    ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℂ => A.det) := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  suffices ∀ s : Finset (Fin n), ContDiff ℝ ∞ (fun A : Matrix (Fin n) (Fin n) ℂ =>
      ∏ i ∈ s, A (σ i) i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using contDiff_const
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (caseI_matrix_apply_contDiff (i := σ i) (k := i)).mul ih

theorem caseI_recoverMetricInv_smooth (i₀ i k : Fin n) :
    ContDiffOn ℝ ∞ (caseI_recoverMetricInv i₀ i k)
      {D : Matrix (Fin n) (Fin n) ℂ | D i₀ i₀ ≠ 0 ∧ D.det ≠ 0} := by
  let O := {D : Matrix (Fin n) (Fin n) ℂ | D i₀ i₀ ≠ 0 ∧ D.det ≠ 0}
  have hDiag : ContDiffOn ℝ ∞ (fun D : Matrix (Fin n) (Fin n) ℂ => ‖D i₀ i₀‖) O :=
    (caseI_matrix_apply_contDiff.contDiffOn).norm ℂ (fun _ hx => hx.1)
  have hDet : ContDiffOn ℝ ∞ (fun D : Matrix (Fin n) (Fin n) ℂ => ‖D.det‖) O :=
    caseI_matrix_det_contDiff.contDiffOn.norm ℂ (fun _ hx => hx.2)
  have hPow : ContDiffOn ℝ ∞ (fun D : Matrix (Fin n) (Fin n) ℂ =>
      ‖D.det‖ ^ (((n - 2 : ℕ) : ℝ)⁻¹)) O := by
    refine (((hDet.log (fun _ hx => norm_ne_zero_iff.mpr hx.2)).mul (contDiffOn_const (c := (((n - 2 : ℕ) : ℝ)⁻¹)))).exp).congr ?_
    intro D hD
    exact Real.rpow_def_of_pos (norm_pos_iff.mpr hD.2) _
  have hConj : ContDiffOn ℝ ∞ (fun D : Matrix (Fin n) (Fin n) ℂ => (starRingEnd ℂ) (D i₀ i₀)) O :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn caseI_matrix_apply_contDiff.contDiffOn
  have hNum : ContDiffOn ℝ ∞ (fun D : Matrix (Fin n) (Fin n) ℂ =>
      (D i k * (starRingEnd ℂ) (D i₀ i₀)).re) O :=
    Complex.reCLM.contDiff.comp_contDiffOn (caseI_matrix_apply_contDiff.contDiffOn.mul hConj)
  exact hNum.div (hDiag.mul hPow) (fun D hD =>
    mul_ne_zero (norm_ne_zero_iff.mpr hD.1) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hD.2) _).ne')

theorem caseI_matrix_contDiffOn {O : Set (E n)}
    {D : E n → Matrix (Fin n) (Fin n) ℂ}
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun x => D x i k) O) :
    ContDiffOn ℝ ∞ D O :=
  contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hD i)

open scoped Matrix.Norms.Elementwise
theorem caseI_matrix_fderiv_le {D : E n → (Fin n → Fin n → ℂ)} {x : E n}
    (hD : DifferentiableAt ℝ D x) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i k, ‖fderiv ℝ (fun y => D y i k) x‖ ≤ B) :
    ‖fderiv ℝ D x‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  refine (Matrix.norm_le_iff (mul_nonneg hB (norm_nonneg _))).mpr fun i k => ?_
  let P : (Fin n → Fin n → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Fin n → ℂ) i)
  have hP := P.fderiv_comp_left hD
  have hEq : fderiv ℝ (fun y => D y i k) x v = fderiv ℝ D x v i k :=
    congrArg (fun L : E n →L[ℝ] ℂ => L v) hP
  rw [← hEq]
  exact ((fderiv ℝ (fun y => D y i k) x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (h i k) (norm_nonneg _))

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
theorem caseI_recoverMetricInv_jet_bound (i₀ : Fin n) :
    ∃ δ > (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ {D₀ D₁ : E n → (Fin n → Fin n → ℂ)} {x : E n},
        DifferentiableAt ℝ D₀ x → DifferentiableAt ℝ D₁ x →
        D₀ x ∈ Metric.closedBall ((1 : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ) δ →
        D₁ x ∈ Metric.closedBall ((1 : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ) δ →
        ∀ i k,
          |caseI_recoverMetricInv i₀ i k (D₁ x) - caseI_recoverMetricInv i₀ i k (D₀ x)| ≤
            L * ‖D₁ x - D₀ x‖ ∧
          ‖fderiv ℝ (fun y => caseI_recoverMetricInv i₀ i k (D₁ y) -
            caseI_recoverMetricInv i₀ i k (D₀ y)) x‖ ≤
            L * (‖fderiv ℝ (fun y => D₁ y - D₀ y) x‖ + ‖D₁ x - D₀ x‖ * ‖fderiv ℝ D₀ x‖) := by
  let O := {D : (Fin n → Fin n → ℂ) | D i₀ i₀ ≠ 0 ∧ Matrix.det D ≠ 0}
  have hDiag : Continuous (fun D : Fin n → Fin n → ℂ => D i₀ i₀) :=
    (continuous_apply i₀).comp (continuous_apply i₀)
  have hDet : Continuous (fun D : Fin n → Fin n → ℂ => Matrix.det D) :=
    caseI_matrix_det_contDiff.continuous
  have hO : IsOpen O := (isOpen_ne_fun hDiag continuous_const).inter
    (isOpen_ne_fun hDet continuous_const)
  have h1 : ((1 : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ) ∈ O := by
    change (1 : Matrix (Fin n) (Fin n) ℂ) i₀ i₀ ≠ 0 ∧ Matrix.det (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0
    simp
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hO _ h1
  let δ := δ₀ / 2
  let Q : Set (Fin n → Fin n → ℂ) := Metric.closedBall ((1 : Matrix (Fin n) (Fin n) ℂ) : Fin n → Fin n → ℂ) δ
  have hδ : 0 < δ := half_pos hδ₀
  have hQO : Q ⊆ O := (Metric.closedBall_subset_ball (half_lt_self hδ₀)).trans hball
  have hQc : IsCompact Q := isCompact_closedBall _ _
  let f (i k : Fin n) (D : Fin n → Fin n → ℂ) := caseI_recoverMetricInv i₀ i k D
  have hf (i k : Fin n) : ContDiffOn ℝ ∞ (f i k) O := caseI_recoverMetricInv_smooth i₀ i k
  have hd (i k : Fin n) : ContDiffOn ℝ ∞ (fderiv ℝ (f i k)) O :=
    (hf i k).fderiv_of_isOpen hO (by simp)
  have hdd (i k : Fin n) : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (f i k))) O :=
    (hd i k).fderiv_of_isOpen hO (by simp)
  choose B₁ hB₁ using fun i k => hQc.exists_bound_of_continuousOn ((hd i k).continuousOn.mono hQO)
  have hExists (i k : Fin n) : ∃ M : ℝ, ∀ D ∈ Q,
      ‖fderiv ℝ (fderiv ℝ (f i k)) D‖ ≤ M := by
    exact IsCompact.exists_bound_of_continuousOn
      (E := (Fin n → Fin n → ℂ) →L[ℝ] (Fin n → Fin n → ℂ) →L[ℝ] ℝ)
      hQc ((hdd i k).continuousOn.mono hQO)
  choose B₂ hB₂ using hExists
  let B (i k : Fin n) := max 0 (max (B₁ i k) (B₂ i k))
  let L := ∑ i, ∑ k, B i k
  have hB (i k : Fin n) : 0 ≤ B i k := le_max_left _ _
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hB i k
  have hL' (i k : Fin n) : B i k ≤ L :=
    (Finset.single_le_sum (fun k _ => hB i k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ => hB j l) (Finset.mem_univ i))
  have hnorm (i k : Fin n) (D : Fin n → Fin n → ℂ) (hD : D ∈ Q) :
      ‖fderiv ℝ (f i k) D‖ ≤ L ∧ ‖fderiv ℝ (fderiv ℝ (f i k)) D‖ ≤ L := by
    exact ⟨(hB₁ i k D hD).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (hL' i k))),
      (hB₂ i k D hD).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hL' i k)))⟩
  refine ⟨δ, hδ, L, hL, fun {D₀ D₁ x} hD₀ hD₁ hQ₀ hQ₁ i k => ?_⟩
  have hfd₀ : DifferentiableAt ℝ (f i k) (D₀ x) :=
    ((hf i k).contDiffAt (hO.mem_nhds (hQO hQ₀))).differentiableAt (by simp)
  have hfd₁ : DifferentiableAt ℝ (f i k) (D₁ x) :=
    ((hf i k).contDiffAt (hO.mem_nhds (hQO hQ₁))).differentiableAt (by simp)
  have hval := (convex_closedBall (1 : Matrix (Fin n) (Fin n) ℂ) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun D hx => ((hf i k).contDiffAt (hO.mem_nhds (hQO hx))).differentiableAt (by simp))
    (fun D hx => (hnorm i k D hx).1) hQ₀ hQ₁
  have hder := (convex_closedBall (1 : Matrix (Fin n) (Fin n) ℂ) δ).norm_image_sub_le_of_norm_fderiv_le
    (fun D hx => ((hd i k).contDiffAt (hO.mem_nhds (hQO hx))).differentiableAt (by simp))
    (fun D hx => (hnorm i k D hx).2) hQ₀ hQ₁
  refine ⟨by simpa [f, Real.norm_eq_abs] using hval, ?_⟩
  change ‖fderiv ℝ ((f i k ∘ D₁) - (f i k ∘ D₀)) x‖ ≤ _
  rw [fderiv_sub (hfd₁.comp x hD₁) (hfd₀.comp x hD₀),
    fderiv_comp x hfd₁ hD₁, fderiv_comp x hfd₀ hD₀]
  have hdiff : fderiv ℝ (fun y => D₁ y - D₀ y) x = fderiv ℝ D₁ x - fderiv ℝ D₀ x := fderiv_sub hD₁ hD₀
  rw [hdiff]
  let A₀ := fderiv ℝ (f i k) (D₀ x)
  let A₁ := fderiv ℝ (f i k) (D₁ x)
  let B₀ := fderiv ℝ D₀ x
  let B₁ := fderiv ℝ D₁ x
  have hsplit : A₁.comp B₁ - A₀.comp B₀ = A₁.comp (B₁ - B₀) + (A₁ - A₀).comp B₀ := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    abel
  change ‖A₁.comp B₁ - A₀.comp B₀‖ ≤ L * (‖B₁ - B₀‖ + ‖D₁ x - D₀ x‖ * ‖B₀‖)
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [mul_add, ← mul_assoc]
  exact add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hnorm i k _ hQ₁).1 (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hder (norm_nonneg _)))


/-- The Newtonian bound on the original cross survives the common linear
normalization with an explicit power of the inverse chart norm. -/
theorem caseI_cross_bound_linearPull (hn : 3 ≤ n) (I : Interface n) (e : E n ≃L[ℝ] E n)
    {H : P n → ℂ}
    (h : ∃ C : ℝ, ∃ V ∈ 𝓝 (0 : E n),
      ∀ᵐ p ∂volume.restrict (I.X ∩ V ×ˢ V), ‖H p‖ ≤ C * ‖p.1-p.2‖ ^ ((2 : ℝ)-n)) :
    ∃ C ≥ (0 : ℝ), ∃ V ∈ 𝓝 (0 : E n),
      ∀ᵐ p ∂volume.restrict ((Interface.linearPull I e).X ∩ V ×ˢ V),
        ‖(H ∘ pairChart e) p‖ ≤ C * ‖p.1-p.2‖ ^ ((2 : ℝ)-n) := by
  obtain ⟨C,V,hV,hb⟩ := h
  let L := max 1 ‖e.symm.toContinuousLinearMap‖
  let M := max 0 C * L ^ ((n : ℝ) - 2)
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hM : 0 ≤ M := mul_nonneg (le_max_left _ _) (Real.rpow_nonneg hL.le _)
  refine ⟨M, hM, e ⁻¹' V, ?_, ?_⟩
  · apply e.continuous.continuousAt.preimage_mem_nhds
    simpa using hV
  have heq : (Interface.linearPull I e).X ∩ (e ⁻¹' V) ×ˢ (e ⁻¹' V) =
      pairChart e ⁻¹' (I.X ∩ V ×ˢ V) := by rw [linearPull_X, preimage_inter]; rfl
  rw [heq]
  have hb' := chart_ae (pairChart e) hb
  have hsep : ∀ᵐ p ∂volume.restrict (pairChart e ⁻¹' (I.X ∩ V ×ˢ V)), p.1 ≠ p.2 := by
    apply ae_restrict_of_ae_restrict_of_subset (t := offDiag)
    · intro p hp hpEq
      have he : e p.1 = e p.2 := congrArg e hpEq
      exact hp.1.2 he
    · exact ae_restrict_mem isClosed_diagonal.isOpen_compl.measurableSet
  filter_upwards [hb', hsep] with p hp hne
  have hp₀ : 0 < ‖p.1-p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hp₁ : 0 < ‖e p.1-e p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (e.injective.ne hne))
  have hLbound : ‖p.1-p.2‖ ≤ L * ‖e p.1-e p.2‖ := by
    have hd := e.symm.toContinuousLinearMap.le_opNorm (e p.1-e p.2)
    rw [ContinuousLinearEquiv.coe_coe, map_sub, e.symm_apply_apply, e.symm_apply_apply] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hdiv : ‖p.1-p.2‖ / L ≤ ‖e p.1-e p.2‖ :=
    (div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hLbound)
  have hexp : (2 : ℝ) - n ≤ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hp₀ hL) hdiv hexp
  rw [Real.div_rpow hp₀.le hL.le, div_eq_mul_inv, ← Real.rpow_neg hL.le,
    neg_sub, mul_comm] at hpow
  change ‖H (pairChart e p)‖ ≤ _
  exact (hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg hp₁.le _))).trans ((mul_le_mul_of_nonneg_left hpow (le_max_left _ _)).trans_eq
      (by dsimp [M]; ring))

#print axioms caseI_mixed_linearPull
#print axioms caseI_greenKernel_linearPull

end LocalCalderon.Thm21.Geom
