module

public import Proof.LocalCalderon.Thm21Defs
import Proof.LocalCalderon.GreenBdSmoothBounds
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.ENodeC8Src
import Proof.LocalCalderon.GlobalPatchBasic
public import Proof.LocalCalderon.GlobalN6Kernels
import Proof.LocalCalderon.ENodeSetupIIIGreen

public section

namespace LocalCalderon.Global

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff

variable {n : ℕ}

/-- On the continuation cross, subtract the normalized Green kernels on the
forward side and set the difference to zero on the transpose side. -/
noncomputable def n6CrossDifference (I : Thm21.Interface n)
    (G₁ G₂ : Thm21.P n → ℂ) (p : Thm21.P n) : ℂ := by
  classical
  exact if p.2 ∈ I.W then 0 else G₁ p - G₂ p

theorem n6_crossDifference_vanishes (I : Thm21.Interface n)
    (G₁ G₂ : Thm21.P n → ℂ) : I.Vanishes (n6CrossDifference I G₁ G₂) := by
  unfold Thm21.Interface.Vanishes
  have hW : IsOpen I.W :=
    I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
  have hD : IsOpen (Thm21.offDiag (n := n)) := isClosed_diagonal.isOpen_compl
  filter_upwards [ae_restrict_mem ((I.U.isOpen.prod hW).inter hD).measurableSet] with p hp
  simp [n6CrossDifference, hp.1.2]

/-- The local Newton bound for the difference comes directly from the two actual
normalized Green kernels. -/
theorem n6_crossDifference_bound (hn : 3 ≤ n) (I : Thm21.Interface n)
    {L₁ L₂ : Thm21.Op n} {G₁ G₂ : Thm21.P n → ℂ}
    (hL₁ : L₁.Admissible I.U) (hL₂ : L₂.Admissible I.U)
    (hc₁ : ContDiffOn ℝ ∞ L₁.c I.U) (hc₂ : ContDiffOn ℝ ∞ L₂.c I.U)
    (hg₁ : Thm21.GreenKernel L₁ I.U G₁) (hg₂ : Thm21.GreenKernel L₂ I.U G₂) :
    ∃ C : ℝ, ∃ V ∈ 𝓝 (0 : E n), ∀ᵐ p ∂(volume.restrict (I.X ∩ V ×ˢ V)),
      ‖n6CrossDifference I G₁ G₂ p‖ ≤ C * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n) := by
  obtain ⟨F₁, he₁, -, hF₁⟩ := Thm21.greenBounds_smooth hn hL₁ hc₁ hg₁
  obtain ⟨F₂, he₂, -, hF₂⟩ := Thm21.greenBounds_smooth hn hL₂ hc₂ hg₂
  obtain ⟨r, hr, hrU⟩ := _root_.Metric.mem_nhds_iff.mp (I.U.isOpen.mem_nhds I.zero_mem)
  let V := _root_.Metric.ball (0 : E n) (r / 2)
  let K := _root_.Metric.closedBall (0 : E n) (r / 2)
  have hKU : K ⊆ I.U := (_root_.Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU
  have hVK : V ⊆ K := _root_.Metric.ball_subset_closedBall
  obtain ⟨C₁, hC₁⟩ := hF₁ K hKU (isCompact_closedBall _ _) 0
  obtain ⟨C₂, hC₂⟩ := hF₂ K hKU (isCompact_closedBall _ _) 0
  let X := I.X ∩ V ×ˢ V
  have hXU : X ⊆ (I.U : Set (E n)) ×ˢ I.U :=
    inter_subset_right.trans (prod_mono (hVK.trans hKU) (hVK.trans hKU))
  have hW : IsOpen I.W :=
    I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
  have hD : IsOpen (Thm21.offDiag (n := n)) := isClosed_diagonal.isOpen_compl
  have hX : IsOpen X :=
    (((hW.prod I.U.isOpen).union (I.U.isOpen.prod hW)).inter hD).inter
      (_root_.Metric.isOpen_ball.prod _root_.Metric.isOpen_ball)
  refine ⟨max 0 C₁ + max 0 C₂, V, _root_.Metric.ball_mem_nhds _ (half_pos hr), ?_⟩
  filter_upwards [ae_mono (Measure.restrict_mono hXU le_rfl) he₁,
    ae_mono (Measure.restrict_mono hXU le_rfl) he₂, ae_restrict_mem hX.measurableSet] with p hp₁ hp₂ hp
  have hpne : p.1 ≠ p.2 := hp.1.2
  have hpow : 0 ≤ ‖p.1 - p.2‖ ^ ((2 : ℝ) - n) := Real.rpow_nonneg (norm_nonneg _) _
  have h₁ : ‖G₁ p‖ ≤ C₁ * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n) := by
    rw [← hp₁]
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Prod.mk.eta] using
      hC₁ p.1 (hVK hp.2.1) p.2 (hVK hp.2.2) hpne
  have h₂ : ‖G₂ p‖ ≤ C₂ * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n) := by
    rw [← hp₂]
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero, Prod.mk.eta] using
      hC₂ p.1 (hVK hp.2.1) p.2 (hVK hp.2.2) hpne
  by_cases hy : p.2 ∈ I.W
  · simpa [n6CrossDifference, hy] using
      mul_nonneg (add_nonneg (le_max_left 0 C₁) (le_max_left 0 C₂)) hpow
  · simp only [n6CrossDifference, ite_eq_right hy]
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      (h₁.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₁) hpow))
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C₂) hpow)))


open _root_.LocalCalderon.Thm21
open _root_.LocalCalderon.Global.Thm21 (appT_congr_eventually)
open Thm21.Geom.C8.Src

private theorem n6_integral_eq_of_aeOn {X : Set (P n)} {F G T : P n → ℂ}
    (he : F =ᵐ[volume.restrict X] G) (hT : ∀ p ∉ X, T p = 0) :
    (∫ p, F p * T p) = ∫ p, G p * T p := by
  calc
    _ = ∫ p in X, F p * T p :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by rw [hT p hp, mul_zero])).symm
    _ = ∫ p in X, G p * T p := integral_congr_ae (he.mono fun p hp => congrArg (· * T p) hp)
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by rw [hT p hp, mul_zero])

/-- Agreement of the two kernels on the known side is enough to glue their
difference with zero and to obtain the mixed equation on the full cross. -/
theorem n6_crossDifference_mixed (I : Interface n)
    {L₁ L₂ : Op n} {G₁ G₂ : P n → ℂ}
    (hL₁ : L₁.Admissible I.U) (hL₂ : L₂.Admissible I.U)
    (hG₁ : GreenKernel L₁ I.U G₁) (hG₂ : GreenKernel L₂ I.U G₂)
    (hcoef : ∀ x ∈ I.W, L₁.a x = L₂.a x ∧ L₁.b x = L₂.b x ∧ L₁.c x = L₂.c x)
    (hagree : G₁ =ᵐ[volume.restrict ((I.W ×ˢ I.W) ∩ LocalCalderon.Thm21.offDiag)] G₂) :
    WeakMixed L₁ L₂ (fun φ => L₂.app φ - L₁.app φ) I.X G₁ (n6CrossDifference I G₁ G₂) := by
  let X₁ := (I.W ×ˢ (I.U : Set (E n))) ∩ LocalCalderon.Thm21.offDiag
  let X₂ := ((I.U : Set (E n)) ×ˢ I.W) ∩ LocalCalderon.Thm21.offDiag
  let H := n6CrossDifference I G₁ G₂
  have hW : IsOpen I.W :=
    I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
  have hD : IsOpen (LocalCalderon.Thm21.offDiag (n := n)) := isClosed_diagonal.isOpen_compl
  have ho₁ : IsOpen X₁ := (hW.prod I.U.isOpen).inter hD
  have ho₂ : IsOpen X₂ := (I.U.isOpen.prod hW).inter hD
  have hs₁ : X₁ ⊆ UU I.U := inter_subset_inter (prod_mono (fun _ hx => hx.1) Subset.rfl) Subset.rfl
  have hs₂ : X₂ ⊆ UU I.U := inter_subset_inter (prod_mono Subset.rfl (fun _ hx => hx.1)) Subset.rfl
  have he : I.X = X₁ ∪ X₂ := by ext p; exact or_and_right
  have hH₁ : H =ᵐ[volume.restrict X₁] fun p => G₁ p - G₂ p := by
    have ha := (ae_restrict_iff' ((hW.prod hW).inter hD).measurableSet).mp hagree
    filter_upwards [ae_restrict_of_ae ha, ae_restrict_mem ho₁.measurableSet] with p hp hpX
    by_cases hpw : p.2 ∈ I.W
    · have h := hp ⟨⟨hpX.1.1, hpw⟩, hpX.2⟩
      simp [H, n6CrossDifference, hpw, h]
    · simp [H, n6CrossDifference, hpw]
  have hH₂ : H =ᵐ[volume.restrict X₂] 0 := n6_crossDifference_vanishes I G₁ G₂
  have hloc₁ : L2LocOn X₁ H := by
    intro K hK hKc
    exact ((hG₁.offDiag_l2 K (hK.trans hs₁) hKc).sub
      (hG₂.offDiag_l2 K (hK.trans hs₁) hKc)).ae_eq
        (hH₁.filter_mono (ae_mono (Measure.restrict_mono hK le_rfl))).symm
  have hloc₂ : L2LocOn X₂ H := by
    intro K hK hKc
    exact (MemLp.zero : MemLp (0 : P n → ℂ) 2 (volume.restrict K)).ae_eq
      (hH₂.filter_mono (ae_mono (Measure.restrict_mono hK le_rfl))).symm
  have hA (φ : P n → ℂ) (p : P n) (hp : p.1 ∈ I.W) :
      inX L₁.appT φ p = inX L₂.appT φ p := by
    apply appT_congr_eventually
    · intro i j
      filter_upwards [hW.mem_nhds hp] with y hy
      rw [(hcoef y hy).1]
    · intro i
      filter_upwards [hW.mem_nhds hp] with y hy
      rw [(hcoef y hy).2.1]
    · exact (hcoef p.1 hp).2.2
  have hB (φ : P n → ℂ) (p : P n) (hp : p.2 ∈ I.W) :
      inY L₂.app φ p = inY L₁.app φ p := by
    obtain ⟨ha, hb, hc⟩ := hcoef p.2 hp
    unfold inY Op.app Op.jet
    rw [ha, hb, hc]
  have hx (φ : P n → ℂ) (hφ : TestOn X₁ φ) :
      (∫ p, H p * inX L₁.appT φ p) = 0 := by
    have hφ' := testOn_mono hφ hs₁
    have e : ∀ p, G₂ p * inX L₁.appT φ p = G₂ p * inX L₂.appT φ p := by
      intro p
      by_cases hp : p ∈ tsupport φ
      · rw [hA φ p (hφ.2.2 hp).1.1]
      · rw [show inX L₁.appT φ p = 0 from Cross.appT_local _ (Cross.ev_slice_x hp),
          show inX L₂.appT φ p = 0 from Cross.appT_local _ (Cross.ev_slice_x hp)]
    calc
      (∫ p, H p * inX L₁.appT φ p) =
          ∫ p, (G₁ p - G₂ p) * inX L₁.appT φ p := by
        exact n6_integral_eq_of_aeOn hH₁ fun p hp =>
          Cross.appT_local _ (Cross.ev_slice_x (fun h => hp (hφ.2.2 h)))
      _ = (∫ p, G₁ p * inX L₁.appT φ p) - (∫ p, G₂ p * inX L₂.appT φ p) := by
        simp only [sub_mul, e]
        exact integral_sub (int_X hL₁ Subset.rfl hG₁.offDiag_l2 hφ')
          (int_X hL₂ Subset.rfl hG₂.offDiag_l2 hφ')
      _ = 0 := by rw [(green_joint hL₁ hG₁).2 φ hφ' |>.1,
        (green_joint hL₂ hG₂).2 φ hφ' |>.1, sub_self]
  have hy (φ : P n → ℂ) (hφ : TestOn X₁ φ) :
      (∫ p, H p * inY L₂.app φ p) = (∫ p, G₁ p * inY L₂.app φ p) -
        (∫ p, G₁ p * inY L₁.app φ p) := by
    have hφ' := testOn_mono hφ hs₁
    calc
      (∫ p, H p * inY L₂.app φ p) =
          ∫ p, (G₁ p - G₂ p) * inY L₂.app φ p := by
        exact n6_integral_eq_of_aeOn hH₁ fun p hp =>
          Cross.app_local _ (Cross.ev_slice_y (fun h => hp (hφ.2.2 h)))
      _ = _ := by
        simp only [sub_mul]
        rw [integral_sub (int_Y hL₂ Subset.rfl hG₁.offDiag_l2 hφ')
          (int_Y hL₂ Subset.rfl hG₂.offDiag_l2 hφ'),
          (green_joint hL₂ hG₂).2 φ hφ' |>.2, (green_joint hL₁ hG₁).2 φ hφ' |>.2]
  have hx₂ (φ : P n → ℂ) (hφ : TestOn X₂ φ) : (∫ p, H p * inX L₁.appT φ p) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X₂)]
    · apply integral_eq_zero_of_ae
      filter_upwards [hH₂] with p hp
      change H p * _ = 0
      rw [hp, Pi.zero_apply, zero_mul]
    · intro p hp
      rw [show inX L₁.appT φ p = 0 from
        Cross.appT_local _ (Cross.ev_slice_x (fun h => hp (hφ.2.2 h))), mul_zero]
  have hy₂ (φ : P n → ℂ) (hφ : TestOn X₂ φ) :
      (∫ p, H p * inY L₂.app φ p) = (∫ p, G₁ p * inY L₂.app φ p) -
        (∫ p, G₁ p * inY L₁.app φ p) := by
    have e : ∀ p, inY L₂.app φ p = inY L₁.app φ p := by
      intro p
      by_cases hp : p ∈ tsupport φ
      · exact hB φ p (hφ.2.2 hp).1.2
      · rw [show inY L₂.app φ p = 0 from Cross.app_local _ (Cross.ev_slice_y hp),
          show inY L₁.app φ p = 0 from Cross.app_local _ (Cross.ev_slice_y hp)]
    simp only [e, sub_self]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := X₂)]
    · apply integral_eq_zero_of_ae
      filter_upwards [hH₂] with p hp
      change H p * _ = 0
      rw [hp, Pi.zero_apply, zero_mul]
    · intro p hp
      rw [show inY L₁.app φ p = 0 from
        Cross.app_local _ (Cross.ev_slice_y (fun h => hp (hφ.2.2 h))), mul_zero]
  rw [he]
  refine ⟨l2Loc_union2 ho₁ ho₂ hloc₁ hloc₂, fun φ hφ => ?_⟩
  obtain ⟨ψ, η, hψ, hη, hsum⟩ := exists_split ho₁ ho₂ hφ
  have hφe : φ = fun p => ψ p + η p := funext hsum
  have hψ' := testOn_mono hψ hs₁
  have hη' := testOn_mono hη hs₂
  have hφ' := testOn_mono hφ (union_subset hs₁ hs₂)
  have hψX := hψ'.2.2.trans (inter_subset_left.trans (prod_mono Subset.rfl (subset_univ _)))
  have hηX := hη'.2.2.trans (inter_subset_left.trans (prod_mono Subset.rfl (subset_univ _)))
  constructor
  · simp_rw [hφe, inX_add hL₁ hψ.1 hη.1 hψX hηX, mul_add]
    rw [integral_add (int_X hL₁ hs₁ hloc₁ hψ) (int_X hL₁ hs₂ hloc₂ hη),
      hx ψ hψ, hx₂ η hη, add_zero]
  · have i₁ := int_Y hL₁ Subset.rfl hG₁.offDiag_l2 hφ'
    have i₂ := int_Y hL₂ Subset.rfl hG₁.offDiag_l2 hφ'
    simp only [inY, Pi.sub_apply, mul_sub]
    change (∫ p, H p * inY L₂.app φ p) = ∫ p, G₁ p * inY L₂.app φ p - G₁ p * inY L₁.app φ p
    rw [integral_sub i₂ i₁, hφe]
    simp_rw [inY_add hψ.1 hη.1, mul_add]
    rw [integral_add (int_Y hL₂ hs₁ hloc₁ hψ) (int_Y hL₂ hs₂ hloc₂ hη), hy ψ hψ, hy₂ η hη,
      integral_add (int_Y hL₂ Subset.rfl hG₁.offDiag_l2 hψ') (int_Y hL₂ Subset.rfl hG₁.offDiag_l2 hη'),
      integral_add (int_Y hL₁ Subset.rfl hG₁.offDiag_l2 hψ') (int_Y hL₁ Subset.rfl hG₁.offDiag_l2 hη')]
    ring


theorem n6_admissible_congr {U : Opens (E n)} {L L' : Op n}
    (hL : L.Admissible U)
    (he : ∀ x ∈ U, L.a x = L'.a x ∧ L.b x = L'.b x ∧ L.c x = L'.c x) :
    L'.Admissible U := by
  refine ⟨fun i j => (hL.1 i j).congr (fun x hx => congrArg (fun D => D i j) (he x hx).1.symm),
    fun i => (hL.2.1 i).congr (fun x hx => congrFun (he x hx).2.1.symm i), ?_, ?_⟩
  · intro K hKU hK
    exact (hL.2.2.1 K hKU hK).ae_eq
      ((ae_restrict_mem hK.isClosed.measurableSet).mono fun x hx => (he x (hKU hx)).2.2)
  · obtain ⟨κ, g, hκ, hk, hg, hEq⟩ := hL.2.2.2
    exact ⟨κ, g, hκ, hk, hg, fun x hx => (he x hx).1.symm.trans (hEq x hx)⟩

/-- The actual chart kernels of the original operators give the Case I cross
data after reference normalization. -/
theorem n6_cross_from_reference_kernels [NeZero n] (hn : 3 ≤ n) (I : Interface n)
    (A B : Fin 2 → Op n) (K : Fin 2 → P n → ℂ)
    (k l : Fin 2 → E n → ℂ)
    (hP : ∀ j, (A j).Admissible I.U)
    (hPc : ∀ j, ContDiffOn ℝ ∞ (A j).c I.U)
    (hK : ∀ j, GreenKernel (A j) I.U (K j))
    (hk : ∀ j, ContDiff ℝ ∞ (k j)) (hl : ∀ j, ContDiff ℝ ∞ (l j))
    (hk₀ : ∀ j x, x ∈ I.U → k j x ≠ 0) (hl₀ : ∀ j x, x ∈ I.U → l j x ≠ 0)
    (hB : ∀ j x, x ∈ I.U →
      let R := n6ReferenceOp (A j) (k j) (l j)
      R.a x = (B j).a x ∧ R.b x = (B j).b x ∧ R.c x = (B j).c x)
    (he : ∀ x ∈ I.W, (B 0).a x = (B 1).a x ∧ (B 0).b x = (B 1).b x ∧ (B 0).c x = (B 1).c x)
    (hagree : n6ReferenceKernel (K 0) (k 0) (l 0)
      =ᵐ[volume.restrict ((I.W ×ˢ I.W) ∩ LocalCalderon.Thm21.offDiag)]
        n6ReferenceKernel (K 1) (k 1) (l 1)) :
    let G := fun j => n6ReferenceKernel (K j) (k j) (l j)
    let H := n6CrossDifference I (G 0) (G 1)
    GreenKernel (B 0) I.U (G 0) ∧
    WeakMixed (B 0) (B 1) (fun φ => (B 1).app φ - (B 0).app φ) I.X (G 0) H ∧
    I.Vanishes H ∧
    ∃ C : ℝ, ∃ V ∈ 𝓝 (0 : E n), ∀ᵐ p ∂(volume.restrict (I.X ∩ V ×ˢ V)),
      ‖H p‖ ≤ C * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n) := by
  let G j := n6ReferenceKernel (K j) (k j) (l j)
  have hGK (j : Fin 2) : GreenKernel (B j) I.U (G j) :=
    Geom.greenKernel_congr_coeff_on
      (n6_reference_isGreenKernel (hP j) (hPc j) (hK j) (hk j) (hl j) (hk₀ j) (hl₀ j))
      (hB j)
  have hAdm (j : Fin 2) : (B j).Admissible I.U := n6_admissible_congr
    (n6_reference_admissible (hP j) (hPc j) (hk j).contDiffOn (hl j).contDiffOn (hk₀ j) (hl₀ j)).1
    (hB j)
  have hC (j : Fin 2) : ContDiffOn ℝ ∞ (B j).c I.U :=
    (n6_reference_admissible (hP j) (hPc j) (hk j).contDiffOn (hl j).contDiffOn (hk₀ j) (hl₀ j)).2.congr
      (fun x hx => ((hB j x hx).2.2).symm)
  exact ⟨hGK 0, n6_crossDifference_mixed I (hAdm 0) (hAdm 1) (hGK 0) (hGK 1) he hagree,
    n6_crossDifference_vanishes I _ _, n6_crossDifference_bound hn I
      (hAdm 0) (hAdm 1) (hC 0) (hC 1) (hGK 0) (hGK 1)⟩

end LocalCalderon.Global
