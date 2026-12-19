module

public import Proof.LocalCalderon.ENodeC8LayerStep
public import Proof.LocalCalderon.ENodeC8StartCross
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace MeasureTheory
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

set_option maxHeartbeats 1300000 in
theorem start_layer (i₀ : Fin n) (hn : 2 ≤ n) (I : Interface n) {L₁ L₂ : Op n}
    (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (heq : g₁ 0 = g₂ 0) (κ₁ κ₂ : E n → ℂ)
    (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    {src : P n → ℂ} (hs : L2LocOn (UU I.U) src)
    (hsA : ∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    {r : ℝ} (hr : 0 < r) (hU : ball (0 : E n) r ⊆ I.U) {F : P n → ℂ}
    (hF : WeakSrc L₁ L₂ src I.X F) :
    ∃ δ > 0, ∃ s ∈ Ioc (0 : ℝ) r, ∃ F' : P n → ℂ,
      WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) s δ) F' ∧
      F' =ᵐ[volume.restrict I.X] F := by
  let G := g₁ 0
  have hG : G.PosDef := hg₁.2 0 I.zero_mem
  obtain ⟨C⟩ := heightChart_exists I hG
  have hv : 0 < fderiv ℝ I.ρ 0 C.v := by rw [C.v_normal]; norm_num
  obtain ⟨ηx,hηx,hCrossx⟩ :=
    startCross_exists_side true i₀ hn I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ hs hsA hv
  obtain ⟨ηy,hηy,hCrossy⟩ :=
    startCross_exists_side false i₀ hn I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ hs hsA hv
  let α := min ηx ηy
  have hα : 0 < α := lt_min hηx hηy
  let δ := α / (8 * (‖((C.v,C.v) : P n)‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨rChart,hrChart,hChart⟩ := C.source_near_zero C.b_pos
  let rSmall := min r rChart
  have hrSmall : 0 < rSmall := lt_min hr hrChart
  obtain ⟨rx,hrx,hX⟩ := hCrossx rSmall hrSmall
  obtain ⟨ry,hry,hY⟩ := hCrossy rSmall hrSmall
  let ρ := min rx ry
  have hρ : 0 < ρ := lt_min hrx hry
  have hDeq : I.X ∪ layer I G r 0 = I.X := by
    apply union_eq_left.mpr
    intro p hp
    have hPU := layer_sub_UU I G (c := 0) hU hp
    exact (normalizedHeight_neg_iff I hG hPU).1 ((layer_iff_height I hG hPU.2).1 hp).2
  have hCrossAt (p : P n) (h1 : ‖p.1‖ < ρ) (h2 : ‖p.2‖ < ρ) (hpne : p.1 ≠ p.2)
      (hlevel : normalizedHeight I G p = 0) :
      ∃ W : PositiveCross I G L₁ L₂ src C.v α (I.X ∪ layer I G r 0) F p,
        ball p W.radius ⊆ C.e.source ∧ ball p W.radius ⊆ ball 0 r ×ˢ ball 0 r := by
    rw [hDeq]
    have hBoth (W : PositiveCross I G L₁ L₂ src C.v α I.X F p)
        (hW : ball p W.radius ⊆ ball 0 rSmall ×ˢ ball 0 rSmall) :
        ball p W.radius ⊆ C.e.source ∧ ball p W.radius ⊆ ball 0 r ×ˢ ball 0 r := by
      refine ⟨fun q hq => ?_,hW.trans (prod_mono (ball_subset_ball (min_le_left ..))
        (ball_subset_ball (min_le_left ..)))⟩
      have hp := hW hq
      exact (hChart _ ⟨⟨ball_subset_ball (min_le_right ..) hp.1,
        ball_subset_ball (min_le_right ..) hp.2⟩,(W.subset_UU hq).2⟩).1
    have hgt := nrm_pos hG (sub_ne_zero.mpr hpne)
    have hm : min (I.ρ p.1) (I.ρ p.2) = 0 := by
      simpa only [zero_mul] using (div_eq_iff hgt.ne').mp hlevel
    rcases le_total (I.ρ p.1) (I.ρ p.2) with hlo | hlo
    · rw [min_eq_left hlo] at hm
      obtain ⟨W,hW⟩ := hX p (h1.trans_le (min_le_left ..)) (h2.trans_le (min_le_left ..))
        hpne hm F hF
      let W' : PositiveCross I G L₁ L₂ src C.v α I.X F p :=
        { W with width := (mul_le_mul_of_nonneg_right (min_le_left ..) hgt.le).trans_lt W.width }
      exact ⟨W',hBoth W' hW⟩
    · rw [min_eq_right hlo] at hm
      obtain ⟨W,hW⟩ := hY p (h1.trans_le (min_le_right ..)) (h2.trans_le (min_le_right ..))
        hpne hm F hF
      let W' : PositiveCross I G L₁ L₂ src C.v α I.X F p :=
        { W with width := (mul_le_mul_of_nonneg_right (min_le_right ..) hgt.le).trans_lt W.width }
      exact ⟨W',hBoth W' hW⟩
  have hF₀ : WeakSrc L₁ L₂ src (I.X ∪ layer I G r 0) F := hDeq.symm ▸ hF
  refine ⟨δ,hδ,?_⟩
  simpa only [zero_add] using layer_step_of_crosses I hG C h₁ h₂ hs le_rfl hr hU hα hρ hF₀ hCrossAt

theorem layerContinuation : LayerContinuation n := by
  intro hn I L₁ L₂ h₁ h₂ g₁ g₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ H src hs hsA hH A r₀ hA hr₀ hU
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨δ,hδ,hstart⟩ := start_layer i₀ hn I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ hs hsA hr₀ hU hH
  obtain ⟨η,hη,hStep⟩ :=
    positive_layer_step i₀ I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ hs hsA (A := A) hδ
  exact ⟨δ,hδ,η,hη,hstart,fun c hc r hr F hF =>
    hStep c hc r hr.1 ((ball_subset_ball hr.2).trans hU) F hF⟩

/-- Fixed-separation cone preparation for the weak mixed equation. -/
theorem lem_preparation : LemPrepStmt n :=
  lem_preparation_of_layers layerContinuation

end LocalCalderon.Thm21.Geom.C8
