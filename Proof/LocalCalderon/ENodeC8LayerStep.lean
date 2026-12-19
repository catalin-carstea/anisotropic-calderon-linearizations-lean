module

public import Proof.LocalCalderon.ENodeC8Patch
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace MeasureTheory
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

theorem interface_cross_open (I : Interface n) : IsOpen I.X := by
  have ho : IsOpen I.W := I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
  exact ((ho.prod I.U.isOpen).union (I.U.isOpen.prod ho)).inter isClosed_diagonal.isOpen_compl

theorem normalizedHeight_neg_iff (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) {p : P n} (hp : p ∈ UU I.U) :
    normalizedHeight I G p < 0 ↔ p ∈ I.X := by
  have hd := nrm_pos hG (sub_ne_zero.mpr hp.2)
  rw [normalizedHeight, div_lt_iff₀ hd, zero_mul, min_lt_iff]
  exact ⟨fun h => ⟨h.elim (fun hh => Or.inl ⟨⟨hp.1.1,hh⟩,hp.1.2⟩)
    (fun hh => Or.inr ⟨hp.1.1,⟨hp.1.2,hh⟩⟩), hp.2⟩,
    fun h => h.1.elim (fun hh => Or.inl hh.1.2) (fun hh => Or.inr hh.2.2)⟩

theorem layer_iff_height (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {p : P n} (hp : p ∈ offDiag) {s c : ℝ} :
    p ∈ layer I G s c ↔ p ∈ ball 0 s ×ˢ ball 0 s ∧ normalizedHeight I G p < c := by
  have hd := nrm_pos hG (sub_ne_zero.mpr hp)
  rw [normalizedHeight,div_lt_iff₀ hd]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hp⟩,h.2⟩⟩

theorem HeightChart.source_near_zero {I : Interface n} {G : Matrix (Fin n) (Fin n) ℝ}
    (C : HeightChart I G) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ∀ p ∈ (ball 0 s ×ˢ ball 0 s) ∩ offDiag,
      p ∈ C.e.source ∧ ‖(C.e p).1‖ < r := by
  let lam := fderiv ℝ I.ρ 0
  let f := splitHomeo lam C.v C.v_normal
  have hf₀ : f 0 = 0 := by simp [f,splitHomeo,chartSplit]
  have hU : IsOpen (ball (0 : Transverse lam) (min r C.b) ×ˢ Ioo (-C.b) C.b) :=
    isOpen_ball.prod isOpen_Ioo
  have hmem : f 0 ∈ ball (0 : Transverse lam) (min r C.b) ×ˢ Ioo (-C.b) C.b := by
    rw [hf₀]
    exact ⟨mem_ball_self (lt_min hr C.b_pos),⟨neg_lt_zero.mpr C.b_pos,C.b_pos⟩⟩
  obtain ⟨s,hs,hsF⟩ := Metric.mem_nhds_iff.mp (f.continuous.continuousAt.eventually (hU.mem_nhds hmem))
  refine ⟨s,hs,fun p hp => ?_⟩
  have hpB : p ∈ ball 0 s := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨by simpa using hp.1.1,by simpa using hp.1.2⟩
  have hpF := hsF hpB
  have hp' : p ∈ C.e.source := by
    rw [C.source_eq]
    refine ⟨⟨?_,?_⟩,hpF.2⟩
    · exact (by simpa only [dist_zero_right] using mem_ball.mp hpF.1 : ‖(f p).1‖ < min r C.b).trans_le (min_le_right ..)
    · exact sub_ne_zero.mpr hp.2
  refine ⟨hp',?_⟩
  rw [C.forward_transverse hp']
  exact (by simpa using mem_ball.mp hpF.1 : ‖(f p).1‖ < min r C.b).trans_le (min_le_left ..)

set_option maxHeartbeats 1300000 in
/-- Glue local crossings centred on one height, covering a smaller physical
neighbourhood up to the next height. -/
theorem layer_step_of_crosses (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (C : HeightChart I G) {L₁ L₂ : Op n} (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {src : P n → ℂ} (hs : L2LocOn (UU I.U) src)
    {c r α ρ : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hU : ball (0 : E n) r ⊆ I.U)
    (hα : 0 < α) (hρ : 0 < ρ) {F : P n → ℂ}
    (hF : WeakSrc L₁ L₂ src (I.X ∪ layer I G r c) F)
    (hCrossAt : ∀ p : P n, ‖p.1‖ < ρ → ‖p.2‖ < ρ → p.1 ≠ p.2 →
      normalizedHeight I G p = c →
      ∃ W : PositiveCross I G L₁ L₂ src C.v α (I.X ∪ layer I G r c) F p,
        ball p W.radius ⊆ C.e.source ∧ ball p W.radius ⊆ ball 0 r ×ˢ ball 0 r) :
    ∃ s ∈ Ioc (0 : ℝ) r, ∃ F' : P n → ℂ,
      WeakSrc L₁ L₂ src (I.X ∪ layer I G s (c + α / (8 * (‖((C.v,C.v) : P n)‖ + 1)))) F' ∧
      F' =ᵐ[volume.restrict I.X] F := by
  let η := α / (8 * (‖((C.v,C.v) : P n)‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  let D := I.X ∪ layer I G r c
  have hDo : IsOpen D := (interface_cross_open I).union (layer_open I G r c)
  have hDU : D ⊆ UU I.U := union_subset (cross_sub_UU I) (layer_sub_UU I G hU)
  obtain ⟨t,ht,hband⟩ := C.small_band hG (show 0 < c+1 by linarith) hρ
  let zSet := heightBase (fderiv ℝ I.ρ 0) t
  have hCross (z : zSet) :
      ∃ W : PositiveCross I G L₁ L₂ src C.v α D F (C.e.symm (z,c)),
        ball (C.e.symm (z,c)) W.radius ⊆ C.e.source ∧
        ball (C.e.symm (z,c)) W.radius ⊆ ball 0 r ×ˢ ball 0 r := by
    let p := C.e.symm (z,c)
    have ⟨hpT,hpN⟩ := hband z z.2 c ⟨by linarith,by linarith⟩
    have hpS := C.e.map_target hpT
    have hlevel : normalizedHeight I G p = c := by
      have hh := C.forward_height hpS
      rw [C.e.right_inv hpT] at hh
      exact hh.symm
    exact hCrossAt p ((norm_fst_le p).trans_lt hpN) ((norm_snd_le p).trans_lt hpN)
      (C.source_UU hpS).2 hlevel
  choose W hW using hCross
  have hPatches (z : zSet) :
      ∃ R > 0, ∃ l < c, ball (z : Transverse (fderiv ℝ I.ρ 0)) R ×ˢ Icc l (c+η) ⊆ C.e.target ∧
        chartBox C.e (ball (z : Transverse (fderiv ℝ I.ρ 0)) R) l (c+η) ⊆ UU I.U ∧
        chartBox C.e (ball (z : Transverse (fderiv ℝ I.ρ 0)) R) l c ⊆ D ∧
        WeakSrc L₁ L₂ src (chartBox C.e (ball (z : Transverse (fderiv ℝ I.ρ 0)) R) l (c+η)) (W z).H ∧
        (W z).H =ᵐ[volume.restrict (chartBox C.e (ball (z : Transverse (fderiv ℝ I.ρ 0)) R) l (c+η) ∩ D)] F := by
    have hpT := (hband z z.2 c ⟨by linarith,by linarith⟩).1
    have hpS := C.e.map_target hpT
    have hc' : normalizedHeight I G (C.e.symm (z,c)) = c := by
      rw [← C.forward_height hpS,C.e.right_inv hpT]
    have hsrc := (hW z).1
    have hCompare (q : P n) (hq : q ∈ ball (C.e.symm (z,c)) (W z).radius) :
        q ∈ D ↔ normalizedHeight I G q < c := by
      have hu := (W z).subset_UU hq
      have hqSmall := (hW z).2 hq
      have hl := layer_iff_height I hG hu.2 (s := r) (c := c)
      exact ⟨fun hqD => hqD.elim (fun hqX => ((normalizedHeight_neg_iff I hG hu).2 hqX).trans_le
          hc) (fun hqL => (hl.mp hqL).2),
        fun ht => Or.inr (hl.mpr ⟨hqSmall,ht⟩)⟩
    obtain ⟨R,hR,l,hl,hT,hB,hKnown,hSol,hAg⟩ :=
      (W z).chart_patch hG C h₁ h₂ hF hα hsrc hc' hCompare
    rw [C.e.right_inv hpT] at hT hB hKnown hSol hAg
    exact ⟨R,hR,l,hl,hT,hB.trans (W z).subset_UU,hKnown,hSol,hAg⟩
  choose R hR l hl hT hB hKnown hSol hAg using hPatches
  let Wz := fun z : zSet => ball (z : Transverse (fderiv ℝ I.ρ 0)) (R z)
  obtain ⟨H,hH,hEq⟩ := chartBox_glue h₁ h₂ hs C.e hDo hDU hF (lt_add_of_pos_right c hη) Wz l (fun z => (W z).H)
    (fun _ => isOpen_ball) hl (fun z q hq => hT z ⟨hq.1,Ioo_subset_Icc_self hq.2⟩) hB hSol hKnown hAg
  obtain ⟨s',hs',hsZ⟩ := C.source_near_zero ht.1
  let s := min s' r
  have hs : 0 < s := lt_min hs' hr
  have hsub : I.X ∪ layer I G s (c+η) ⊆ (D ∪ ⋃ z, chartBox C.e (Wz z) (l z) (c+η)) := by
    rintro q (hqX | hqL)
    · exact Or.inl (Or.inl hqX)
    have hqo := hqL.1.2
    have hqSmall := hqL.1.1
    have hh := (layer_iff_height I hG hqo).1 hqL
    by_cases hbelow : normalizedHeight I G q < c
    · exact Or.inl (Or.inr ((layer_iff_height I hG hqo (s := r) (c := c)).mpr
        ⟨prod_mono (ball_subset_ball (min_le_right ..)) (ball_subset_ball (min_le_right ..)) hqSmall,hbelow⟩))
    · obtain ⟨hqS,hqZ⟩ := hsZ q ⟨prod_mono (ball_subset_ball (min_le_left ..))
        (ball_subset_ball (min_le_left ..)) hqSmall,hqo⟩
      have hqT := C.e.map_source hqS
      rw [C.target_eq] at hqT
      let z : zSet := ⟨(C.e q).1,⟨hqZ,hqT.1.2⟩⟩
      exact Or.inr (mem_iUnion.mpr ⟨z,hqS,mem_ball_self (hR z),
        (hl z).trans_le (le_of_not_gt (by simpa only [C.forward_height hqS] using hbelow)), (by simpa [C.forward_height hqS] using hh.2)⟩)
  exact ⟨s,⟨hs,min_le_right ..⟩,H,weakSrc_mono hH hsub,
    ae_restrict_of_ae_restrict_of_subset subset_union_left hEq⟩

set_option maxHeartbeats 1300000 in
/-- One uniformly sized upward step above a positive level. -/
theorem positive_layer_step (i₀ : Fin n) (I : Interface n) {L₁ L₂ : Op n}
    (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (heq : g₁ 0 = g₂ 0) (κ₁ κ₂ : E n → ℂ)
    (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    {src : P n → ℂ} (hs : L2LocOn (UU I.U) src)
    (hsA : ∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    {δ A : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ c ∈ Icc δ A, ∀ r > 0, ball (0 : E n) r ⊆ I.U →
      ∀ F : P n → ℂ, WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) r c) F →
      ∃ s ∈ Ioc (0 : ℝ) r, ∃ F' : P n → ℂ,
        WeakSrc L₁ L₂ src (I.X ∪ layer I (g₁ 0) s (c+η)) F' ∧
        F' =ᵐ[volume.restrict I.X] F := by
  let G := g₁ 0
  have hG : G.PosDef := hg₁.2 0 I.zero_mem
  obtain ⟨C⟩ := heightChart_exists I hG
  have hv : 0 < fderiv ℝ I.ρ 0 C.v := by rw [C.v_normal]; norm_num
  obtain ⟨ηx,hηx,hCrossx⟩ :=
    positiveCross_exists_side true i₀ I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ hs hsA (A := A) hv hδ
  obtain ⟨ηy,hηy,hCrossy⟩ :=
    positiveCross_exists_side false i₀ I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ hs hsA (A := A) hv hδ
  let α := min ηx ηy
  have hα : 0 < α := lt_min hηx hηy
  let η := α / (8 * (‖((C.v,C.v) : P n)‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,hη,?_⟩
  intro c hc r hr hU F hF
  let D := I.X ∪ layer I G r c
  have hDo : IsOpen D := (interface_cross_open I).union (layer_open I G r c)
  have hDU : D ⊆ UU I.U := union_subset (cross_sub_UU I) (layer_sub_UU I G hU)
  obtain ⟨rChart,hrChart,hChart⟩ := C.source_near_zero (show 0 < C.b from C.b_pos)
  let rSmall := min r rChart
  have hrSmall : 0 < rSmall := lt_min hr hrChart
  obtain ⟨rx,hrx,hX⟩ := hCrossx rSmall hrSmall
  obtain ⟨ry,hry,hY⟩ := hCrossy rSmall hrSmall
  let ρ := min rx ry
  have hρ : 0 < ρ := lt_min hrx hry
  have hA : 0 < A := hδ.trans_le (hc.1.trans hc.2)
  have hCrossAt (p : P n) (h1 : ‖p.1‖ < ρ) (h2 : ‖p.2‖ < ρ) (hpne : p.1 ≠ p.2)
      (hlevel : normalizedHeight I G p = c) :
      ∃ W : PositiveCross I G L₁ L₂ src C.v α D F p,
        ball p W.radius ⊆ C.e.source ∧ ball p W.radius ⊆ ball 0 r ×ˢ ball 0 r := by
    have hρlayer : layer I G rSmall c ⊆ D := by
      rintro q ⟨⟨⟨hq₁,hq₂⟩,hqo⟩,hq⟩
      exact Or.inr ⟨⟨⟨ball_subset_ball (min_le_left ..) hq₁,
        ball_subset_ball (min_le_left ..) hq₂⟩,hqo⟩,hq⟩
    have hBoth (W : PositiveCross I G L₁ L₂ src C.v α D F p)
        (hW : ball p W.radius ⊆ ball 0 rSmall ×ˢ ball 0 rSmall) :
        ball p W.radius ⊆ C.e.source ∧ ball p W.radius ⊆ ball 0 r ×ˢ ball 0 r := by
      refine ⟨fun q hq => ?_,hW.trans (prod_mono (ball_subset_ball (min_le_left ..))
        (ball_subset_ball (min_le_left ..)))⟩
      have hp := hW hq
      exact (hChart _ ⟨⟨ball_subset_ball (min_le_right ..) hp.1,
        ball_subset_ball (min_le_right ..) hp.2⟩,(W.subset_UU hq).2⟩).1
    have hgt := nrm_pos hG (sub_ne_zero.mpr hpne)
    have hm : min (I.ρ p.1) (I.ρ p.2) = c * nrm G (p.1-p.2) :=
      (div_eq_iff hgt.ne').mp hlevel
    rcases le_total (I.ρ p.1) (I.ρ p.2) with hlo | hlo
    · rw [min_eq_left hlo] at hm
      obtain ⟨W,hW⟩ := hX c hc p (h1.trans_le (min_le_left ..)) (h2.trans_le (min_le_left ..))
        hpne hlo hm D hDo hDU hρlayer F hF
      let W' : PositiveCross I G L₁ L₂ src C.v α D F p :=
        { W with width := (mul_le_mul_of_nonneg_right (min_le_left ..) hgt.le).trans_lt W.width }
      exact ⟨W',hBoth W' hW⟩
    · rw [min_eq_right hlo] at hm
      obtain ⟨W,hW⟩ := hY c hc p (h1.trans_le (min_le_right ..)) (h2.trans_le (min_le_right ..))
        hpne hlo hm D hDo hDU hρlayer F hF
      let W' : PositiveCross I G L₁ L₂ src C.v α D F p :=
        { W with width := (mul_le_mul_of_nonneg_right (min_le_right ..) hgt.le).trans_lt W.width }
      exact ⟨W',hBoth W' hW⟩
  exact layer_step_of_crosses I hG C h₁ h₂ hs (hδ.le.trans hc.1) hr hU hα hρ hF hCrossAt

end LocalCalderon.Thm21.Geom.C8
