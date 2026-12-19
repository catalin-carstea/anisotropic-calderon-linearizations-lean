module

public import Proof.LocalCalderon.ENodeC8PhysicalCross
public import Proof.LocalCalderon.ENodeC8Assembly
import Proof.LocalCalderon.ENodeC8SwapCross
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace MeasureTheory
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

/-- Physical continuation across one positive level, with agreement near an
explicit point down the same vertical line. -/
structure PositiveCross (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ)
    (L₁ L₂ : Op n) (src : P n → ℂ) (v : E n) (η : ℝ)
    (D : Set (P n)) (F : P n → ℂ) (p : P n) where
  radius : ℝ
  width : η * nrm G (p.1-p.2) < radius
  subset_UU : ball p radius ⊆ UU I.U
  H : P n → ℂ
  solves : WeakSrc L₁ L₂ src (ball p radius) H
  time : ℝ
  time_pos : 0 < time
  seed : Set (P n)
  seed_open : IsOpen seed
  seed_mem : p - time • (v,v) ∈ seed
  seed_sub : seed ⊆ ball p radius ∩ D
  agree : H =ᵐ[volume.restrict seed] F

/-- Finish an affine crossing by carrying agreement from the input through
the connected anchor tube and restricting to the permitted output ball. -/
theorem CrossAnchor.to_physical {X : CrossPlan n} {centre p : P n} {v : E n} {η : ℝ}
    {Q : P n → ℝ} (W : CrossAnchor X centre v η Q) {I : Interface n} {G : MetricField n}
    {L₁ L₂ : Op n} (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {src : P n → ℂ} {D : Set (P n)} {F : P n → ℂ} (hF : WeakSrc L₁ L₂ src D F)
    (a : E n) {d : ℝ} (hd : 0 < d) (hdN : d = nrm (G 0) (p.1-p.2))
    (hp : pairAffine a d centre = p)
    (hU : pairAffine a d '' X.output ⊆ UU I.U)
    (hV : pairAffine a d '' W.tube ⊆ D)
    {H : P n → ℂ} (hH : WeakSrc L₁ L₂ src (pairAffine a d '' X.output) H)
    (he : H =ᵐ[volume.restrict (pairAffine a d '' (X.output ∩ X.input))] F) :
    ∃ P' : PositiveCross I (G 0) L₁ L₂ src v η D F p,
      ball p P'.radius ⊆ pairAffine a d '' X.output := by
  let V := pairAffine a d '' W.tube
  have hVo : IsOpen V := pairAffine_image_open a hd.ne' _ W.tube_open
  have hVc : IsConnected V := W.tube_conn.image _ (pairAffine_smooth a d).continuous.continuousOn
  have hVO : V ⊆ pairAffine a d '' X.output := image_mono W.tube_output
  have hSeed : ((pairAffine a d '' (X.output ∩ X.input)) ∩ V).Nonempty := by
    obtain ⟨q,hq⟩ := W.tube_input
    exact ⟨_,⟨q,⟨W.tube_output hq.1,hq.2⟩,rfl⟩,⟨q,hq.1,rfl⟩⟩
  have hEq : H =ᵐ[volume.restrict V] F := by
    have ho : IsOpen (pairAffine a d '' (X.output ∩ X.input)) := pairAffine_image_open a hd.ne' _
      ((X.oOpen₁.prod X.oOpen₂).inter ((X.open₁.prod X.sOpen₂).union (X.sOpen₁.prod X.open₂)))
    exact weakSrc_unique h₁ h₂ hVo hVc (hVO.trans hU) (weakSrc_mono hH hVO) (weakSrc_mono hF hV)
      (hVo.inter ho) (by rw [inter_comm]; exact hSeed) inter_subset_left
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right he)
  have hOut : ball p (d*W.radius) ⊆ pairAffine a d '' X.output := by
    rw [← hp, ← pairAffine_ball_image a hd]
    exact image_mono W.radius_covers
  have hAnchor : p - (d*W.time) • (v,v) = pairAffine a d (centre - W.time • (v,v)) := by
    rw [pairAffine_translate,hp]
  let V' := V ∩ ball p (d*W.radius)
  refine ⟨⟨d*W.radius, by
      rw [← hdN]
      simpa [mul_comm] using mul_lt_mul_of_pos_left W.radius_gt hd,
    hOut.trans hU,H,weakSrc_mono hH hOut,d*W.time,mul_pos hd W.time_pos,V',
    hVo.inter isOpen_ball,?_,fun q hq => ⟨hq.2,hV hq.1⟩,
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hEq⟩,hOut⟩
  rw [hAnchor]
  refine ⟨⟨_,W.anchor_mem,rfl⟩,?_⟩
  rw [← hp, ← pairAffine_ball_image a hd]
  exact ⟨_,W.anchor_close,rfl⟩

def lowerPoint (left : Bool) (p : P n) : E n := if left then p.1 else p.2
def centrePair (left : Bool) (om : E n) : P n := if left then (0,om) else (om,0)

theorem lowerPoint_affine (left : Bool) (a : E n) (r : ℝ) (p : P n) :
    lowerPoint left (pairAffine a r p) = GB.affine a r (lowerPoint left p) := by cases left <;> rfl

theorem physical_positive_margin_side (left : Bool) (I : Interface n)
    {G : Matrix (Fin n) (Fin n) ℝ} {a : E n} {d c : ℝ} (hd : 0 < d)
    (ha : I.ρ a = c*d) {q : P n}
    (hpos : 0 < c * (nrm G (q.1-q.2) - 1) - heightAtScale I.ρ a d (lowerPoint left q)) :
    min (I.ρ (pairAffine a d q).1) (I.ρ (pairAffine a d q).2) <
      c * nrm G ((pairAffine a d q).1 - (pairAffine a d q).2) := by
  have hq := sub_pos.mp hpos
  rw [heightAtScale,ite_eq_right hd.ne',div_lt_iff₀ hd,ha] at hq
  have hl : min (I.ρ (pairAffine a d q).1) (I.ρ (pairAffine a d q).2) ≤
      I.ρ (lowerPoint left (pairAffine a d q)) := by cases left; exact min_le_right ..; exact min_le_left ..
  refine hl.trans_lt ?_
  rw [pairAffine_diff,nrm_smul,abs_of_pos hd,lowerPoint_affine]
  linarith only [hq, show c * (nrm G (q.1-q.2) - 1) * d =
    c * (d * nrm G (q.1-q.2)) - c*d by ring]

theorem normalized_cross_anchor_uniform_side (left : Bool) (I : Interface n)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0) {δ A : ℝ} (hδ : 0 < δ)
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    ∃ η > 0, ∃ r₀ > 0, ∀ a : E n, ∀ r c : ℝ, ∀ om : E n,
      ‖a‖ < r₀ → |r| < r₀ → c ∈ Icc δ A → qd (g₁ 0) (fun i => om i) = 1 →
      0 ≤ heightAtScale I.ρ a r om →
      ∃ X : CrossPlan n, Nonempty (CrossCut X (metricAtScale g₁ (a,r)) (metricAtScale g₂ (a,r))) ∧
        Nonempty (CrossAnchor X (centrePair left om) v η
          (fun q => c * (nrm (g₁ 0) (q.1 - q.2) - 1) - heightAtScale I.ρ a r (lowerPoint left q))) ∧
        closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∩ closedBall (centrePair left om) 2 ∧
        ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧ C ⊆ offDiag ∩ closedBall (centrePair left om) 2 ∧
          ∀ q ∈ C, η < c * (nrm (g₁ 0) (q.1 - q.2) - 1) - heightAtScale I.ρ a r (lowerPoint left q) := by
  cases left
  · exact normalized_cross_anchor_uniform I hg₁ hg₂ heq hδ hv
  · exact normalized_cross_anchor_uniform_x I hg₁ hg₂ heq hδ hv

set_option maxHeartbeats 1500000 in
theorem positiveCross_exists_side (left : Bool) (i₀ : Fin n) (I : Interface n) {L₁ L₂ : Op n}
    (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (heq : g₁ 0 = g₂ 0) (κ₁ κ₂ : E n → ℂ)
    (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    {src : P n → ℂ} (hs : L2LocOn (UU I.U) src)
    (hsA : ∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s > 0, ∃ r > 0, ∀ c ∈ Icc δ A, ∀ p : P n,
      ‖p.1‖ < r → ‖p.2‖ < r → p.1 ≠ p.2 → I.ρ (lowerPoint left p) ≤ I.ρ (lowerPoint (!left) p) →
      I.ρ (lowerPoint left p) = c * nrm (g₁ 0) (p.1-p.2) →
      ∀ D : Set (P n), IsOpen D → D ⊆ UU I.U → layer I (g₁ 0) s c ⊆ D →
      ∀ F : P n → ℂ, WeakSrc L₁ L₂ src D F →
        ∃ X : PositiveCross I (g₁ 0) L₁ L₂ src v η D F p,
          ball p X.radius ⊆ ball 0 s ×ˢ ball 0 s := by
  let G := g₁ 0
  have hG : G.PosDef := hg₁.2 0 I.zero_mem
  obtain ⟨η,hη,r₀,hr₀,hplan⟩ := normalized_cross_anchor_uniform_side left I hg₁ hg₂ heq (A := A) hδ hv
  obtain ⟨rK,hrK,hKball⟩ := Metric.isOpen_iff.mp I.U.isOpen 0 I.zero_mem
  let K := closedBall (0 : E n) (rK/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ I.U := (closedBall_subset_ball (half_lt_self hrK)).trans hKball
  obtain ⟨rP,hrP,hphysical⟩ := CrossPlan.run_physical i₀ h₁ h₂ hK hKU hs hsA
  obtain ⟨k,hk,M,hM,hbounds⟩ := nrm_bounds hG
  let B := k + 3
  let T := 1 + 2*M*(B+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₁ : 1 ≤ T := by
    dsimp [T]
    linarith [mul_nonneg (show 0 ≤ 2*M by positivity) (show 0 ≤ B+1 by positivity)]
  refine ⟨η,hη,?_⟩
  intro s hs₀
  let m := min (min s (rK/2)) (min r₀ rP)
  let r := m / T
  have hm : 0 < m := lt_min (lt_min hs₀ (half_pos hrK)) (lt_min hr₀ hrP)
  have hr : 0 < r := div_pos hm hT
  have hm₁ : m ≤ s := (min_le_left ..).trans (min_le_left ..)
  have hm₂ : m ≤ rK/2 := (min_le_left ..).trans (min_le_right ..)
  have hm₃ : m ≤ r₀ := (min_le_right ..).trans (min_le_left ..)
  have hm₄ : m ≤ rP := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r,hr,?_⟩
  intro c hc p hpx hpy hpne hpord hpheight D hDo hDU hDlayer F hF
  let a := lowerPoint left p
  let d := nrm G (p.1-p.2)
  have hd : 0 < d := nrm_pos hG (sub_ne_zero.mpr hpne)
  let om := d⁻¹ • (lowerPoint (!left) p - lowerPoint left p)
  let A' := pairAffine a d
  let p₀ := centrePair left om
  have hpD : d • om = lowerPoint (!left) p - lowerPoint left p := by
    simp [om,smul_smul,hd.ne']
  have hU₀ : A' p₀ = p := by
    cases left <;> apply Prod.ext <;>
      simp [A',pairAffine,GB.affine,p₀,a,centrePair,lowerPoint,hpD]
  have hOm₀ : nrm G (lowerPoint (!left) p - lowerPoint left p) = d := by
    cases left
    · rfl
    · change nrm G (p.2-p.1) = nrm G (p.1-p.2)
      rw [show p.2-p.1 = -(p.1-p.2) by abel,nrm_neg]
  have hom : nrm G om = 1 := by
    rw [show om = d⁻¹ • (lowerPoint (!left) p - lowerPoint left p) from rfl,
      nrm_smul,abs_of_pos (inv_pos.mpr hd),hOm₀,inv_mul_cancel₀ hd.ne']
  have hom2 : qd G (fun i => om i) = 1 := by
    rw [← show nrm G om ^ 2 = qd G (fun i => om i) from nrm_sq hG om, hom, one_pow]
  have homN : ‖om‖ ≤ k := by simpa [hom] using (hbounds om).1
  have haN : ‖a‖ < r := by cases left; exact hpy; exact hpx
  have hdN : d < 2*M*r := by
    have hd' := (hbounds (p.1-p.2)).2
    have hdiff := norm_sub_le p.1 p.2
    have he : ‖p.1-p.2‖ < 2*r := by linarith only [hdiff,hpx,hpy]
    have hh := mul_lt_mul_of_pos_left he hM
    linarith only [hd',hh]
  have hrT : r*T = m := div_mul_cancel₀ _ hT.ne'
  have hrM : r ≤ m := by
    rw [← hrT]
    exact le_mul_of_one_le_right hr.le hT₁
  have haK : a ∈ K := mem_closedBall.mpr (by rw [dist_zero_right]; exact haN.le.trans (hrM.trans hm₂))
  have had : 0 ≤ heightAtScale I.ρ a d om := by
    rw [heightAtScale,ite_eq_right hd.ne']; refine div_nonneg (sub_nonneg.mpr ?_) hd.le
    have heqH : GB.affine a d om = lowerPoint (!left) p := by
      change d • om + a = _
      rw [hpD,show a = lowerPoint left p from rfl,sub_add_cancel]
    rwa [heqH]
  have hdR : d < r₀ := by
    have hR : 2*M*r ≤ m := by
      rw [← hrT]
      have hTm : 2*M ≤ T := by dsimp [T]; nlinarith only [mul_nonneg (show 0 ≤ 2*M by positivity) hB.le]
      nlinarith only [mul_le_mul_of_nonneg_left hTm hr.le]
    exact hdN.trans_le (hR.trans hm₃)
  obtain ⟨X,⟨W⟩,⟨anchor⟩,hX,C,hC,hXC,hCsub,hCmargin⟩ :=
    hplan a d c om (haN.trans_le (hrM.trans hm₃)) (by simpa [abs_of_pos hd] using hdR) hc hom2 had
  have hNbound (q : P n) (hq : q ∈ closedBall p₀ 2) : ‖q.1‖ ≤ B ∧ ‖q.2‖ ≤ B := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff,dist_eq_norm,dist_eq_norm] at hq
    have hcent : ‖p₀.1‖ ≤ k ∧ ‖p₀.2‖ ≤ k := by
      cases left
      · exact ⟨homN,by simpa [p₀,centrePair] using hk.le⟩
      · exact ⟨by simpa [p₀,centrePair] using hk.le,homN⟩
    have hq₁ := norm_add_le (q.1-p₀.1) p₀.1
    have hq₂ := norm_add_le (q.2-p₀.2) p₀.2
    rw [sub_add_cancel] at hq₁ hq₂
    exact ⟨by dsimp [B]; linarith only [hq.1,hq₁,hcent.1],
      by dsimp [B]; linarith only [hq.2,hq₂,hcent.2]⟩
  have hPhys (z : E n) (hz : ‖z‖ ≤ B) : ‖GB.affine a d z‖ < m := by
    have hAz := norm_add_le (d • z) a
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd] at hAz
    have hBz := mul_le_mul_of_nonneg_left hz hd.le
    have hBr := mul_lt_mul_of_pos_right hdN hB
    have hrte : r * (1 + 2*M*B) ≤ m := by
      rw [← hrT]
      exact mul_le_mul_of_nonneg_left (by dsimp [T]; nlinarith only [hM]) hr.le
    dsimp [GB.affine]
    nlinarith only [hAz,hBz,hBr,haN,hrte]
  have hΩ₁K : GB.affine a d '' closure X.Ω₁ ⊆ K := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy⟩ := X.conn₂.nonempty
    have h := hPhys z (hNbound (z,y) (hX ⟨hz,subset_closure hy⟩).2).1
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact h.le.trans hm₂)
  have hΩ₂K : GB.affine a d '' closure X.Ω₂ ⊆ K := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩ := X.conn₁.nonempty
    have h := hPhys y (hNbound (z,y) (hX ⟨subset_closure hz,hy⟩).2).2
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact h.le.trans hm₂)
  have hΩ₁U : GB.affine a d '' X.Ω₁ ⊆ I.U := (image_mono subset_closure).trans (hΩ₁K.trans hKU)
  have hΩ₂U : GB.affine a d '' X.Ω₂ ⊆ I.U := (image_mono subset_closure).trans (hΩ₂K.trans hKU)
  have hR : ∃ R ∈ Ioo 0 rP, GB.affine a d '' X.Ω₂ ⊆ ball a R := by
    refine ⟨d*(B+1),⟨mul_pos hd (by positivity),?_⟩,?_⟩
    · have hD := mul_lt_mul_of_pos_right hdN (show 0 < B+1 by positivity)
      have hTr : (2*M*r)*(B+1) ≤ m := by
        rw [← hrT]
        dsimp [T]
        nlinarith only [hr]
      exact (hD.trans_le hTr).trans_le hm₄
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz⟩ := X.conn₁.nonempty
      have hyB := (hNbound (z,y) (hX ⟨subset_closure hz,subset_closure hy⟩).2).2
      rw [mem_ball,dist_eq_norm]
      simp only [GB.affine,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact mul_lt_mul_of_pos_left (by linarith only [hyB]) hd
  have hOld {q : P n} (hqb : q ∈ closedBall p₀ 2) (hqn : q ∈ offDiag)
      (hqPos : 0 < c * (nrm G (q.1-q.2) - 1) - heightAtScale I.ρ a d (lowerPoint left q)) :
      A' q ∈ D := by
    have ⟨hq₁,hq₂⟩ := hNbound q hqb
    apply hDlayer
    refine ⟨⟨⟨?_,?_⟩,?_⟩,physical_positive_margin_side left I hd hpheight hqPos⟩
    · rw [mem_ball,dist_zero_right]
      exact (hPhys q.1 hq₁).trans_le hm₁
    · rw [mem_ball,dist_zero_right]
      exact (hPhys q.2 hq₂).trans_le hm₁
    · exact (GB.affine_measurableEmbedding a hd.ne').injective.ne hqn
  obtain ⟨σ₁,σ₂,hσ₁,hσ₂,hσσ,hI₁,hI₂⟩ :=
    W.interp_scaled i₀ h₁ h₂ hg₁ hg₂ κ₁ κ₂ hpr₁ hpr₂ a hd hΩ₁U hΩ₂U
  have hCD : A' '' C ⊆ D := by
    rintro _ ⟨q,hq,rfl⟩
    exact hOld (hCsub hq).2 (hCsub hq).1 (hη.trans (hCmargin q hq))
  obtain ⟨H,hH,he⟩ := hphysical X a haK d hd hΩ₁K hΩ₂K hR (hX.trans inter_subset_left)
    σ₁ σ₂ hσ₁ hσ₂ hσσ hI₁ hI₂ C hC hXC D hDo hDU hCD F hF
  have hOU : A' '' X.output ⊆ UU I.U := by
    rintro _ ⟨q,hq,rfl⟩
    have hqX : q ∈ closure X.Ω₁ ×ˢ closure X.Ω₂ :=
      ⟨subset_closure (X.oSub₁ hq.1),subset_closure (X.oSub₂ hq.2)⟩
    exact ⟨⟨hΩ₁U ⟨_, X.oSub₁ hq.1,rfl⟩,hΩ₂U ⟨_,X.oSub₂ hq.2,rfl⟩⟩,
      (GB.affine_measurableEmbedding a hd.ne').injective.ne (hX hqX).1⟩
  have hVD : A' '' anchor.tube ⊆ D := by
    rintro _ ⟨q,hq,rfl⟩
    have hqX := anchor.tube_output hq
    have hqX' : q ∈ closure X.Ω₁ ×ˢ closure X.Ω₂ :=
      ⟨subset_closure (X.oSub₁ hqX.1),subset_closure (X.oSub₂ hqX.2)⟩
    exact hOld (hX hqX').2 (hX hqX').1 (hη.trans (anchor.tube_margin q hq))
  have hOSmall : A' '' X.output ⊆ ball 0 s ×ˢ ball 0 s := by
    rintro _ ⟨q,hq,rfl⟩
    have hqX : q ∈ closure X.Ω₁ ×ˢ closure X.Ω₂ :=
      ⟨subset_closure (X.oSub₁ hq.1),subset_closure (X.oSub₂ hq.2)⟩
    have hh := hNbound q (hX hqX).2
    exact ⟨mem_ball.mpr (by rw [dist_zero_right]; exact (hPhys q.1 hh.1).trans_le hm₁),
      mem_ball.mpr (by rw [dist_zero_right]; exact (hPhys q.2 hh.2).trans_le hm₁)⟩
  obtain ⟨P',hP'⟩ := anchor.to_physical h₁ h₂ hF a hd (G := g₁)
    (show d = nrm (g₁ 0) (p.1-p.2) from rfl) hU₀ hOU hVD hH he
  exact ⟨P',hP'.trans hOSmall⟩

end LocalCalderon.Thm21.Geom.C8
