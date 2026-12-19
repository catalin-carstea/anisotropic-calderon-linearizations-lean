module

public import Proof.LocalCalderon.ENodeC8StartAnchor
public import Proof.LocalCalderon.ENodeC8PositiveCross
import Proof.LocalCalderon.ENodeC8SwapCross
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace MeasureTheory
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}


def exteriorGap (I : Interface n) (a : E n) (d : ℝ) (q : P n) : ℝ :=
  -min (heightAtScale I.ρ a d q.1) (heightAtScale I.ρ a d q.2)

theorem exteriorGap_swap (I : Interface n) (a : E n) (d : ℝ) (q : P n) :
    exteriorGap I a d q.swap = exteriorGap I a d q := by
  simp [exteriorGap, min_comm]

structure StartData (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ)
    (L₁ L₂ : Op n) (left : Bool) (v : E n) where
  X : CrossPlan n
  C : Set (P n)
  compactC : IsCompact C
  input : X.input ⊆ C
  C_in : C ⊆ closure X.Ω₁ ×ˢ closure X.Ω₂
  sep : closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag
  σ₁ : ℝ
  σ₂ : ℝ
  σ₁_range : σ₁ ∈ Ioo (0 : ℝ) 1
  σ₂_range : σ₂ ∈ Ioo (0 : ℝ) 1
  σ_sum : 1 < σ₁ + σ₂
  interps : ∀ᶠ p in smallScale n,
    Interp (opAtScale L₁ p.1 p.2).appT X.Ω₁ X.S₁ X.O₁ σ₁ ∧
    Interp (opAtScale L₂ p.1 p.2).app X.Ω₂ X.S₂ X.O₂ σ₂
  exterior : ∀ᶠ p in 𝓝 ((0,0) : E n × ℝ), ∀ q ∈ C, 0 < exteriorGap I p.1 p.2 q
  η : ℝ
  η_pos : 0 < η
  r₀ : ℝ
  r₀_pos : 0 < r₀
  anchor : ∀ a : E n, ∀ r : ℝ, ∀ om : E n, ‖a‖ < r₀ → |r| < r₀ → nrm G om = 1 →
    Nonempty (CrossAnchor X (centrePair left om) v η (exteriorGap I a r))

theorem CrossPlan.input_sub_closures (X : CrossPlan n) :
    X.input ⊆ closure X.Ω₁ ×ˢ closure X.Ω₂ :=
  union_subset (prod_mono subset_closure (X.sSub₂.trans subset_closure))
    (prod_mono (X.sSub₁.trans subset_closure) subset_closure)

theorem startData_exists (left : Bool) (hn : 2 ≤ n) (I : Interface n)
    {L₁ L₂ : Op n} (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (heq : g₁ 0 = g₂ 0) (κ₁ κ₂ : E n → ℂ)
    (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    Nonempty (StartData I (g₁ 0) L₁ L₂ left v) := by
  cases left
  · obtain ⟨W,σ₁,σ₂,hσ₁,hσ₂,hσ,hInterp⟩ :=
      startPlan_exists hn I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂
    obtain ⟨η,hη,r₀,hr₀,hAnchor⟩ := W.anchor_uniform I (hg₁.2 0 I.zero_mem) hv
    let K := W.support ∩ (closure W.X.Ω₁ ×ˢ closure W.X.Ω₂)
    have hK : IsCompact K := W.support_compact.inter_right (isClosed_closure.prod isClosed_closure)
    refine ⟨⟨W.X,K,hK,subset_inter W.input_subset W.X.input_sub_closures,inter_subset_right,
      W.separated,σ₁,σ₂,hσ₁,hσ₂,hσ,hInterp,?_,η,hη,r₀,hr₀,hAnchor⟩⟩
    exact (W.exterior_stable I).mono fun p hp q hq => neg_pos.mpr (hp q hq.1)
  · obtain ⟨W,σ₂,σ₁,hσ₂,hσ₁,hσ,hInterp⟩ :=
      startPlan_exists_with_roles false hn I h₂ h₁ hg₂ hg₁ heq.symm κ₂ κ₁ hpr₂ hpr₁
    obtain ⟨η,hη,r₀,hr₀,hAnchor⟩ := W.anchor_uniform I (hg₂.2 0 I.zero_mem) hv
    let K := (Prod.swap '' W.support) ∩ (closure W.X.swap.Ω₁ ×ˢ closure W.X.swap.Ω₂)
    have hK : IsCompact K := (W.support_compact.image continuous_swap).inter_right
      (isClosed_closure.prod isClosed_closure)
    refine ⟨⟨W.X.swap,K,hK,?_,inter_subset_right,?_,
      σ₁,σ₂,hσ₁,hσ₂,by rwa [add_comm],?_,?_,η,hη,r₀,hr₀,?_⟩⟩
    · intro q hq
      exact ⟨⟨q.swap,W.input_subset (W.X.swap_input.mp hq),Prod.swap_swap q⟩,
        W.X.swap.input_sub_closures hq⟩
    · intro q hq
      exact (swap_offDiag q).mp (W.separated (a := q.swap) ⟨hq.2,hq.1⟩)
    · exact hInterp.mono fun _ hp => ⟨hp.2,hp.1⟩
    · filter_upwards [W.exterior_stable I] with p hp
      intro q hq
      obtain ⟨u,hu,he⟩ := hq.1
      rw [← he,exteriorGap_swap]
      exact neg_pos.mpr (hp u hu)
    · intro a r om ha hr hom
      obtain ⟨J⟩ := hAnchor a r om ha hr (by simpa only [← heq] using hom)
      have he : exteriorGap I a r ∘ (Prod.swap : P n → P n) = exteriorGap I a r :=
        funext (exteriorGap_swap I a r)
      have Js := J.swap
      change CrossAnchor W.X.swap ((om,0) : P n).swap v η
        (exteriorGap I a r ∘ Prod.swap) at Js
      rw [he] at Js
      exact ⟨Js⟩

theorem physical_exterior (I : Interface n) {a : E n} {d : ℝ} (hd : 0 < d)
    (ha : I.ρ a = 0) {q : P n} (hq : 0 < exteriorGap I a d q)
    (hqu : pairAffine a d q ∈ UU I.U) : pairAffine a d q ∈ I.X := by
  have ht := neg_pos.mp hq
  rw [min_lt_iff] at ht
  rcases ht with ht | ht
  · rw [heightAtScale,ite_eq_right hd.ne',ha,sub_zero,div_lt_iff₀ hd,zero_mul] at ht
    exact ⟨Or.inl ⟨⟨hqu.1.1,ht⟩,hqu.1.2⟩,hqu.2⟩
  · rw [heightAtScale,ite_eq_right hd.ne',ha,sub_zero,div_lt_iff₀ hd,zero_mul] at ht
    exact ⟨Or.inr ⟨hqu.1.1,⟨hqu.1.2,ht⟩⟩,hqu.2⟩


set_option maxHeartbeats 1300000 in
theorem startCross_exists_side (left : Bool) (i₀ : Fin n) (hn : 2 ≤ n)
    (I : Interface n) {L₁ L₂ : Op n} (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (heq : g₁ 0 = g₂ 0) (κ₁ κ₂ : E n → ℂ)
    (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    {src : P n → ℂ} (hs : L2LocOn (UU I.U) src)
    (hsA : ∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    ∃ η > 0, ∀ s > 0, ∃ r > 0, ∀ p : P n,
      ‖p.1‖ < r → ‖p.2‖ < r → p.1 ≠ p.2 → I.ρ (lowerPoint left p) = 0 →
      ∀ F : P n → ℂ, WeakSrc L₁ L₂ src I.X F →
        ∃ W : PositiveCross I (g₁ 0) L₁ L₂ src v η I.X F p, ball p W.radius ⊆ ball 0 s ×ˢ ball 0 s := by
  let G := g₁ 0
  have hG : G.PosDef := hg₁.2 0 I.zero_mem
  obtain ⟨S⟩ := startData_exists left hn I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂ hv
  let X := S.X
  obtain ⟨rK,hrK,hKball⟩ := Metric.isOpen_iff.mp I.U.isOpen 0 I.zero_mem
  let K := closedBall (0 : E n) (rK/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ I.U := (closedBall_subset_ball (half_lt_self hrK)).trans hKball
  obtain ⟨rP,hrP,hphysical⟩ := CrossPlan.run_physical i₀ h₁ h₂ hK hKU hs hsA
  obtain ⟨r₀,hr₀,hAtScale⟩ := Metric.mem_nhdsWithin_iff.mp
    (S.interps.and (nhdsWithin_le_nhds S.exterior))
  have hBdd : Bornology.IsBounded (closure X.Ω₁ ∪ closure X.Ω₂) :=
    X.bd₁.closure.union X.bd₂.closure
  obtain ⟨B₀,hB₀⟩ := isBounded_iff_forall_norm_le.mp hBdd
  let B := max 1 B₀
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have hBound (z : E n) (hz : z ∈ closure X.Ω₁ ∪ closure X.Ω₂) : ‖z‖ ≤ B :=
    (hB₀ z hz).trans (le_max_right ..)
  obtain ⟨k,hk,M,hM,hbounds⟩ := nrm_bounds hG
  let T := 1 + 2*M*(B+1)
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₁ : 1 ≤ T := by
    dsimp [T]
    linarith [mul_nonneg (show 0 ≤ 2*M by positivity) (show 0 ≤ B+1 by positivity)]
  refine ⟨S.η,S.η_pos,?_⟩
  intro s hs₀
  let m := min (min s (rK/2)) (min (min r₀ S.r₀) rP)
  let r := m / T
  have hm : 0 < m := lt_min (lt_min hs₀ (half_pos hrK)) (lt_min (lt_min hr₀ S.r₀_pos) hrP)
  have hr : 0 < r := div_pos hm hT
  have hm₁ : m ≤ s := (min_le_left ..).trans (min_le_left ..)
  have hm₂ : m ≤ rK/2 := (min_le_left ..).trans (min_le_right ..)
  have hm₃ : m ≤ min r₀ S.r₀ := (min_le_right ..).trans (min_le_left ..)
  have hm₄ : m ≤ rP := (min_le_right ..).trans (min_le_right ..)
  refine ⟨r,hr,?_⟩
  intro p hpx hpy hpne hpzero F hF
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
  have hdR : d < min r₀ S.r₀ := by
    have hR : 2*M*r ≤ m := by
      rw [← hrT]
      have hTm : 2*M ≤ T := by dsimp [T]; nlinarith only [mul_nonneg (show 0 ≤ 2*M by positivity) hB.le]
      nlinarith only [mul_le_mul_of_nonneg_left hTm hr.le]
    exact hdN.trans_le (hR.trans hm₃)
  obtain ⟨anchor⟩ := S.anchor a d om (haN.trans_le (hrM.trans (hm₃.trans (min_le_right ..))))
    (by simpa [abs_of_pos hd] using hdR.trans_le (min_le_right ..)) hom
  have hscaled : ((a,d) : E n × ℝ) ∈ ball 0 r₀ ∩ {p | 0 < p.2} := by
    refine ⟨?_,hd⟩
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_of_pos hd]
    exact ⟨haN.trans_le (hrM.trans (hm₃.trans (min_le_left ..))),hdR.trans_le (min_le_left ..)⟩
  have ⟨⟨hI₁,hI₂⟩,hExterior⟩ := hAtScale hscaled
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
    have h := hPhys z (hBound z (Or.inl hz))
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact h.le.trans hm₂)
  have hΩ₂K : GB.affine a d '' closure X.Ω₂ ⊆ K := by
    rintro _ ⟨y,hy,rfl⟩
    have h := hPhys y (hBound y (Or.inr hy))
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact h.le.trans hm₂)
  have hR : ∃ R ∈ Ioo 0 rP, GB.affine a d '' X.Ω₂ ⊆ ball a R := by
    refine ⟨d*(B+1),⟨mul_pos hd (by positivity),?_⟩,?_⟩
    · have hD := mul_lt_mul_of_pos_right hdN (show 0 < B+1 by positivity)
      have hTr : (2*M*r)*(B+1) ≤ m := by
        rw [← hrT]
        dsimp [T]
        nlinarith only [hr]
      exact (hD.trans_le hTr).trans_le hm₄
    · rintro _ ⟨y,hy,rfl⟩
      have hyB := hBound y (Or.inr (subset_closure hy))
      rw [mem_ball,dist_eq_norm]
      simp only [GB.affine,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      exact mul_lt_mul_of_pos_left (by linarith only [hyB]) hd
  have hUU (q : P n) (hq : q ∈ closure X.Ω₁ ×ˢ closure X.Ω₂) : A' q ∈ UU I.U :=
    ⟨⟨hKU (hΩ₁K ⟨_,hq.1,rfl⟩),hKU (hΩ₂K ⟨_,hq.2,rfl⟩)⟩,
      (GB.affine_measurableEmbedding a hd.ne').injective.ne (S.sep hq)⟩
  have hDo : IsOpen I.X := by
    have ho : IsOpen I.W := I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)
    exact ((ho.prod I.U.isOpen).union (I.U.isOpen.prod ho)).inter isClosed_diagonal.isOpen_compl
  have hCD : A' '' S.C ⊆ I.X := by
    rintro _ ⟨q,hq,rfl⟩
    exact physical_exterior I hd hpzero (hExterior _ hq) (hUU q (S.C_in hq))
  obtain ⟨H,hH,hEq⟩ := hphysical X a haK d hd hΩ₁K hΩ₂K hR S.sep _ _
    S.σ₁_range S.σ₂_range S.σ_sum hI₁ hI₂ S.C S.compactC S.input
    I.X hDo (cross_sub_UU I) hCD F hF
  have hNormOut : X.output ⊆ closure X.Ω₁ ×ˢ closure X.Ω₂ :=
    prod_mono (X.oSub₁.trans subset_closure) (X.oSub₂.trans subset_closure)
  have hOU : A' '' X.output ⊆ UU I.U := by
    rintro _ ⟨q,hq,rfl⟩
    exact hUU q (hNormOut hq)
  have hVD : A' '' anchor.tube ⊆ I.X := by
    rintro _ ⟨q,hq,rfl⟩
    exact physical_exterior I hd hpzero (S.η_pos.trans (anchor.tube_margin q hq))
      (hUU q (hNormOut (anchor.tube_output hq)))
  obtain ⟨W,hW⟩ := anchor.to_physical h₁ h₂ hF a hd (G := g₁)
    (show d = nrm (g₁ 0) (p.1-p.2) from rfl) hU₀ hOU hVD hH hEq
  refine ⟨W,hW.trans ?_⟩
  rintro _ ⟨q,hq,rfl⟩
  have ⟨hq₁,hq₂⟩ := hNormOut hq
  exact ⟨mem_ball.mpr (by rw [dist_zero_right]; exact (hPhys q.1 (hBound _ (Or.inl hq₁))).trans_le hm₁),
    mem_ball.mpr (by rw [dist_zero_right]; exact (hPhys q.2 (hBound _ (Or.inr hq₂))).trans_le hm₁)⟩

end LocalCalderon.Thm21.Geom.C8
