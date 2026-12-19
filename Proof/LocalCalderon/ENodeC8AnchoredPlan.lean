module

public import Proof.LocalCalderon.ENodeC8UniformPlan
public import Proof.LocalCalderon.ENodeC8Anchor
import Proof.LocalCalderon.PropGermChart
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT
variable {n : ℕ}

/-- A reference crossing whose output meets the known side in a connected
tube. The anchor moves vertically with the centre of crossing. -/
structure CrossAnchor (X : CrossPlan n) (centre : P n) (v : E n)
    (η : ℝ) (Q : P n → ℝ) where
  radius : ℝ
  radius_gt : η < radius
  radius_covers : ball centre radius ⊆ X.output
  time : ℝ
  time_pos : 0 < time
  anchor_close : centre - time • (v,v) ∈ ball centre radius
  tube : Set (P n)
  tube_open : IsOpen tube
  tube_conn : IsConnected tube
  anchor_mem : centre - time • (v,v) ∈ tube
  tube_output : tube ⊆ X.output
  tube_input : (tube ∩ X.input).Nonempty
  tube_margin : ∀ q ∈ tube, η < Q q

set_option maxHeartbeats 1400000 in
/-- For a fixed normalized positive level, freeze the cross neighborhoods at the flat
limit and keep both strictness and a positive input margin under perturbation. -/
theorem normalized_cross_anchor_retained_nhds (I : Interface n)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0)
    {c : ℝ} (hc : 0 < c) {om : E n} (hom : qd (g₁ 0) (fun i => om i) = 1)
    (hord : 0 ≤ fderiv ℝ I.ρ 0 om) {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    ∃ X : CrossPlan n, Nonempty (CrossCut X (fun _ => g₁ 0) (fun _ => g₁ 0)) ∧
      closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∧
      ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧ C ⊆ offDiag ∧
        ∀ᶠ k : ((E n × ℝ) × ℝ) × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
          Nonempty (CrossCut X (metricAtScale g₁ k.1.1) (metricAtScale g₂ k.1.1)) ∧
          Nonempty (CrossAnchor X (k.2.2,0) v k.1.2
            (fun q => k.2.1 * (nrm (g₁ 0) (q.1 - q.2) - 1) -
              heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2)) ∧
          closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ closedBall (k.2.2,0) 2 ∧
          C ⊆ closedBall (k.2.2,0) 2 ∧
          ∀ q ∈ C, k.1.2 < k.2.1 * (nrm (g₁ 0) (q.1 - q.2) - 1) -
            heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2 := by
  let G := g₁ 0
  let β := fderiv ℝ I.ρ 0
  let J : Interface n := ⟨⊤, β, by simp, β.contDiff, map_zero β, by simp [β.hasFDerivAt.fderiv, β, I.regular]⟩
  let p₀ : P n := (om, 0)
  have hG : G.PosDef := hg₁.2 0 I.zero_mem
  have hp : p₀.1 ≠ p₀.2 := by
    intro he
    have hz : om = 0 := he
    simp [hz, qd, bf] at hom
  obtain ⟨f, hf, hef⟩ := branch_smooth_germ J hG c hp Prod.snd contDiff_snd
  let ρ : P n → ℝ := fun q => f q - c
  have hρ : ContDiff ℝ ∞ ρ := hf.sub contDiff_const
  have he : ρ =ᶠ[𝓝 p₀] (fun q => c * nrm G (q.1 - q.2) - (β q.2 + c)) := by
    filter_upwards [hef] with q hq
    dsimp [ρ]
    rw [hq]
    change (c * nrm G (q.1 - q.2) - β q.2) - c = _
    ring
  have hρ0 : ρ p₀ = 0 := by
    rw [he.self_of_nhds]
    simp [p₀, nrm, G, hom]
  have htest := flat_mixed_test hG hom I.regular hord hc hρ he
  have hFlat : SmoothElliptic (⊤ : Opens (E n)) (fun _ => G) :=
    ⟨fun _ _ => contDiffOn_const, fun _ _ => hG⟩
  have hAgree : {q | ρ q = c * nrm G (q.1 - q.2) - (β q.2 + c)} ∈ 𝓝 p₀ := he
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hAgree
    (isOpen_compl_iff.mpr isClosed_diagonal |>.mem_nhds hp :
      offDiag ∈ 𝓝 p₀))
  let R' := min (R / 2) 1
  have hR' : 0 < R' := lt_min (half_pos hR) one_pos
  have hR'R : R' ≤ R / 2 := min_le_left ..
  have hR'₁ : R' ≤ 1 := min_le_right ..
  obtain ⟨X, ⟨W⟩, hXbox, hXout, hPath, C, hC, hXC, hCsub⟩ :=
    cross_plan_mixed (fun _ => G) (fun _ => G) hFlat hFlat ρ hρ p₀ (by simp)
      hρ0 htest (ball_mem_nhds _ hR')
  have hXouto : IsOpen X.output := X.oOpen₁.prod X.oOpen₂
  obtain ⟨s₀, hs₀, hsout₀⟩ := Metric.isOpen_iff.mp hXouto _ hXout
  let s := min s₀ R'
  have hs : 0 < s := lt_min hs₀ hR'
  have hsout := (ball_subset_ball (min_le_left s₀ R')).trans hsout₀
  let t := s / (8 * (‖((v,v) : P n)‖ + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  let z := p₀ - t • (v,v)
  have hzclose : dist z p₀ < s / 4 := by
    rw [dist_eq_norm, show z - p₀ = -(t • (v,v)) by apply Prod.ext <;> simp [z], norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    have h1 : t * (8 * (‖((v,v) : P n)‖ + 1)) = s := by dsimp [t]; field_simp
    nlinarith only [h1, ht, hs, mul_nonneg ht.le (norm_nonneg ((v,v) : P n))]
  have hzball : z ∈ ball p₀ R := by
    have hsR : s ≤ R / 2 := (min_le_right ..).trans hR'R 
    exact mem_ball.mpr (hzclose.trans (by linarith only [hsR,hR]))
  have hzρ : 0 < ρ z := by
    have heqρ := (hball hzball).1
    change ρ z = c * nrm G (z.1 - z.2) - (β z.2 + c) at heqρ
    have hzD : z.1 - z.2 = om := by
      change om - t • v - (0 - t • v) = om
      abel
    have hnom : nrm G om = 1 := by simp [nrm, G, hom]
    have hβz : β z.2 = -(t * β v) := by
      change β (0 - t • v) = _
      simp
    rw [heqρ, hzD, hnom, hβz, mul_one]
    have hpos : 0 < t * β v := mul_pos ht hv
    linarith only [hpos]
  obtain ⟨w, hseg, hw⟩ := hPath z ⟨hsout (mem_ball.mpr (hzclose.trans (by linarith))), hzρ⟩
  obtain ⟨V, K', hVo, hVc, hzV, hwV, hVK, hK', hK'out⟩ :=
    segment_tube (hXouto.inter (isOpen_lt continuous_const hρ.continuous)) hseg
  have hVout : V ⊆ X.output := hVK.trans (hK'out.trans inter_subset_left)
  have hVin : (V ∩ X.input).Nonempty := ⟨w,hwV,hw.2⟩
  have hCunion : IsCompact (C ∪ K') := hC.union hK'
  have hQ (q : P n) (hq : q ∈ C ∪ K') :
      q ∈ ball p₀ R ∧ 0 < ρ q := by
    rcases hq with hq | hq
    · exact ⟨ball_subset_ball (hR'R.trans (half_le_self hR.le)) (interior_subset (hCsub hq).1), (hCsub hq).2⟩
    · have hOutΩ : X.output ⊆ X.Ω₁ ×ˢ X.Ω₂ := prod_mono X.oSub₁ X.oSub₂
      exact ⟨ball_subset_ball (hR'R.trans (half_le_self hR.le))
        (interior_subset (hXbox (hOutΩ (hK'out hq).1)).1), (hK'out hq).2⟩
  have hclosed : closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ closedBall p₀ R' := by
    rw [← closure_prod_eq]
    have hsmall : X.Ω₁ ×ˢ X.Ω₂ ⊆ ball p₀ R' :=
      hXbox.trans (inter_subset_left.trans interior_subset)
    exact (closure_mono hsmall).trans closure_ball_subset_closedBall
  have hsep : closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag :=
    hclosed.trans ((closedBall_subset_ball (hR'R.trans_lt (half_lt_self hR))).trans
      (hball.trans inter_subset_right))
  have h0g₁ : metricAtScale g₁ (0,0) = (fun _ => G) := by
    funext x
    simp [metricAtScale, GB.affine, G]
  have h0g₂ : metricAtScale g₂ (0,0) = (fun _ => G) := by
    funext x
    simp [metricAtScale, GB.affine, G, heq]
  have hW₁ := strict_parameter_compact (g := metricAtScale g₁) (p₀ := (0,0))
    W.cut₁.hK W.cut₁.hψ (fun x _ => by simpa [metricAtScale, GB.affine] using hG)
    (fun x _ i j => (metricAtScale_continuous g₁ I.U.isOpen hg₁ I.zero_mem x i j i).1)
    (fun x _ k i j => (metricAtScale_continuous g₁ I.U.isOpen hg₁ I.zero_mem x i j k).2)
    (by rw [h0g₁]; exact W.cut₁.hstrict)
  have hW₂ := strict_parameter_compact (g := metricAtScale g₂) (p₀ := (0,0))
    W.cut₂.hK W.cut₂.hψ (fun x _ => by simpa [metricAtScale, GB.affine, ← heq] using hG)
    (fun x _ i j => (metricAtScale_continuous g₂ I.U.isOpen hg₂ I.zero_mem x i j i).1)
    (fun x _ k i j => (metricAtScale_continuous g₂ I.U.isOpen hg₂ I.zero_mem x i j k).2)
    (by rw [h0g₂]; exact W.cut₂.hstrict)
  have hCmargin : ∀ᶠ k : ((E n × ℝ) × ℝ) × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
      ∀ q ∈ C ∪ K', k.1.2 < k.2.1 * (nrm G (q.1 - q.2) - 1) -
        heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2 := by
    refine hCunion.eventually_forall_of_forall_eventually fun q hq => ?_
    let k₀ : (((E n × ℝ) × ℝ) × (ℝ × E n)) × P n := ((((0,0),0),(c,om)),q)
    have hH := heightAtScale_continuous_zero I.smooth 0 q.2
    have hMap : Continuous (fun k : (((E n × ℝ) × ℝ) × (ℝ × E n)) × P n => (k.1.1.1, k.2.2)) := by
      fun_prop
    have hη := hH.comp (x := k₀) hMap.continuousAt
    have hN : Continuous (fun k : (((E n × ℝ) × ℝ) × (ℝ × E n)) × P n => nrm G (k.2.1 - k.2.2)) :=
      (continuous_nrm G).comp (by fun_prop)
    have hC' : k₀.1.1.2 < k₀.1.2.1 * (nrm G (q.1 - q.2) - 1) -
        heightAtScale I.ρ k₀.1.1.1.1 k₀.1.1.1.2 q.2 := by
      obtain ⟨hqball, hqpos⟩ := hQ q hq
      have heqρ := (hball hqball).1
      change 0 < ρ q at hqpos
      rw [heqρ] at hqpos
      simp [k₀, heightAtScale]
      change β q.2 < c * (nrm G (q.1 - q.2) - 1)
      linarith only [hqpos]
    exact (show ContinuousAt (fun k : (((E n × ℝ) × ℝ) × (ℝ × E n)) × P n =>
      k.1.1.2) k₀ by fun_prop).eventually_lt
        (((show ContinuousAt (fun k : (((E n × ℝ) × ℝ) × (ℝ × E n)) × P n =>
          k.1.2.1) k₀ by fun_prop).mul (hN.continuousAt.sub continuousAt_const)).sub hη) hC'
  have hcenter : ∀ᶠ k : ((E n × ℝ) × ℝ) × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
      dist ((k.2.2, 0) : P n) p₀ < s / 4 := by
    have hc : Continuous (fun k : ((E n × ℝ) × ℝ) × (ℝ × E n) => ((k.2.2, 0) : P n)) := by fun_prop
    have hpball : ball p₀ (s / 4) ∈ 𝓝 p₀ := ball_mem_nhds p₀ (by positivity)
    have ht : Tendsto (fun k : ((E n × ℝ) × ℝ) × (ℝ × E n) => ((k.2.2, 0) : P n))
        (𝓝 (((0,0),0),(c,om))) (𝓝 p₀) := hc.continuousAt
    exact ht.eventually hpball
  have houtR : ∀ᶠ k : ((E n × ℝ) × ℝ) × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
      k.1.2 < s / 2 :=
    (continuous_snd.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (half_pos hs)
  have hπ : Tendsto (fun k : ((E n × ℝ) × ℝ) × (ℝ × E n) => k.1.1)
      (𝓝 (((0,0),0),(c,om))) (𝓝 (0,0)) := (continuous_fst.comp continuous_fst).continuousAt
  have hVert : ∀ᶠ k : ((E n × ℝ) × ℝ) × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
      ((k.2.2, 0) : P n) - t • (v,v) ∈ V := by
    have hc : Continuous (fun k : ((E n × ℝ) × ℝ) × (ℝ × E n) => ((k.2.2, 0) : P n) - t • (v,v)) := by
      fun_prop
    exact hc.continuousAt.eventually (hVo.mem_nhds hzV)
  refine ⟨X, ⟨W⟩, hsep, C, hC, hXC, (fun q hq => (hball (hQ q (Or.inl hq)).1).2), ?_⟩
  filter_upwards [hπ.eventually hW₁, hπ.eventually hW₂, hCmargin, hcenter, houtR, hVert]
    with k hk₁ hk₂ hkC hkcenter hkR hkV
  have hOut : ball (k.2.2, 0) (s/2) ⊆ X.output := by
    intro q hq
    apply hsout
    rw [mem_ball] at hq ⊢
    exact (dist_triangle q (k.2.2, 0) p₀).trans_lt (by linarith only [hq,hkcenter,hs])
  have hAz : ((k.2.2,0) : P n) - t • (v,v) ∈ ball (k.2.2, 0) (s/2) := by
    rw [mem_ball, dist_eq_norm]
    have hq := hzclose
    rw [dist_eq_norm] at hq
    simp only [z, sub_sub_cancel_left, norm_neg] at hq
    have he : ((k.2.2,0) : P n) - t • (v,v) - (k.2.2,0) = -(t • (v,v)) := by apply Prod.ext <;> simp
    rw [he, norm_neg]
    linarith
  have hBig : closedBall p₀ R' ⊆ closedBall (k.2.2,0) 2 := by
    intro q hq
    have hq' := mem_closedBall.mp hq
    have hs₁ : s ≤ 1 := (min_le_right ..).trans hR'₁
    rw [mem_closedBall]
    exact (dist_triangle q p₀ (k.2.2,0)).trans (by
      rw [dist_comm p₀ (k.2.2,0)]
      linarith only [hq',hR'₁,hkcenter,hs₁])
  exact ⟨⟨W.changeMetrics hk₁ hk₂⟩,
    ⟨⟨s/2,hkR,hOut,t,ht,hAz,V,hVo,hVc,hkV,hVout,hVin,fun q hq => hkC q (Or.inr (hVK hq))⟩⟩,
    hclosed.trans hBig,
    hCsub.trans (inter_subset_left.trans (interior_subset.trans (ball_subset_closedBall.trans hBig))),
    fun q hq => hkC q (Or.inl hq)⟩

/-- Anchored crossing under small perturbations of the flat reference chart. -/
theorem normalized_cross_anchor_nhds (I : Interface n)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0)
    {c : ℝ} (hc : 0 < c) {om : E n} (hom : qd (g₁ 0) (fun i => om i) = 1)
    (hord : 0 ≤ fderiv ℝ I.ρ 0 om) {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    ∀ᶠ k : ((E n × ℝ) × ℝ) × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
      ∃ X : CrossPlan n, Nonempty (CrossCut X (metricAtScale g₁ k.1.1) (metricAtScale g₂ k.1.1)) ∧
        Nonempty (CrossAnchor X (k.2.2,0) v k.1.2
          (fun q => k.2.1 * (nrm (g₁ 0) (q.1 - q.2) - 1) -
            heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2)) ∧
        closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∩ closedBall (k.2.2,0) 2 ∧
        ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧ C ⊆ offDiag ∩ closedBall (k.2.2,0) 2 ∧
          ∀ q ∈ C, k.1.2 < k.2.1 * (nrm (g₁ 0) (q.1 - q.2) - 1) -
            heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2 := by
  obtain ⟨X, _, hsep, C, hC, hXC, hCd, h⟩ :=
    normalized_cross_anchor_retained_nhds I hg₁ hg₂ heq hc hom hord hv
  filter_upwards [h] with k hk
  exact ⟨X, hk.1, hk.2.1, subset_inter hsep hk.2.2.1, C, hC, hXC,
    subset_inter hCd hk.2.2.2.1, hk.2.2.2.2⟩

/-- The positive output radius and input margin can be chosen uniformly over a compact
range of positive levels and all separated directions with the second endpoint lower. -/
theorem normalized_cross_anchor_uniform (I : Interface n)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0) {δ A : ℝ} (hδ : 0 < δ)
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    ∃ η > 0, ∃ r₀ > 0, ∀ a : E n, ∀ r c : ℝ, ∀ om : E n,
      ‖a‖ < r₀ → |r| < r₀ → c ∈ Icc δ A → qd (g₁ 0) (fun i => om i) = 1 →
      0 ≤ heightAtScale I.ρ a r om →
      ∃ X : CrossPlan n, Nonempty (CrossCut X (metricAtScale g₁ (a,r)) (metricAtScale g₂ (a,r))) ∧
        Nonempty (CrossAnchor X (om,0) v η
          (fun q => c * (nrm (g₁ 0) (q.1 - q.2) - 1) - heightAtScale I.ρ a r q.2)) ∧
        closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∩ closedBall (om,0) 2 ∧
        ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧ C ⊆ offDiag ∩ closedBall (om,0) 2 ∧
          ∀ q ∈ C, η < c * (nrm (g₁ 0) (q.1 - q.2) - 1) - heightAtScale I.ρ a r q.2 := by
  let T := Icc δ A ×ˢ {om : E n | qd (g₁ 0) (fun i => om i) = 1}
  have hT : IsCompact T := isCompact_Icc.prod (compact_unit_chords (hg₁.2 0 I.zero_mem))
  let Params := ((E n × ℝ) × ℝ) × (ℝ × E n)
  let ok : Params → Prop := fun k => 0 ≤ heightAtScale I.ρ k.1.1.1 k.1.1.2 k.2.2 →
      ∃ X : CrossPlan n, Nonempty (CrossCut X (metricAtScale g₁ k.1.1) (metricAtScale g₂ k.1.1)) ∧
        Nonempty (CrossAnchor X (k.2.2,0) v k.1.2
          (fun q => k.2.1 * (nrm (g₁ 0) (q.1 - q.2) - 1) - heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2)) ∧
        closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∩ closedBall (k.2.2,0) 2 ∧
        ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧ C ⊆ offDiag ∩ closedBall (k.2.2,0) 2 ∧
          ∀ q ∈ C, k.1.2 < k.2.1 * (nrm (g₁ 0) (q.1 - q.2) - 1) -
            heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2
  have htube : ∀ᶠ t : (E n × ℝ) × ℝ in 𝓝 ((0,0),0), ∀ k ∈ T, ok (t,k) := by
    refine hT.eventually_forall_of_forall_eventually ?_
    rintro ⟨c,om⟩ ⟨hc,hom⟩
    by_cases hord : 0 ≤ fderiv ℝ I.ρ 0 om
    · exact (normalized_cross_anchor_nhds I hg₁ hg₂ heq (hδ.trans_le hc.1) hom hord hv).mono
        fun _ h _ => h
    · have hH := heightAtScale_continuous_zero I.smooth 0 om
      have hMap : Continuous (fun k : Params => (k.1.1, k.2.2)) := by fun_prop
      have hh : heightAtScale I.ρ 0 0 om < 0 := by simpa [heightAtScale] using lt_of_not_ge hord
      exact ((hH.comp (x := (((0,0),0),(c,om))) hMap.continuousAt).eventually_lt continuousAt_const hh).mono
        (fun _ h hn => False.elim ((not_lt_of_ge hn) h))
  obtain ⟨s, hs, hsball⟩ := Metric.mem_nhds_iff.mp htube
  refine ⟨s / 2, half_pos hs, s, hs, fun a r c om ha hr hc hom hord => ?_⟩
  have hsmall : ((a,r),s/2) ∈ ball (((0 : E n), (0 : ℝ)), (0 : ℝ)) s := by
    simp only [mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff, Real.norm_eq_abs,
      abs_of_nonneg (half_pos hs).le]
    exact ⟨⟨ha, hr⟩, half_lt_self hs⟩
  exact hsball hsmall (c,om) ⟨hc,hom⟩ hord

end LocalCalderon.Thm21.Geom.C8
