module

public import Proof.LocalCalderon.ENodeC8CrossLevelPlan
public import Proof.LocalCalderon.ENodeC8FlatLevel
public import Proof.LocalCalderon.ENodeC8HeightScale
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology TopologicalSpace _root_.Metric Matrix
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT
variable {n : ℕ}

theorem continuous_nrm (G : Matrix (Fin n) (Fin n) ℝ) : Continuous (nrm G) := by
  have hc := (contDiff_qd G).continuous.comp
    (show Continuous (fun z : E n => ((z, 0) : P n)) from continuous_id.prodMk continuous_const)
  change Continuous (fun z : E n => Real.sqrt (qd G (fun i => z i)))
  simpa [Function.comp_def] using hc.sqrt

theorem compact_unit_chords {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    IsCompact {om : E n | qd G (fun i => om i) = 1} := by
  obtain ⟨R, hR, hl⟩ := posdef_lower hG
  have hc : Continuous (fun z : E n => qd G (fun i => z i)) := by
    simpa [Function.comp_def] using (contDiff_qd G).continuous.comp
      (show Continuous (fun z : E n => ((z, 0) : P n)) from continuous_id.prodMk continuous_const)
  apply (isCompact_closedBall (0 : E n) (Real.sqrt ((n : ℝ) * R))).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro z hz
  have h1 := norm_sq_le_coord z
  have h2 := hl (fun i => z i)
  change qd G (fun i => z i) = 1 at hz
  rw [hz, mul_one] at h2
  rw [mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg z) (by positivity)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n))

set_option maxHeartbeats 1400000 in
/-- For a fixed normalized positive level, freeze the cross neighborhoods at the flat
limit and keep both strictness and a positive input margin under perturbation. -/
theorem normalized_cross_plan_nhds (I : Interface n)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0)
    {c : ℝ} (hc : 0 < c) {om : E n} (hom : qd (g₁ 0) (fun i => om i) = 1)
    (hord : 0 ≤ fderiv ℝ I.ρ 0 om) :
    ∀ᶠ k : ((E n × ℝ) × ℝ) × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
      ∃ X : CrossPlan n, Nonempty (CrossCut X (metricAtScale g₁ k.1.1) (metricAtScale g₂ k.1.1)) ∧
        ball (k.2.2, (0 : E n)) k.1.2 ⊆ X.output ∧
        closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∧
        ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧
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
  obtain ⟨X, ⟨W⟩, hXbox, hXout, hPath, C, hC, hXC, hCsub⟩ :=
    cross_plan_mixed (fun _ => G) (fun _ => G) hFlat hFlat ρ hρ p₀ (by simp)
      hρ0 htest (ball_mem_nhds _ (half_pos hR))
  have hXouto : IsOpen X.output := X.oOpen₁.prod X.oOpen₂
  obtain ⟨s, hs, hsout⟩ := Metric.isOpen_iff.mp hXouto _ hXout
  have hsep : closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag := by
    rw [← closure_prod_eq]
    have hsmall : X.Ω₁ ×ˢ X.Ω₂ ⊆ ball p₀ (R/2) :=
      hXbox.trans (inter_subset_left.trans interior_subset)
    exact (closure_mono hsmall).trans (closure_ball_subset_closedBall.trans
      ((closedBall_subset_ball (half_lt_self hR)).trans (hball.trans inter_subset_right)))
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
      ∀ q ∈ C, k.1.2 < k.2.1 * (nrm G (q.1 - q.2) - 1) -
        heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2 := by
    refine hC.eventually_forall_of_forall_eventually fun q hq => ?_
    let k₀ : (((E n × ℝ) × ℝ) × (ℝ × E n)) × P n := ((((0,0),0),(c,om)),q)
    have hH := heightAtScale_continuous_zero I.smooth 0 q.2
    have hMap : Continuous (fun k : (((E n × ℝ) × ℝ) × (ℝ × E n)) × P n => (k.1.1.1, k.2.2)) := by
      fun_prop
    have hη := hH.comp (x := k₀) hMap.continuousAt
    have hN : Continuous (fun k : (((E n × ℝ) × ℝ) × (ℝ × E n)) × P n => nrm G (k.2.1 - k.2.2)) :=
      (continuous_nrm G).comp (by fun_prop)
    have hC' : k₀.1.1.2 < k₀.1.2.1 * (nrm G (q.1 - q.2) - 1) -
        heightAtScale I.ρ k₀.1.1.1.1 k₀.1.1.1.2 q.2 := by
      have hqball : q ∈ ball p₀ R :=
        ball_subset_ball (half_le_self hR.le) (interior_subset (hCsub hq).1)
      have heqρ := (hball hqball).1
      have hqpos := (hCsub hq).2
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
      dist ((k.2.2, 0) : P n) p₀ < s / 2 := by
    have hc : Continuous (fun k : ((E n × ℝ) × ℝ) × (ℝ × E n) => ((k.2.2, 0) : P n)) := by fun_prop
    have hpball : ball p₀ (s / 2) ∈ 𝓝 p₀ := ball_mem_nhds p₀ (half_pos hs)
    have ht : Tendsto (fun k : ((E n × ℝ) × ℝ) × (ℝ × E n) => ((k.2.2, 0) : P n))
        (𝓝 (((0,0),0),(c,om))) (𝓝 p₀) := hc.continuousAt
    exact ht.eventually hpball
  have houtR : ∀ᶠ k : ((E n × ℝ) × ℝ) × (ℝ × E n) in 𝓝 (((0,0),0),(c,om)),
      k.1.2 < s / 2 :=
    (continuous_snd.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (half_pos hs)
  have hπ : Tendsto (fun k : ((E n × ℝ) × ℝ) × (ℝ × E n) => k.1.1)
      (𝓝 (((0,0),0),(c,om))) (𝓝 (0,0)) := (continuous_fst.comp continuous_fst).continuousAt
  filter_upwards [hπ.eventually hW₁, hπ.eventually hW₂, hCmargin, hcenter, houtR]
    with k hk₁ hk₂ hkC hkcenter hkR
  refine ⟨X, ⟨W.changeMetrics hk₁ hk₂⟩, ?_, hsep, C, hC, hXC, hkC⟩
  intro q hq
  apply hsout
  rw [mem_ball] at hq ⊢
  exact (dist_triangle q (k.2.2, 0) p₀).trans_lt (by linarith only [hq, hkcenter, hkR])


/-- The positive output radius and input margin can be chosen uniformly over a compact
range of positive levels and all separated directions with the second endpoint lower. -/
theorem normalized_cross_plan_uniform (I : Interface n)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0) {δ A : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∃ r₀ > 0, ∀ a : E n, ∀ r c : ℝ, ∀ om : E n,
      ‖a‖ < r₀ → |r| < r₀ → c ∈ Icc δ A → qd (g₁ 0) (fun i => om i) = 1 →
      0 ≤ heightAtScale I.ρ a r om →
      ∃ X : CrossPlan n, Nonempty (CrossCut X (metricAtScale g₁ (a,r)) (metricAtScale g₂ (a,r))) ∧
        ball (om, (0 : E n)) η ⊆ X.output ∧
        closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∧
        ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧
          ∀ q ∈ C, η < c * (nrm (g₁ 0) (q.1 - q.2) - 1) - heightAtScale I.ρ a r q.2 := by
  let T := Icc δ A ×ˢ {om : E n | qd (g₁ 0) (fun i => om i) = 1}
  have hT : IsCompact T := isCompact_Icc.prod (compact_unit_chords (hg₁.2 0 I.zero_mem))
  let Params := ((E n × ℝ) × ℝ) × (ℝ × E n)
  let ok : Params → Prop := fun k => 0 ≤ heightAtScale I.ρ k.1.1.1 k.1.1.2 k.2.2 →
      ∃ X : CrossPlan n, Nonempty (CrossCut X (metricAtScale g₁ k.1.1) (metricAtScale g₂ k.1.1)) ∧
        ball (k.2.2, (0 : E n)) k.1.2 ⊆ X.output ∧
        closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag ∧
        ∃ C : Set (P n), IsCompact C ∧ X.input ⊆ C ∧
          ∀ q ∈ C, k.1.2 < k.2.1 * (nrm (g₁ 0) (q.1 - q.2) - 1) -
            heightAtScale I.ρ k.1.1.1 k.1.1.2 q.2
  have htube : ∀ᶠ t : (E n × ℝ) × ℝ in 𝓝 ((0,0),0), ∀ k ∈ T, ok (t,k) := by
    refine hT.eventually_forall_of_forall_eventually ?_
    rintro ⟨c,om⟩ ⟨hc,hom⟩
    by_cases hord : 0 ≤ fderiv ℝ I.ρ 0 om
    · exact (normalized_cross_plan_nhds I hg₁ hg₂ heq (hδ.trans_le hc.1) hom hord).mono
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
