module

public import Proof.LocalCalderon.ENodeC8StartPlan
public import Proof.LocalCalderon.ENodeC8AnchoredPlan
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace
open LocalCalderon LocalCalderon.Thm21 MT
variable {n : ℕ}
abbrev StartParam (n : ℕ) := ((E n × ℝ) × ℝ) × E n

theorem StartPlan.anchor_nhds (I : Interface n) {g₀ : Matrix (Fin n) (Fin n) ℝ}
    (W : StartPlan g₀ (fderiv ℝ I.ρ 0)) {om v : E n} (hom : nrm g₀ om = 1)
    (hv : 0 < fderiv ℝ I.ρ 0 v) :
    ∀ᶠ p : ((E n × ℝ) × ℝ) × E n in 𝓝 (((0,0),0),om),
      nrm g₀ p.2 = 1 →
      Nonempty (CrossAnchor W.X (p.2,0) v p.1.2
        (fun q => -min (heightAtScale I.ρ p.1.1.1 p.1.1.2 q.1)
          (heightAtScale I.ρ p.1.1.1 p.1.1.2 q.2))) := by
  let centre : P n := (om,0)
  let t := W.width / (2 * (‖((v,v) : P n)‖+1))
  have ht : 0 < t := by dsimp [t]; have := W.width_pos; positivity
  let z := centre - t • (v,v)
  have hclose (p : P n) : p - t • (v,v) ∈ ball p W.width := by
    have hcalc : p - t • (v,v) - p = -(t • (v,v)) := by apply Prod.ext <;> simp
    rw [mem_ball,dist_eq_norm,hcalc,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    have h1 : t * (2 * (‖((v,v) : P n)‖+1)) = W.width := by dsimp [t]; field_simp
    nlinarith only [h1,ht,mul_nonneg ht.le (norm_nonneg ((v,v) : P n)),W.width_pos]
  have hzO := W.output_cover om hom (hclose centre)
  have hzβ : fderiv ℝ I.ρ 0 z.2 < 0 := by
    change fderiv ℝ I.ρ 0 (0 - t • v) < 0
    simp only [map_sub,map_zero,map_smul,smul_eq_mul]
    linarith only [mul_pos ht hv]
  obtain ⟨w,hseg,hw⟩ := W.reach_y z hzO hzβ
  have hOo : IsOpen W.X.output := W.X.oOpen₁.prod W.X.oOpen₂
  have hβo : IsOpen {q : P n | fderiv ℝ I.ρ 0 q.2 < 0} :=
    isOpen_lt ((fderiv ℝ I.ρ 0).continuous.comp continuous_snd) continuous_const
  obtain ⟨V,K,hVo,hVc,hzV,hwV,hVK,hK,hKV⟩ := segment_tube (hOo.inter hβo) hseg
  have hVout : V ⊆ W.X.output := hVK.trans (hKV.trans inter_subset_left)
  have hVin : (V ∩ W.X.input).Nonempty := ⟨w,hwV,hw.2⟩
  have hMargin : ∀ᶠ p : StartParam n in 𝓝 (((0,0),0),om), ∀ q ∈ K,
      p.1.2 < -min (heightAtScale I.ρ p.1.1.1 p.1.1.2 q.1)
        (heightAtScale I.ρ p.1.1.1 p.1.1.2 q.2) := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    let p₀ : StartParam n × P n := ((((0,0),0),om),q)
    have hmap₁ : Continuous (fun k : StartParam n × P n => (k.1.1.1,k.2.1)) := by fun_prop
    have hmap₂ : Continuous (fun k : StartParam n × P n => (k.1.1.1,k.2.2)) := by fun_prop
    have h₁ := (heightAtScale_continuous_zero I.smooth 0 q.1).comp
      (x := p₀) hmap₁.continuousAt
    have h₂ := (heightAtScale_continuous_zero I.smooth 0 q.2).comp
      (x := p₀) hmap₂.continuousAt
    have hLeft : ContinuousAt (fun k : StartParam n × P n => k.1.1.2) p₀ := by fun_prop
    refine hLeft.eventually_lt (h₁.min h₂).neg ?_
    have hqβ : fderiv ℝ I.ρ 0 q.2 < 0 := (hKV hq).2
    simp [p₀,heightAtScale]
    exact Or.inr hqβ
  have hShift : ∀ᶠ p : StartParam n in 𝓝 (((0,0),0),om),
      ((p.2,0) : P n) - t • (v,v) ∈ V := by
    have hC : Continuous (fun p : StartParam n => ((p.2,0) : P n) - t • (v,v)) := by fun_prop
    exact hC.continuousAt.eventually (hVo.mem_nhds hzV)
  have hWidth : ∀ᶠ p : StartParam n in 𝓝 (((0,0),0),om), p.1.2 < W.width :=
    (continuous_snd.comp continuous_fst).continuousAt.eventually_lt continuousAt_const W.width_pos
  filter_upwards [hMargin,hShift,hWidth] with p hp hpV hpW hpUnit
  exact ⟨⟨W.width,hpW,W.output_cover p.2 hpUnit,t,ht,hclose _,V,hVo,hVc,hpV,hVout,hVin,
    fun q hq => hp q (hVK hq)⟩⟩

theorem StartPlan.anchor_uniform (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (W : StartPlan G (fderiv ℝ I.ρ 0))
    {v : E n} (hv : 0 < fderiv ℝ I.ρ 0 v) :
    ∃ η > 0, ∃ r₀ > 0, ∀ a : E n, ∀ r : ℝ, ∀ om : E n,
      ‖a‖ < r₀ → |r| < r₀ → nrm G om = 1 →
      Nonempty (CrossAnchor W.X (om,0) v η
        (fun q => -min (heightAtScale I.ρ a r q.1) (heightAtScale I.ρ a r q.2))) := by
  let S := {om : E n | qd G (fun i => om i) = 1}
  have hS := compact_unit_chords hG
  have hTube : ∀ᶠ p : (E n × ℝ) × ℝ in 𝓝 ((0,0),0), ∀ om ∈ S, nrm G om = 1 →
      Nonempty (CrossAnchor W.X (om,0) v p.2
        (fun q => -min (heightAtScale I.ρ p.1.1 p.1.2 q.1) (heightAtScale I.ρ p.1.1 p.1.2 q.2))) := by
    refine hS.eventually_forall_of_forall_eventually fun om hom => ?_
    have hq : nrm G om = 1 := by
      change qd G (fun i => om i) = 1 at hom
      simp [nrm,hom]
    exact W.anchor_nhds I hq hv
  obtain ⟨r,hr,hrball⟩ := Metric.mem_nhds_iff.mp hTube
  refine ⟨r/2,half_pos hr,r,hr,fun a s om ha hs hom => ?_⟩
  have hp : ((a,s),r/2) ∈ ball (((0 : E n), (0 : ℝ)), (0 : ℝ)) r := by
    simp only [mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff, Real.norm_eq_abs,
      abs_of_nonneg (half_pos hr).le]
    exact ⟨⟨ha,hs⟩,half_lt_self hr⟩
  have hom' : om ∈ S := by
    change qd G (fun i => om i) = 1
    rw [← show nrm G om ^ 2 = qd G (fun i => om i) from nrm_sq hG om,hom,one_pow]
  exact hrball hp om hom' hom

end LocalCalderon.Thm21.Geom.C8
