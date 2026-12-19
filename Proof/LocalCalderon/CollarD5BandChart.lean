module

public import Proof.LocalCalderon.CollarD5FrontFamily
import Mathlib

/-! Reparameterize the collar chart by the slice parameter of the front. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter LocalCalderon.Thm21
open scoped Topology ENNReal
variable {n : ℕ}

/-- An open chart whose final coordinate traverses the moving fronts. -/
structure FrontChart {C : Collar n} {m : ℕ} {a : ℝ} (D : FrontFamily C m a) (s : ℝ) where
  e : OpenPartialHomeomorph (P n) (Horiz n × ℝ)
  radius : Horiz n × ℝ → ℝ
  source : e.source = D.e.source
  radius_mono : ∀ z ∈ C.horizontal, StrictMono (fun t => radius (z,t))
  radius_front : ∀ z ∈ C.horizontal, ∀ t ∈ Icc s 1, radius (z,t) = D.R (z,t)
  target : ∀ q, q ∈ e.target ↔ q.1 ∈ C.horizontal ∧ radius q ∈ Ioo 0 a
  backward : ∀ q ∈ e.target, e.symm q = D.e.symm (q.1, radius q)
  forward : ∀ p ∈ e.source, (D.e p).1 = (e p).1 ∧ (D.e p).2 = radius (e p)

theorem front_chart_exists {C : Collar n} {m : ℕ} {a s : ℝ} (D : FrontFamily C m a)
    (hs : s ∈ Ioc (0 : ℝ) 1) : Nonempty (FrontChart D s) := by
  let clamp := fun t : ℝ => min 1 (max s t)
  let f := fun q : Horiz n × ℝ => D.R (q.1,clamp q.2) + (q.2 - clamp q.2)
  have hm (t : ℝ) : clamp t ∈ Ioc (0 : ℝ) 1 :=
    ⟨hs.1.trans_le (le_min hs.2 (le_max_left _ _)), min_le_left _ _⟩
  have hc : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
  have hf : ContinuousOn f (C.horizontal ×ˢ univ) := by
    let g : Horiz n × ℝ → Horiz n × ℝ := fun q => (q.1,clamp q.2)
    have hg : Continuous g := continuous_fst.prodMk (hc.comp continuous_snd)
    have hu : MapsTo g (C.horizontal ×ˢ univ) (C.horizontal ×ˢ Ioc 0 1) :=
      fun q hq => ⟨hq.1, hm q.2⟩
    exact (D.continuous.comp hg.continuousOn hu).add
      (continuous_snd.sub (hc.comp continuous_snd)).continuousOn
  have hp (z : Horiz n) (hz : z ∈ C.horizontal) :
      StrictMono (fun t => f (z,t)) ∧ Function.Surjective (fun t => f (z,t)) := by
    have hs1 : Icc s 1 ⊆ Ioc (0 : ℝ) 1 := fun _ h => ⟨hs.1.trans_le h.1,h.2⟩
    have hR : ContinuousOn (fun t => D.R (z,t)) (Icc s 1) :=
      D.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => ⟨hz, hs1 ht⟩)
    exact clamp_extend_strict_surj hs.2 ((D.order z hz).mono hs1) hR
  obtain ⟨g, gs, gt, gf⟩ := vertical_homeomorph C.horizontal_open hf
    (fun z hz => (hp z hz).1) (fun z hz => (hp z hz).2)
  let e := D.e.trans g.symm
  have he : e.source = D.e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    change D.e.source ∩ D.e ⁻¹' g.target = D.e.source
    rw [gt, inter_eq_left]
    intro p hp
    have h := D.target ▸ D.e.map_source hp
    exact ⟨h.1, mem_univ _⟩
  have ht (q : Horiz n × ℝ) : q ∈ e.target ↔ q.1 ∈ C.horizontal ∧ f q ∈ Ioo 0 a := by
    rw [OpenPartialHomeomorph.trans_target]
    change (q ∈ g.source ∧ g q ∈ D.e.target) ↔ _
    rw [gs]
    rw [gf, D.target]
    exact ⟨fun h => ⟨h.1.1,h.2.2⟩, fun h => ⟨⟨h.1,mem_univ _⟩,h⟩⟩
  refine ⟨⟨e, f, he, fun z hz => (hp z hz).1, ?_, ht, ?_, ?_⟩⟩
  · intro z hz t ht
    have hcl : clamp t = t := by dsimp [clamp]; rw [max_eq_right ht.1, min_eq_right ht.2]
    simp [f, hcl]
  · intro q _
    change D.e.symm (g q) = _
    rw [gf]
  · intro p hp
    have hp₀ := he ▸ hp
    have hp' : D.e p ∈ g.target := gt.symm ▸ (show D.e p ∈ C.horizontal ×ˢ univ from
      ⟨(D.target ▸ D.e.map_source hp₀).1,mem_univ _⟩)
    have H := g.right_inv hp'
    change g (e p) = D.e p at H
    rw [gf] at H
    exact ⟨(congrArg Prod.fst H).symm,(congrArg Prod.snd H).symm⟩

/-- The positive side of any level through the chart agrees locally with
the side of larger chart parameter. -/
theorem FrontChart.front_germ {C : Collar n} {m : ℕ} {a s : ℝ} {D : FrontFamily C m a}
    (F : FrontChart D s) (hs : 0 < s) {z : Horiz n} (hz : z ∈ C.horizontal)
    {t : ℝ} (ht : t ∈ Icc s 1) :
    let p := F.e.symm (z,t)
    p ∈ C.Near m t ∧ C.ell m t p = 1 / 2 ∧
      ∀ᶠ q in 𝓝 p, (1 / 2 < C.ell m t q) ↔ (q ∈ F.e.source ∧ t < (F.e q).2) := by
  let p := F.e.symm (z,t)
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨hs.trans_le ht.1,ht.2⟩
  have hsize := (D.size z hz t ht').2
  have hτa : D.R (z,t) < a := hsize.2.trans (D.near z hz t ht')
  have htgt : (z,t) ∈ F.e.target := (F.target _).2 ⟨hz, by rw [F.radius_front z hz t ht]; exact ⟨hsize.1,hτa⟩⟩
  have hpF : p ∈ F.e.source := F.e.map_target htgt
  have hpD : p ∈ D.e.source := F.source ▸ hpF
  have hF : F.e p = (z,t) := F.e.right_inv htgt
  have hD : D.e p = (z,D.R (z,t)) := by
    have H := F.forward p hpF
    rw [hF, F.radius_front z hz t ht] at H
    exact Prod.ext H.1 H.2
  have he := D.dist_eq p hpD
  rw [hD] at he
  have hyd : p.2 = z.1 := he.1.symm
  have hdist : C.d p.1 p.2 = D.R (z,t) := he.2.symm
  have hpLog : p ∈ C.logDomain a := D.source ▸ hpD
  have hpfinite := hpLog.2.2.trans ENNReal.ofReal_lt_top
  have hNear : p ∈ C.Near m t := by
    refine ⟨interior_subset hpLog.1,hpLog.2.1, ?_⟩
    have hZ : 0 ≤ 10 * C.z m t p.2 := by
      have h := D1.cc_r_pos C m ht'.1 p.2
      unfold Collar.z
      positivity
    apply (ENNReal.toReal_le_toReal hpfinite.ne ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hZ]
    change C.d p.1 p.2 ≤ 10 * C.z m t p.2
    rw [hdist, hyd]
    exact hsize.2.le
  have hL : C.ell m t p = 1 / 2 := by
    rw [← D.e.left_inv hpD,hD]
    exact D.root z hz t ht'
  have hf : ContinuousAt (fun q => (D.e q).2) p := (D.e.continuousAt hpD).snd
  have htz : ContinuousAt (fun q : P n => C.z m t q.2) p := by
    have hyc : p.2 ∈ C.Ωc := ((C.Y_def ▸ interior_subset hpLog.1) : _ ∧ _ ∧ _).1
    have h := slice_radius_continuousAt m ht'.1 hyc
    exact h.comp_of_eq (continuous_const.prodMk continuous_snd).continuousAt rfl
  have hk : ContinuousAt (fun q => 10 * C.z m t q.2 - (D.e q).2) p := (htz.const_mul _).sub hf
  have hkap : 0 < 10 * C.z m t p.2 - (D.e p).2 := by
    rw [hyd,hD, sub_pos]
    exact hsize.2
  refine ⟨hNear,hL,?_⟩
  filter_upwards [F.e.open_source.mem_nhds hpF, hk.eventually (lt_mem_nhds hkap)] with q hq hqnear
  let w := (F.e q).1
  have hqD : q ∈ D.e.source := F.source ▸ hq
  have hP := F.forward q hq
  have hQ := (F.target _).1 (F.e.map_source hq)
  have hd' := D.dist_eq q hqD
  have hwq : (D.e q).1 = w := hP.1
  have hw : w.1 = q.2 := (congrArg Prod.fst hwq).symm.trans hd'.1
  have ht₁ : (D.e q).2 ∈ Ioo 0 (10 * C.z m t w.1) := by
    change 0 < 10 * C.z m t q.2 - (D.e q).2 at hqnear
    rw [hw]
    exact ⟨hP.2 ▸ hQ.2.1, sub_pos.mp hqnear⟩
  have ht₂ := (D.size w hQ.1 t ht').2
  have hroot := D.root w hQ.1 t ht'
  have Heq : D.e.symm (w,(D.e q).2) = q := by
    rw [← hwq, Prod.eta]
    exact D.e.left_inv hqD
  have HH := (D.radial w hQ.1 t ht').lt_iff_lt ht₂ ht₁
  change C.ell m t (D.e.symm (w,D.R (w,t))) < C.ell m t (D.e.symm (w,(D.e q).2)) ↔ _ at HH
  rw [Heq,hroot,hP.2, ← F.radius_front w hQ.1 t ht] at HH
  exact HH.trans ((F.radius_mono w hQ.1).lt_iff_lt.trans (by simp [hq]))

end LocalCalderon.Thm21.Geom
