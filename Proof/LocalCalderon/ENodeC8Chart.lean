module

public import Proof.LocalCalderon.ENodeC8Assembly
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology TopologicalSpace
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT


section MonotoneChart
variable {Z : Type*} [TopologicalSpace Z]

/-- Replace the vertical coordinate of an open cylinder by a continuous,
strictly increasing function along each fibre. -/
theorem monotone_product_chart {V : Set Z} (hVo : IsOpen V) {a b : ℝ} (hab : a < b)
    (h : Z × ℝ → ℝ) (hc : ContinuousOn h (V ×ˢ Icc a b))
    (hm : ∀ z ∈ V, StrictMonoOn (fun s => h (z,s)) (Icc a b)) :
    ∃ e : OpenPartialHomeomorph (Z × ℝ) (Z × ℝ),
      e.source = V ×ˢ Ioo a b ∧
      e.target = {p | p.1 ∈ V ∧ h (p.1,a) < p.2 ∧ p.2 < h (p.1,b)} ∧
      ⇑e = fun p => (p.1, h p) := by
  classical
  let S := V ×ˢ Ioo a b
  let T := {p : Z × ℝ | p.1 ∈ V ∧ h (p.1,a) < p.2 ∧ p.2 < h (p.1,b)}
  let f : Z × ℝ → Z × ℝ := fun p => (p.1, h p)
  have hFind (p : Z × ℝ) (hp : p ∈ T) : ∃ s ∈ Ioo a b, h (p.1,s) = p.2 := by
    have hs : ContinuousOn (fun s => h (p.1,s)) (Icc a b) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs => ⟨hp.1,hs⟩)
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc hab.le hs ⟨hp.2.1.le,hp.2.2.le⟩
    refine ⟨s,⟨?_,?_⟩,he⟩
    · exact lt_of_le_of_ne hs.1 fun hEq => (ne_of_lt hp.2.1) (by simpa [← hEq] using he)
    · exact lt_of_le_of_ne hs.2 fun hEq => (ne_of_lt hp.2.2) (by simpa [hEq] using he.symm)
  let inv : Z × ℝ → ℝ := fun p => if hp : p ∈ T then (hFind p hp).choose else a
  let g : Z × ℝ → Z × ℝ := fun p => (p.1,inv p)
  have hInv (p : Z × ℝ) (hp : p ∈ T) : inv p ∈ Ioo a b ∧ h (p.1,inv p) = p.2 := by
    rw [show inv p = (hFind p hp).choose from dite_eq_left hp]
    exact (hFind p hp).choose_spec
  have hF (p : Z × ℝ) (hp : p ∈ S) : f p ∈ T := by
    refine ⟨hp.1,hm p.1 hp.1 ⟨le_rfl,hab.le⟩ ⟨hp.2.1.le,hp.2.2.le⟩ hp.2.1,?_⟩
    exact hm p.1 hp.1 ⟨hp.2.1.le,hp.2.2.le⟩ ⟨hab.le,le_rfl⟩ hp.2.2
  have hg (p : Z × ℝ) (hp : p ∈ T) : g p ∈ S := ⟨hp.1,(hInv p hp).1⟩
  have hleft (p : Z × ℝ) (hp : p ∈ S) : g (f p) = p := by
    have h := hInv (f p) (hF p hp)
    have he : inv (f p) = p.2 := (hm p.1 hp.1).injOn
      ⟨h.1.1.le,h.1.2.le⟩ ⟨hp.2.1.le,hp.2.2.le⟩ h.2
    exact Prod.ext rfl he
  have hright (p : Z × ℝ) (hp : p ∈ T) : f (g p) = p :=
    Prod.ext rfl (hInv p hp).2
  have hAt {z : Z} (hz : z ∈ V) {s : ℝ} (hs : s ∈ Icc a b) :
      ContinuousAt (fun z => h (z,s)) z := by
    apply ContinuousOn.continuousAt _ (hVo.mem_nhds hz)
    exact hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hz' => ⟨hz',hs⟩)
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have hZa := (hAt hp.1 (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)).comp
      (x := p) continuousAt_fst
    have hZb := (hAt hp.1 (show b ∈ Icc a b from ⟨hab.le,le_rfl⟩)).comp
      (x := p) continuousAt_fst
    filter_upwards [continuousAt_fst.eventually (hVo.mem_nhds hp.1),
      hZa.eventually_lt continuousAt_snd hp.2.1, continuousAt_snd.eventually_lt hZb hp.2.2]
      with q hq hqa hqb
    exact ⟨hq,hqa,hqb⟩
  have hgcont : ContinuousOn g T := by
    refine continuous_fst.continuousOn.prodMk ?_
    intro p hp
    have hs := (hInv p hp).1
    have he := (hInv p hp).2
    apply tendsto_order.mpr
    constructor
    · intro L hL
      obtain ⟨s,hsL,hsi⟩ := exists_between ( max_lt hs.1 hL)
      have hsI : s ∈ Icc a b := ⟨(le_max_left ..).trans hsL.le,hsi.le.trans hs.2.le⟩
      have hcont := (hAt hp.1 hsI).comp (x := p) continuousAt_fst
      have hlt : h (p.1,s) < p.2 := (hm p.1 hp.1 hsI ⟨hs.1.le,hs.2.le⟩ hsi).trans_eq he
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcont.eventually_lt continuousAt_snd hlt)]
        with q hq hql
      have hqg := hInv q hq
      have hsq : s < inv q := by
        by_contra! hn
        exact (not_lt_of_ge ((hm q.1 hq.1).monotoneOn ⟨hqg.1.1.le,hqg.1.2.le⟩ hsI hn))
          (by rw [hqg.2]; exact hql)
      exact ((le_max_right ..).trans_lt hsL).trans hsq
    · intro R hR
      obtain ⟨s,hsi,hsR⟩ := exists_between (lt_min hs.2 hR)
      have hsI : s ∈ Icc a b := ⟨hs.1.le.trans hsi.le,hsR.le.trans (min_le_left ..)⟩
      have hcont := (hAt hp.1 hsI).comp (x := p) continuousAt_fst
      have hlt : p.2 < h (p.1,s) := he.symm.trans_lt (hm p.1 hp.1 ⟨hs.1.le,hs.2.le⟩ hsI hsi)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuousAt_snd.eventually_lt hcont hlt)]
        with q hq hql
      have hqg := hInv q hq
      have hsq : inv q < s := by
        by_contra! hn
        exact (not_lt_of_ge ((hm q.1 hq.1).monotoneOn hsI ⟨hqg.1.1.le,hqg.1.2.le⟩ hn))
          (by rw [hqg.2]; exact hql)
      exact hsq.trans (hsR.trans_le (min_le_right ..))
  let e : OpenPartialHomeomorph (Z × ℝ) (Z × ℝ) :=
    ⟨⟨⟨f,g,S,T,fun _ => hF _,fun _ => hg _,fun _ => hleft _,fun _ => hright _⟩,
      continuous_fst.continuousOn.prodMk (hc.mono (prod_mono subset_rfl Ioo_subset_Icc_self)),
      hgcont⟩,hVo.prod isOpen_Ioo,hTo⟩
  exact ⟨e,rfl,rfl,rfl⟩

end MonotoneChart
end LocalCalderon.Thm21.Geom.C8
