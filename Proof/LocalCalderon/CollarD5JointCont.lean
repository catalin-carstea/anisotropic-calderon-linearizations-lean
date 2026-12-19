module

public import Proof.LocalCalderon.CollarD5ParamCont
public import Proof.LocalCalderon.CollarD5Polar
import Mathlib

/-! Joint continuity from monotonicity in the slice parameter. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter LocalCalderon.Thm21 D1
open scoped Topology ENNReal ContDiff
variable {n : ℕ}

/-- A monotone family with separately continuous slices is jointly continuous
on a closed parameter interval, locally in the auxiliary variable. -/
theorem continuousWithinAt_of_local_antitone {X : Type} [TopologicalSpace X]
    {F : ℝ × X → ℝ} {l r s : ℝ} {p : X} (hs : s ∈ Icc l r)
    (hpar : ContinuousWithinAt (fun t => F (t, p)) (Icc l r) s)
    (hpt : ∀ t ∈ Icc l r, ContinuousAt (fun q => F (t,q)) p)
    (hmono : ∀ᶠ q in 𝓝 p, AntitoneOn (fun t => F (t,q)) (Icc l r)) :
    ContinuousWithinAt F (Icc l r ×ˢ univ) (s,p) := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hD⟩ := Metric.continuousWithinAt_iff.mp hpar (ε / 2) (by positivity)
  let a := max l (s - δ / 2)
  let b := min r (s + δ / 2)
  have ha : a ∈ Icc l r := ⟨le_max_left .., max_le (hs.1.trans hs.2) (by linarith [hs.2])⟩
  have hb : b ∈ Icc l r := ⟨le_min (hs.1.trans hs.2) (by linarith [hs.1]), min_le_left ..⟩
  have has : a ≤ s := max_le hs.1 (by linarith)
  have hsb : s ≤ b := le_min hs.2 (by linarith)
  have ha' : dist a s < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr has)]
    have := le_max_right l (s - δ / 2)
    change s - δ / 2 ≤ a at this
    linarith
  have hb' : dist b s < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsb)]
    have := min_le_right r (s + δ / 2)
    change b ≤ s + δ / 2 at this
    linarith
  have hA := hD ha ha'
  have hB := hD hb hb'
  have hFa := (Metric.tendsto_nhds.mp (hpt a ha) (ε / 2) (by positivity))
  have hFb := (Metric.tendsto_nhds.mp (hpt b hb) (ε / 2) (by positivity))
  have htime : ∀ᶠ t in 𝓝[Icc l r] s, t ∈ Icc a b ∧ t ∈ Icc l r := by
    filter_upwards [self_mem_nhdsWithin, (Metric.ball_mem_nhds s (show 0 < δ / 2 by positivity) :
      _ ∈ 𝓝 s) |> nhdsWithin_le_nhds] with t ht htd
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at htd
    exact ⟨⟨max_le ht.1 (by linarith [htd.1]), le_min ht.2 (by linarith [htd.2])⟩, ht⟩
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  filter_upwards [htime.prod_mk ((hFa.and hFb).and hmono)] with q hq
  rcases hq with ⟨⟨hq, hqI⟩, ⟨hqA, hqB⟩, hm⟩
  have hu := hm ha hqI hq.1
  have hl := hm hqI hb hq.2
  rw [Real.dist_eq, abs_lt] at hA hB hqA hqB ⊢
  exact ⟨by linarith only [hl, hqB.1, hB.1], by linarith only [hu, hqA.2, hA.2]⟩

theorem slice_radius_continuousAt {C : Collar n} (m : ℕ) {s : ℝ} (hs : 0 < s) {y : E n}
    (hy : y ∈ C.Ωc) : ContinuousAt (fun q : ℝ × E n => C.z m q.1 q.2) (s,y) := by
  let f : ℝ × E n → ℝ × ℝ := fun q => (q.1,C.t q.2)
  have ht : ContinuousAt C.t y :=
    ((C.ψ_smooth y hy).contDiffAt (C.Ωc.isOpen.mem_nhds hy)).continuousAt.sub continuousAt_const
  have h2 : ContinuousAt (Prod.snd : ℝ × E n → E n) (s,y) := continuous_snd.continuousAt
  have hcomp : ContinuousAt (C.t ∘ Prod.snd) (s,y) := ht.comp h2
  have hf : ContinuousAt f (s,y) := continuous_fst.continuousAt.prodMk hcomp
  have hw := softplus_continuousOn_pos.continuousAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show f (s,y) ∈ Ioi 0 ×ˢ univ from ⟨hs, mem_univ _⟩))
  have hc : ContinuousAt (fun q => (wS q.1 (C.t q.2) ^ m) ^ (1 / 18 : ℝ)) (s,y) :=
    ((hw.comp hf).pow m).rpow_const (Or.inr (by norm_num))
  have he : (fun q : ℝ × E n => C.z m q.1 q.2) =ᶠ[𝓝 (s,y)]
      (fun q => (wS q.1 (C.t q.2) ^ m) ^ (1 / 18 : ℝ)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hs)] with q hq
    simp only [Collar.z, BG.Collar_r_eq C hq]
  exact hc.congr he.symm

/-- Both endpoints and the positive regularization parameter may vary within
the sufficiently short part of the collar. -/
theorem front_ell_joint_continuous (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ C : Collar n, C.Bounded K →
      ∀ a : ℝ, ∀ e : OpenPartialHomeomorph (P n) ((E n × UnitDirections n) × ℝ),
        e.source = C.logDomain a →
        (∀ p ∈ e.source, (e p).2 = C.d p.1 p.2) →
        ∀ {s : ℝ} {p : P n}, s ∈ Ioc (0 : ℝ) 1 → p ∈ e.source →
          C.d p.1 p.2 < 10 * C.z m s p.2 →
          ContinuousWithinAt (fun q : ℝ × P n => C.ell m q.1 q.2)
            (Ioc (0 : ℝ) 1 ×ˢ (univ : Set (P n))) (s,p) := by
  obtain ⟨mp, hP⟩ := ell_continuousWithinAt_param (n := n) K
  obtain ⟨md, hD⟩ := ell_contDiffAt_near (n := n) K
  obtain ⟨mm, hM⟩ := distance_param_strict_near (n := n) K
  refine ⟨1 + mp + md + mm, fun m hm C hC a e es ev s p hs hp hlt => ?_⟩
  have hpD : p ∈ C.logDomain a := es ▸ hp
  have hy := interior_subset hpD.1
  have hyc := ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  have hd : ContinuousAt (fun q : P n => C.d q.1 q.2) p := by
    have h' := (e.continuousAt hp).snd
    exact h'.congr (Filter.mem_of_superset (e.open_source.mem_nhds hp) ev)
  let d₀ : ℝ × P n → ℝ × E n := fun q => (q.1, q.2.2)
  have hd₀ : ContinuousAt d₀ (s,p) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hz₀ : ContinuousAt ((fun q : ℝ × E n => C.z m q.1 q.2) ∘ d₀) (s,p) :=
    (slice_radius_continuousAt m hs.1 hyc).comp_of_eq hd₀ rfl
  have h₁ : ContinuousAt (Prod.snd : ℝ × P n → P n) (s,p) := continuous_snd.continuousAt
  have hd' : ContinuousAt ((fun q : P n => C.d q.1 q.2) ∘ Prod.snd) (s,p) := hd.comp h₁
  have hdiff : ContinuousAt (fun q : ℝ × P n => 10 * C.z m q.1 q.2.2 - C.d q.2.1 q.2.2) (s,p) :=
    (hz₀.const_mul _).sub hd' 
  have he := hdiff.eventually (lt_mem_nhds (sub_pos.mpr hlt))
  rw [nhds_prod_eq] at he
  obtain ⟨I, hI, V, hV, hrect⟩ := mem_prod_iff.mp he
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hI
  let ε := min (s / 2) (δ / 2)
  have hε : 0 < ε := lt_min (by positivity [hs.1]) (by positivity)
  let J := Icc (s - ε) (min 1 (s + ε))
  have hsJ : s ∈ J := ⟨by linarith, le_min hs.2 (by linarith)⟩
  have hJI : J ⊆ I := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hε' : ε ≤ δ / 2 := min_le_right .. 
    have ht' := ht.2.trans (min_le_right ..)
    exact ⟨by linarith [ht.1], by linarith⟩
  have hJpos : J ⊆ Ioc (0 : ℝ) 1 := by
    intro t ht
    have hε' : ε ≤ s / 2 := min_le_left ..
    exact ⟨by linarith [ht.1, hs.1], ht.2.trans (min_le_left ..)⟩
  have hV' : V ∩ e.source ∈ 𝓝 p := inter_mem hV (e.open_source.mem_nhds hp)
  have hNear (t : ℝ) (ht : t ∈ J) (q : P n) (hq : q ∈ V ∩ e.source) : q ∈ C.Near m t := by
    have hqD : q ∈ C.logDomain a := es ▸ hq.2
    have hfinite := hqD.2.2.trans ENNReal.ofReal_lt_top
    have hh := hrect (show (t,q) ∈ I ×ˢ V from ⟨hJI ht, hq.1⟩)
    change 0 < 10 * C.z m t q.2 - C.d q.1 q.2 at hh
    refine ⟨interior_subset hqD.1, hqD.2.1, ?_⟩
    have hn : 0 ≤ 10 * C.z m t q.2 := mul_nonneg (by norm_num) (Real.rpow_nonneg
      (cc_r_pos C m (hJpos ht).1 q.2).le _)
    apply (ENNReal.toReal_le_toReal hfinite.ne ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hn]
    exact (sub_pos.mp hh).le
  have hpV : p ∈ V ∩ e.source := mem_of_mem_nhds hV'
  have hJN : J ∈ 𝓝[Ioc (0 : ℝ) 1] s := by
    apply Metric.mem_nhdsWithin_iff.mpr ⟨ε,hε,?_⟩
    intro t ht
    have ht' := abs_lt.mp (show |t - s| < ε by simpa [Metric.mem_ball, Real.dist_eq] using ht.1)
    exact ⟨by linarith [ht'.1], le_min ht.2.2 (by linarith [ht'.2])⟩
  have hpar := hP m (by omega) C hC p hs (hNear s hsJ p hpV)
    (Filter.mem_of_superset hJN (fun t ht => hNear t ht p hpV))
  have hpts (t : ℝ) (ht : t ∈ J) : ContinuousAt (C.ell m t) p :=
    (hD m (by omega) t (hJpos ht) C hC p (hNear t ht p hpV)).continuousAt
  have hmono : ∀ᶠ q in 𝓝 p, AntitoneOn (fun t => C.ell m t q) J := by
    filter_upwards [hV'] with q hq
    intro t ht u hu htu
    rcases eq_or_lt_of_le htu with rfl | htu
    · exact le_rfl
    · exact (hM m (by omega) t (hJpos ht) C hC (by omega) q (hNear t ht q hq) u htu).le
  have h := continuousWithinAt_of_local_antitone (F := fun q : ℝ × P n => C.ell m q.1 q.2) (p := p) hsJ (hpar.mono hJpos) hpts hmono
  apply h.mono_left (nhdsWithin_le_of_mem ?_)
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  exact Filter.prod_mem_prod hJN univ_mem

end LocalCalderon.Thm21.Geom
