module
public import Proof.LocalCalderon.ENodeGlue
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

namespace Collar
variable (C : Collar n)

theorem enode_speed_continuousOn {X : Type*} [TopologicalSpace X] {U : Set X}
    {a b : X → E n} (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (hΩ : MapsTo a U C.Ω) : ContinuousOn (fun p => gNorm C.g (a p) (b p)) U := by
  have hev (i : Fin n) : Continuous fun x : E n => x i :=
    PiLp.continuous_apply _ _ i
  have hg (i j : Fin n) : ContinuousOn (fun p => C.g (a p) i j) U := by
    simp only [Collar.g, Collar.gam, Matrix.smul_apply, smul_eq_mul]
    exact (Real.continuous_exp.continuousOn.comp
      (((continuousOn_const.mul ((hev _).continuousOn.comp ha (mapsTo_univ _ _))).const_mul
        (-2 : ℝ))) (mapsTo_univ _ _)).mul
      ((C.gm_smooth 0 i j).continuousOn.comp ha hΩ)
  unfold gNorm gIn gInner
  exact Real.continuous_sqrt.continuousOn.comp
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hg i j).mul ((hev i).continuousOn.comp hb (mapsTo_univ _ _))).mul
        ((hev j).continuousOn.comp hb (mapsTo_univ _ _))) (mapsTo_univ _ _)

/-- Strict sublevels of the intrinsic distance are open, by perturbing the endpoints
of a single admissible curve with length below the threshold. -/
theorem enode_ed_isOpen_lt (r : ℝ≥0∞) : IsOpen {p : P n | C.ed p.1 p.2 < r} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change (⨅ c ∈ Adm C.Ω p.1 p.2, ENNReal.ofReal (curveLen C.g c)) < r at hp
  obtain ⟨c, hc⟩ := iInf_lt_iff.mp hp
  obtain ⟨hAdm, hlen⟩ := iInf_lt_iff.mp hc
  obtain ⟨hcd, hc0, hc1, hcΩ⟩ := hAdm
  obtain ⟨b, -, hb, hbr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlen
  let δ := b - curveLen C.g c
  have hδ : δ > 0 := sub_pos.mpr (lt_of_not_ge fun h =>
    (not_le_of_gt hb) (ENNReal.ofReal_le_ofReal h))
  let a (q : P n) (t : ℝ) := c t + (1 - t) • (q.1 - p.1) + t • (q.2 - p.2)
  let v (q : P n) (t : ℝ) := deriv c t - (q.1 - p.1) + (q.2 - p.2)
  have ha : Continuous (fun w : P n × ℝ => a w.1 w.2) := by
    dsimp [a]
    have := hcd.continuous
    fun_prop
  have hd : Continuous (deriv c) := hcd.continuous_deriv le_rfl
  have hv : Continuous (fun w : P n × ℝ => v w.1 w.2) := by
    dsimp [v]
    fun_prop
  have hav (q : P n) (t : ℝ) : deriv (a q) t = v q t := by
    have h₁ := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (q.1 - p.1))
    have h₂ := (hasDerivAt_id t).smul_const (q.2 - p.2)
    have hc' := (hcd.differentiable (by simp) t).hasDerivAt
    have h := ((hc'.add h₁).add h₂).deriv
    change deriv (a q) t = _ at h
    rw [h]
    simp [v]
    abel
  let U := (fun w : P n × ℝ => a w.1 w.2) ⁻¹' (C.Ω : Set (E n))
  have hU : IsOpen U := C.Ω.isOpen.preimage ha
  let F (w : P n × ℝ) := gNorm C.g (a w.1 w.2) (v w.1 w.2)
  have hF : ContinuousOn F U := C.enode_speed_continuousOn ha.continuousOn hv.continuousOn
    (fun _ h => h)
  have hpU : ∀ t ∈ Icc (0 : ℝ) 1, (p, t) ∈ U := by
    intro t ht
    simpa [U, a] using hcΩ t ht
  let V := {w ∈ U | F w < F (p, w.2) + δ}
  have hV : IsOpen (V ∩ ((fun w : P n × ℝ => (p, w.2)) ⁻¹' U)) := by
    have hg : Continuous (fun w : P n × ℝ => (p, w.2)) := by fun_prop
    have hO : IsOpen (U ∩ (fun w : P n × ℝ => (p, w.2)) ⁻¹' U) := hU.inter (hU.preimage hg)
    rw [show V ∩ (fun w : P n × ℝ => (p, w.2)) ⁻¹' U =
        {w ∈ U ∩ (fun w : P n × ℝ => (p, w.2)) ⁻¹' U | F w < F (p, w.2) + δ} by ext w; simp only [V, mem_inter_iff, mem_ofPred_eq, mem_preimage]; tauto]
    have hDiff := (hF.mono (inter_subset_left :
      U ∩ (fun w : P n × ℝ => (p, w.2)) ⁻¹' U ⊆ U)).sub
      ((hF.comp (hg.continuousOn (s := U ∩ (fun w : P n × ℝ => (p, w.2)) ⁻¹' U))
        (fun _ h => h.2)).add (continuousOn_const (c := δ)))
    convert hDiff.isOpen_inter_preimage hO (isOpen_Iio (a := (0 : ℝ))) using 1
    ext w
    simp [sub_neg]
  obtain ⟨N, J, hN, -, hpN, hJ, hNJ⟩ := generalized_tube_lemma
    (isCompact_singleton (x := p)) isCompact_Icc hV (by
      rintro ⟨q, t⟩ ⟨hq, ht⟩
      have hqp : q = p := hq
      subst q
      exact ⟨⟨hpU t ht, lt_add_of_pos_right _ hδ⟩, hpU t ht⟩)
  refine Filter.mem_of_superset (hN.mem_nhds (hpN (mem_singleton p))) ?_
  intro q hq
  have hqU : ∀ t ∈ Icc (0 : ℝ) 1, (q, t) ∈ U := fun t ht => (hNJ ⟨hq, hJ ht⟩).1.1
  have hadm : a q ∈ Adm C.Ω q.1 q.2 := by
    refine ⟨?_, ?_, ?_, hqU⟩
    · dsimp [a]; fun_prop
    · simp [a, hc0]
    · simp [a, hc1]
  have hInt (q' : P n) (hq' : ∀ t ∈ Icc (0 : ℝ) 1, (q', t) ∈ U) :
      ContinuousOn (fun t => F (q', t)) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn hq'
  have hle : (∫ t in (0 : ℝ)..1, F (q, t)) ≤ ∫ t in (0 : ℝ)..1, F (p, t) + δ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hInt q hqU).intervalIntegrable_of_Icc zero_le_one)
      (((hInt p hpU).add continuousOn_const).intervalIntegrable_of_Icc zero_le_one) ?_
    intro t ht
    exact (hNJ ⟨hq, hJ ht⟩).1.2.le
  have heq (q' : P n) : curveLen C.g (a q') = ∫ t in (0 : ℝ)..1, F (q', t) := by
    simp only [curveLen, F, hav]
  have hap : a p = c := by funext t; simp [a]
  rw [intervalIntegral.integral_add ((hInt p hpU).intervalIntegrable_of_Icc zero_le_one)
    (intervalIntegrable_const), ← heq, ← heq, hap] at hle
  have hbound : curveLen C.g (a q) ≤ b := by simpa [δ] using hle
  change C.ed q.1 q.2 < r
  exact lt_of_le_of_lt
    ((iInf_le_of_le (a q) (iInf_le _ hadm)).trans (ENNReal.ofReal_le_ofReal hbound)) hbr

/-- Intrinsic distance is Borel measurable on the ambient product. -/
theorem enode_ed_measurable : Measurable (fun p : P n => C.ed p.1 p.2) :=
  measurable_of_Iio fun r => (C.enode_ed_isOpen_lt r).measurableSet

theorem enode_r_continuousOn (m : ℕ) (s : ℝ) : ContinuousOn (C.r m s) C.Y := by
  have hrS : Continuous (rS m s) := by
    by_cases hs : s = 0
    · subst s
      have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
      have he : rS m 0 = fun t : ℝ => max t 0 ^ m := by funext t; simp [rS]
      rw [he]
      exact (continuous_pow m).comp hmax
    · have hlog : Continuous (fun t : ℝ => Real.log (1 + Real.exp (t / s))) :=
        (show Continuous (fun t : ℝ => 1 + Real.exp (t / s)) by fun_prop).log
          (fun t => by positivity)
      have he : rS m s = fun t : ℝ => (s * Real.log (1 + Real.exp (t / s))) ^ m := by
        funext t; simp [rS, hs, wS]
      rw [he]
      exact (continuous_pow m).comp (hlog.const_mul s)
  exact hrS.continuousOn.comp C.t_continuousOn (mapsTo_univ _ _)

/-- Glue (mid-tier): the intermediate region is measurable. -/
theorem midP_measurableSet (m : ℕ) (s : ℝ) : MeasurableSet (C.midP m s) := by
  let Y := {p : P n | p.2 ∈ C.Y}
  have hY : MeasurableSet Y := C.Y_compact.isClosed.measurableSet.preimage measurable_snd
  have hz : ContinuousOn (C.z m s) C.Y :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 18)).continuousOn.comp (C.enode_r_continuousOn m s)
      (mapsTo_univ _ _)
  have hz' : ContinuousOn (fun p : P n => C.z m s p.2) Y :=
    hz.comp continuous_snd.continuousOn (fun _ h => h)
  have h₁ : Measurable (fun p : Y => ENNReal.ofReal (C.z m s p.1.2 / 2)) :=
    (ENNReal.continuous_ofReal.continuousOn.comp (hz'.div_const 2) (mapsTo_univ _ _)).domRestrict.measurable
  have h₂ : Measurable (fun p : Y => ENNReal.ofReal (3 * C.z m s p.1.2)) :=
    (ENNReal.continuous_ofReal.continuousOn.comp (hz'.const_mul 3) (mapsTo_univ _ _)).domRestrict.measurable
  have he : Measurable (fun p : Y => C.ed p.1.1 p.1.2) :=
    C.enode_ed_measurable.comp measurable_subtypeVal
  have him := (MeasurableEmbedding.subtypeVal hY).measurableSet_image.mpr
    ((measurableSet_lt h₁ he).inter (measurableSet_lt he h₂))
  convert him using 1
  ext p
  constructor
  · exact fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩
  · rintro ⟨⟨q, hq⟩, h, rfl⟩
    exact ⟨hq, h⟩

end Collar
end LocalCalderon.Thm21.Geom
