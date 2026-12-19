module

public import Proof.LocalCalderon.CollarD5Phase
import Proof.LocalCalderon.CollarD1Elem
import Mathlib

/-! Continuity of the rescaled distance in the positive slice parameter. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter MeasureTheory LocalCalderon.Thm21 D1
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem softplus_continuousOn_pos :
    ContinuousOn (fun q : ℝ × ℝ => wS q.1 q.2) (Ioi 0 ×ˢ univ) := by
  unfold wS
  have hzero (q : ℝ × ℝ) (hq : q ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) : q.1 ≠ 0 :=
    (show 0 < q.1 from hq.1).ne'
  have hd : ContinuousOn (fun q : ℝ × ℝ => q.2 / q.1) (Ioi 0 ×ˢ univ) :=
    continuous_snd.continuousOn.div continuous_fst.continuousOn hzero
  have he : ContinuousOn (fun q : ℝ × ℝ => Real.exp (q.2 / q.1)) (Ioi 0 ×ˢ univ) :=
    Real.continuous_exp.continuousOn.comp hd (mapsTo_univ _ _)
  exact continuous_fst.continuousOn.mul
    ((continuousOn_const.add he).log (fun q _ => (show 0 < 1 + Real.exp (q.2 / q.1) by positivity).ne'))

/-- Positive-radius profiles on a bounded interval have uniformly close ratios
when the slice parameter is perturbed. -/
theorem radius_ratio_near (m : ℕ) {s B : ℝ} (hs : 0 < s) (hB : 1 < B) :
    ∀ᶠ t in 𝓝 s, 0 < t ∧ ∀ x ∈ Icc (-2 : ℝ) 2,
      wS s x ^ m ≤ B * wS t x ^ m ∧ wS t x ^ m ≤ B * wS s x ^ m := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  let f := fun q : ℝ × ℝ => wS q.1 q.2 ^ m
  let g := fun q : ℝ × ℝ => wS s q.2 ^ m
  have hf : ContinuousOn f U := softplus_continuousOn_pos.pow m
  have hg : ContinuousOn g U :=
    (softplus_continuousOn_pos.comp
      (continuous_const.prodMk continuous_snd).continuousOn (fun _ _ => ⟨hs, mem_univ _⟩)).pow m
  have ho (u v : ℝ × ℝ → ℝ) (hu : ContinuousOn u U) (hv : ContinuousOn v U) :
      IsOpen {q ∈ U | u q < v q} := by
    have H := (hu.sub hv).isOpen_inter_preimage hU (isOpen_Iio (a := (0 : ℝ)))
    convert H using 1
    ext q
    simp [sub_neg]
  let O := {q ∈ U | g q < B * f q} ∩ {q ∈ U | f q < B * g q}
  have hO : IsOpen O := (ho g _ hg (continuousOn_const.mul hf)).inter (ho f _ hf (continuousOn_const.mul hg))
  have hS : ({s} : Set ℝ) ×ˢ Icc (-2 : ℝ) 2 ⊆ O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have ht' : t = s := ht
    subst t
    have hp : 0 < wS s x ^ m := pow_pos (RadiusAux.wS_pos s x hs) _
    have hh : wS s x ^ m < B * wS s x ^ m := by
      have H := mul_lt_mul_of_pos_right hB hp
      rwa [one_mul] at H
    exact ⟨⟨⟨hs, mem_univ _⟩, hh⟩, ⟨⟨hs, mem_univ _⟩, hh⟩⟩
  obtain ⟨V, J, hV, _, hsV, hJ, hVJ⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := s)) isCompact_Icc hO hS
  filter_upwards [hV.mem_nhds (hsV (mem_singleton s)), lt_mem_nhds hs] with t ht ht0
  refine ⟨ht0, fun x hx => ?_⟩
  have hh := hVJ (show (t, x) ∈ V ×ˢ J from ⟨ht, hJ hx⟩)
  exact ⟨hh.1.2.le, hh.2.2.le⟩

/-- A pointwise ratio comparison gives a length comparison along a curve
whose collar heights lie in the compact interval. -/
theorem curveLen_radius_ratio (C : Collar n) (m : ℕ) {s t B : ℝ} (hs : 0 < s) (ht : 0 < t)
    {c : ℝ → E n} (hc : ContDiff ℝ 1 c) (hmem : ∀ q ∈ Icc (0 : ℝ) 1, c q ∈ C.Ωc)
    (hband : ∀ q ∈ Icc (0 : ℝ) 1, C.t (c q) ∈ Icc (-2) 2)
    (hr : ∀ x ∈ Icc (-2 : ℝ) 2, wS s x ^ m ≤ B * wS t x ^ m) :
    curveLen (C.h m t 0) c ≤ B * curveLen (C.h m s 0) c := by
  have hcont {σ : ℝ} (hσ : 0 < σ) :
      ∀ i j, ContinuousOn (fun x => C.h m σ 0 x i j) C.Ωc := by
    intro i j x hx
    exact ((Idx.h_contDiffAt C m hσ hx i j).continuousAt).continuousWithinAt
  have h1 := Construct.curve_gNorm_continuousOn (hcont ht) hc hmem
  have h2 := (Construct.curve_gNorm_continuousOn (hcont hs) hc hmem).const_mul B
  unfold curveLen
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
    (h1.intervalIntegrable_of_Icc zero_le_one) (h2.intervalIntegrable_of_Icc zero_le_one)
  intro q hq
  rw [gNorm_rescaled_radius C m ht, gNorm_rescaled_radius C m hs]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hsR := cc_r_pos C m hs (c q)
  have htR := cc_r_pos C m ht (c q)
  apply le_of_mul_le_mul_right _ htR
  rw [inv_mul_cancel₀ htR.ne']
  have H := hr (C.t (c q)) (hband q hq)
  rw [← BG.Collar_r_eq C hs, ← BG.Collar_r_eq C ht] at H
  have H' := mul_le_mul_of_nonneg_right H (inv_nonneg.mpr hsR.le)
  rwa [mul_inv_cancel₀ hsR.ne', mul_right_comm] at H'

private theorem distance_le_length (C : Collar n) (m : ℕ) (s : ℝ) {p : P n} {c : ℝ → E n}
    (hc : c ∈ Adm C.Ωc p.2 p.1) : C.ell m s p ≤ curveLen (C.h m s 0) c := by
  have hh : cedist (C.h m s 0) C.Ωc p.2 p.1 ≤ ENNReal.ofReal (curveLen (C.h m s 0) c) :=
    (iInf_le _ c).trans (iInf_le _ hc)
  have hl : 0 ≤ curveLen (C.h m s 0) c :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => Real.sqrt_nonneg _
  have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal hl, D4Local.cedist_comm'] at H
  exact H

/-- If the pair remains short for nearby slice parameters, the distance is
continuous in that parameter. -/
theorem ell_continuousWithinAt_param (K : ℕ → ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ C : Collar n, C.Bounded K → ∀ (p : P n) {s : ℝ},
      s ∈ Ioc (0 : ℝ) 1 → p ∈ C.Near m s →
      (∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] s, p ∈ C.Near m t) →
      ContinuousWithinAt (fun t => C.ell m t p) (Ioc (0 : ℝ) 1) s := by
  obtain ⟨m₀, hmin⟩ := exists_minimizing_adm_near_in_band (n := n) K
  refine ⟨m₀, fun m hm C hC p s hs hp hnear => ?_⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let L := C.ell m s p
  obtain ⟨c, hc, _, hcL, hL, _, hcb⟩ := hmin m hm s hs C hC p hp
  let B := 1 + ε / (L + 1)
  have hB : 1 < B := lt_add_of_pos_right _ (div_pos hε (by positivity))
  have hεL : (B - 1) * L < ε := by
    have hL0 : 0 < L := hL
    dsimp only [B]
    rw [add_sub_cancel_left, div_mul_eq_mul_div]
    rw [div_lt_iff₀ (by positivity : 0 < L + 1)]
    linarith only [hε, show ε * (L + 1) = ε * L + ε by ring]
  have hr := (radius_ratio_near m hs.1 hB).filter_mono (nhdsWithin_le_nhds (s := Ioc (0 : ℝ) 1))
  filter_upwards [hr, hnear, self_mem_nhdsWithin] with t ht hpt htm
  obtain ⟨d, hd, _, hdL, hLt, _, hdb⟩ := hmin m hm t htm C hC p hpt
  have hupper := (distance_le_length C m t hc).trans (curveLen_radius_ratio C m hs.1 ht.1
    hc.1 hc.2.2.2 hcb (fun x hx => (ht.2 x hx).1))
  have hlower := (distance_le_length C m s hd).trans (curveLen_radius_ratio C m ht.1 hs.1
    hd.1 hd.2.2.2 hdb (fun x hx => (ht.2 x hx).2))
  rw [hcL] at hupper
  rw [hdL] at hlower
  change C.ell m t p ≤ B * L at hupper
  change L ≤ B * C.ell m t p at hlower
  rw [Real.dist_eq, abs_lt]
  have hBl : 0 < B := zero_lt_one.trans hB
  have hh : L - C.ell m t p ≤ (B - 1) * L := by
    by_cases h : C.ell m t p ≤ L
    · nlinarith only [hlower, mul_nonneg (sub_nonneg.mpr hB.le) (sub_nonneg.mpr h)]
    · exact (sub_nonpos.mpr (le_of_not_ge h)).trans (mul_nonneg (sub_nonneg.mpr hB.le) hL.le)
  exact ⟨by linarith only [hh, hεL], by nlinarith only [hupper,hεL]⟩

end LocalCalderon.Thm21.Geom
