module

public import Proof.LocalCalderon.ENodeC8KnownSide
import Proof.LocalCalderon.PropGerm
import Proof.LocalCalderon.PropGermChart
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

/-- A common downward direction for both endpoint heights on a small chart. -/
theorem downward_direction (I : Interface n) :
    ∃ v : E n, ‖v‖ ≤ 1 ∧ ∃ r > 0,
      ∀ x : E n, ‖x‖ < r → fderiv ℝ I.ρ x v < 0 := by
  obtain ⟨w, hw⟩ := PG.exists_dir I.regular
  let v := (-(max 1 ‖w‖)⁻¹) • w
  have hM : 0 < max 1 ‖w‖ := zero_lt_one.trans_le (le_max_left ..)
  have hv : ‖v‖ ≤ 1 := by
    have he := mul_le_mul_of_nonneg_left (le_max_right 1 ‖w‖) (inv_nonneg.mpr hM.le)
    simpa [v, norm_smul, abs_of_nonneg hM.le, hM.ne'] using he
  have hval : fderiv ℝ I.ρ 0 v < 0 := by
    rw [show v = (-(max 1 ‖w‖)⁻¹) • w from rfl, map_smul, hw, smul_eq_mul, mul_one]
    exact neg_lt_zero.mpr (inv_pos.mpr hM)
  have hc := (I.smooth.continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : E n => v))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually_lt continuousAt_const hval)
  exact ⟨v, hv, r, hr, fun x hx => hball (by simpa [mem_ball, dist_zero_right] using hx)⟩

theorem branch_downward_deriv (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (p : P n) (v : E n) (s : P n → E n) {f : P n → ℝ}
    (hs : ∀ t : ℝ, s (p + t • (v,v)) = s p + t • v)
    (hf : ContDiff ℝ ∞ f)
    (heq : f =ᶠ[𝓝 p] (fun q => c * nrm G (q.1 - q.2) - I.ρ (s q))) :
    fderiv ℝ (-f) p (v,v) = fderiv ℝ I.ρ (s p) v := by
  have hl : ∀ (z : P n) (w : P n),
    HasDerivAt (fun t : ℝ => z + t • w) w 0 := fun z w => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hR : HasDerivAt (fun t : ℝ => I.ρ (s p + t • v))
      (fderiv ℝ I.ρ (s p) v) 0 := by
    have ht : HasDerivAt (fun t : ℝ => s p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (s p)
    exact (I.smooth.differentiable (by simp) (s p)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have hL : HasDerivAt (fun t : ℝ => (-f) (p + t • (v,v)))
      (fderiv ℝ (-f) p (v,v)) 0 :=
    (hf.neg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl p (v,v)) (by simp)
  have hline : Tendsto (fun t : ℝ => p + t • (v,v)) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => p + t • (v,v)) := by fun_prop
    simpa using hc.tendsto (0 : ℝ)
  have hlineEq : (fun t : ℝ => (-f) (p + t • (v,v))) =ᶠ[𝓝 0]
      (fun t : ℝ => I.ρ (s p + t • v) - c * nrm G (p.1 - p.2)) := by
    filter_upwards [heq.comp_tendsto hline] with t ht
    have hsep : (p + t • (v,v)).1 - (p + t • (v,v)).2 = p.1 - p.2 := by
      change p.1 + t • v - (p.2 + t • v) = _
      abel
    simp only [Pi.neg_apply, Function.comp_apply] at ht ⊢
    rw [ht, hsep, hs]
    ring
  exact hL.deriv.symm.trans (hlineEq.deriv_eq.trans (hR.sub_const _).deriv)


/-- Pointwise continuation at positive levels of the normalized lower endpoint height.
The result includes agreement with both parts of the known side at a tie. -/
theorem positive_level_srcProp (I : Interface n) {L₁ L₂ : Op n}
    (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁)
    (hg₂ : SmoothElliptic I.U g₂) (heq : g₁ 0 = g₂ 0)
    (κ₁ κ₂ : E n → ℂ) (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹)
    {src : P n → ℂ} (hs : L2LocOn (UU I.U) src)
    (hsA : ∀ φ, TestOn (UU I.U) φ → ∫ p, src p * inX L₁.appT φ p = 0)
    {δ A : ℝ} (hδ : 0 < δ) (hδA : δ ≤ A) :
    ∃ r > 0, ∀ (c : ℝ) (p : P n), δ ≤ c → c ≤ A →
      ‖p.1‖ < r → ‖p.2‖ < r → p ∈ UU I.U →
      min (I.ρ p.1) (I.ρ p.2) = c * nrm (g₁ 0) (p.1 - p.2) →
      SrcProp L₁ L₂ src p {q | min (I.ρ q.1) (I.ρ q.2) < c * nrm (g₁ 0) (q.1 - q.2)} := by
  obtain ⟨rx, hrx, hx⟩ := mixedTest_level_x I hg₁ hg₂ heq hδ hδA
  obtain ⟨ry, hry, hy⟩ := mixedTest_level I hg₁ hg₂ heq hδ hδA
  obtain ⟨v, hv, rv, hrv, hdown⟩ := downward_direction I
  refine ⟨min rv (min rx ry), lt_min hrv (lt_min hrx hry), ?_⟩
  intro c p hc hA hpx hpy hp hlevel
  have hxd := hdown p.1 (hpx.trans_le (min_le_left ..))
  have hyd := hdown p.2 (hpy.trans_le (min_le_left ..))
  have hxp : ‖p.1‖ < rx := hpx.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hyp : ‖p.2‖ < rx := hpy.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hxq : ‖p.1‖ < ry := hpx.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hyq : ‖p.2‖ < ry := hpy.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hpne : p.1 ≠ p.2 := hp.2
  obtain ⟨f, hf, hef⟩ := branch_smooth_germ I (hg₁.2 0 I.zero_mem) c hpne Prod.fst contDiff_fst
  obtain ⟨g, hg, heg⟩ := branch_smooth_germ I (hg₁.2 0 I.zero_mem) c hpne Prod.snd contDiff_snd
  have hv' : ‖(v,v)‖ ≤ 1 := by simpa using hv
  have hfd := branch_downward_deriv I (g₁ 0) c p v Prod.fst (fun _ => rfl) hf hef
  have hgd := branch_downward_deriv I (g₁ 0) c p v Prod.snd (fun _ => rfl) hg heg
  have hff : fderiv ℝ (-f) p (v,v) < 0 := hfd.trans_lt hxd
  have hgg : fderiv ℝ (-g) p (v,v) < 0 := hgd.trans_lt hyd
  have hset : ∀ᶠ q in 𝓝 p, q ∈ ({q | (-f) q < 0} ∪ {q | (-g) q < 0}) ↔
      q ∈ {q | min (I.ρ q.1) (I.ρ q.2) < c * nrm (g₁ 0) (q.1 - q.2)} := by
    filter_upwards [hef, heg] with q hfq hgq
    simp [hfq, hgq, sub_pos, min_lt_iff]
  apply srcProp_eventuallyEq hset
  have hknown {u : P n → ℝ} (hu : ContDiff ℝ ∞ u) (hu0 : u p = 0)
      (htest : MixedTest g₁ g₂ u p) : SrcProp L₁ L₂ src p {q | (-u) q < 0} := by
    have he : {q | (-u) q < 0} = {q | 0 < u q} := by
      ext q
      simp
    rw [he]
    exact srcProp_of_jointProp h₁ h₂ hs hsA hp
      (prop_germ h₁ h₂ g₁ g₂ hg₁ hg₂ κ₁ κ₂ hpr₁ hpr₂ u hu p hp.1 hu0 htest)
  rcases le_total (I.ρ p.1) (I.ρ p.2) with hlow | hlow
  · rw [min_eq_left hlow] at hlevel
    have hf0 : f p = 0 := (hef.self_of_nhds).trans (sub_eq_zero.mpr hlevel.symm)
    have hg0 : 0 ≤ (-g) p := by
      simp only [Pi.neg_apply, heg.self_of_nhds, neg_nonneg, sub_nonpos]
      exact hlevel.symm.le.trans hlow
    exact srcProp_union_sublevels h₁ h₂ hp hv' hf.neg hg.neg (by simp [hf0]) hg0 hff hgg
      (hknown hf hf0 (hx c f p hc hA hf hxp hyp hpne hlow hef))
  · rw [min_eq_right hlow] at hlevel
    have hg0 : g p = 0 := (heg.self_of_nhds).trans (sub_eq_zero.mpr hlevel.symm)
    have hf0 : 0 ≤ (-f) p := by
      simp only [Pi.neg_apply, hef.self_of_nhds, neg_nonneg, sub_nonpos]
      exact hlevel.symm.le.trans hlow
    rw [union_comm]
    exact srcProp_union_sublevels h₁ h₂ hp hv' hg.neg hf.neg (by simp [hg0]) hf0 hgg hff
      (hknown hg hg0 (hy c g p hc hA hg hxq hyq hpne hlow heg))

end LocalCalderon.Thm21.Geom.C8
