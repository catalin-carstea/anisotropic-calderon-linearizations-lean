module
public import Proof.LocalCalderon.ENodeGlueDistance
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

theorem enode_gNorm_smul (g : MetricField n) (x v : E n) (a : ℝ) :
    gNorm g x (a • v) = |a| * gNorm g x v := by
  have h : gIn g x (a • v) (a • v) = (a * a) * gIn g x v v := by
    simp only [gIn, gInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    ring
  rw [gNorm, gNorm, h, Real.sqrt_mul (mul_self_nonneg a), Real.sqrt_mul_self_eq_abs]

private theorem enode_reverse_le (x y : E n) : C.ed y x ≤ C.ed x y := by
  refine le_iInf₂ fun c hc => ?_
  obtain ⟨hcd, h0, h1, hΩ⟩ := hc
  let d := fun t : ℝ => c (1 - t)
  have hd : d ∈ Adm C.Ω y x :=
    ⟨hcd.comp (contDiff_const.sub contDiff_id), by simp [d, h1], by simp [d, h0],
      fun t ht => hΩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  have hder (t : ℝ) : deriv d t = (-1 : ℝ) • deriv c (1 - t) := by
    have := ((hcd.differentiable one_ne_zero (1 - t)).hasDerivAt.scomp t
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).deriv
    simpa [d, Function.comp_def] using this
  have hlen : curveLen C.g d = curveLen C.g c := by
    unfold curveLen
    simp only [hder, enode_gNorm_smul, abs_neg, abs_one, one_mul, d]
    convert (intervalIntegral.integral_comp_sub_left
      (f := fun t => gNorm C.g (c t) (deriv c t)) (a := 0) (b := 1) 1) using 1; norm_num
  exact (iInf₂_le d hd).trans (by rw [hlen])

/-- Reversing an admissible curve preserves the intrinsic distance. -/
theorem enode_ed_symm (x y : E n) : C.ed x y = C.ed y x :=
  le_antisymm (C.enode_reverse_le y x) (C.enode_reverse_le x y)

private theorem enode_len_nonneg (c : ℝ → E n) : 0 ≤ curveLen C.g c :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)

private theorem enode_speed {c : ℝ → E n} (hc : ContDiff ℝ 1 c) :
    ContinuousOn (fun t => gNorm C.g (c t) (deriv c t)) (c ⁻¹' C.Ω) :=
  C.enode_speed_continuousOn hc.continuous.continuousOn
    (hc.continuous_deriv le_rfl).continuousOn (fun _ h => h)

private theorem enode_reparam {c : ℝ → E n} (hc : ContDiff ℝ 1 c)
    (hΩ : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ C.Ω)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hmon : Monotone f)
    {a b : ℝ} (hab : a ≤ b) (h0 : f a = 0) (h1 : f b = 1) :
    (∫ t in a..b, gNorm C.g (c (f t)) (deriv (c ∘ f) t)) = curveLen C.g c := by
  have hder (t : ℝ) : deriv (c ∘ f) t = deriv f t • deriv c (f t) :=
    ((hc.differentiable one_ne_zero (f t)).hasDerivAt.scomp t
      (hf.differentiable one_ne_zero t).hasDerivAt).deriv
  simp only [hder, enode_gNorm_smul, abs_of_nonneg hmon.deriv_nonneg, mul_comm (deriv f _)]
  unfold curveLen
  rw [← h0, ← h1] at hΩ ⊢
  exact intervalIntegral.integral_comp_mul_deriv' (g := fun t => gNorm C.g (c t) (deriv c t))
    (fun t _ => (hf.differentiable one_ne_zero t).hasDerivAt)
    (hf.continuous_deriv le_rfl).continuousOn
    ((C.enode_speed hc).mono (by
      rw [uIcc_of_le hab]
      rintro _ ⟨t, ht, rfl⟩
      exact hΩ _ ⟨hmon ht.1, hmon ht.2⟩))

/-- Admissible curves concatenate after smooth monotone reparametrization. -/
theorem enode_ed_triangle (x y z : E n) : C.ed x z ≤ C.ed x y + C.ed y z := by
  unfold ed cedist
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun d hd => le_iInf₂ fun c hc => ?_
  obtain ⟨hcD, hc0, hc1, hcΩ⟩ := hc
  obtain ⟨hdD, hd0, hd1, hdΩ⟩ := hd
  let f (t : ℝ) := Real.smoothTransition (2 * t)
  let g (t : ℝ) := Real.smoothTransition (2 * t - 1)
  let e (t : ℝ) := c (f t) + d (g t) - y
  have hfD : ContDiff ℝ 1 f := Real.smoothTransition.contDiff.comp (by dsimp [f]; fun_prop)
  have hgD : ContDiff ℝ 1 g := Real.smoothTransition.contDiff.comp (by dsimp [g]; fun_prop)
  have hfM : Monotone f := Real.smoothTransition.monotone.comp fun a b h => by linarith
  have hgM : Monotone g := Real.smoothTransition.monotone.comp fun a b h => by linarith
  have hf0 : f 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hf1 : f (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have hg0 : g (1 / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hg1 : g 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have heL (t : ℝ) (ht : t ≤ 1 / 2) : e t = c (f t) := by
    have hg : g t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [e, hg, hd0]
  have heR (t : ℝ) (ht : 1 / 2 ≤ t) : e t = d (g t) := by
    have hf : f t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [e, hf, hc1]
  have heD : ContDiff ℝ 1 e := ((hcD.comp hfD).add (hdD.comp hgD)).sub contDiff_const
  have heΩ (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : e t ∈ C.Ω := by
    by_cases ht : t ≤ 1 / 2
    · rw [heL t ht]
      exact hcΩ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [heR t (le_of_not_ge ht)]
      exact hdΩ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have he : e ∈ Adm C.Ω x z := ⟨heD, by rw [heL _ (by norm_num), hf0, hc0],
    by rw [heR _ (by norm_num), hg1, hd1], heΩ⟩
  have hS := (C.enode_speed heD).mono heΩ
  have hlen : curveLen C.g e = curveLen C.g c + curveLen C.g d := by
    unfold curveLen at ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hS.mono (Icc_subset_Icc_right (by norm_num : (1 / 2 : ℝ) ≤ 1))).intervalIntegrable_of_Icc
        (by norm_num))
      ((hS.mono (Icc_subset_Icc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))).intervalIntegrable_of_Icc
        (by norm_num))]
    change (∫ t in (0 : ℝ)..1 / 2, gNorm C.g (e t) (deriv e t)) +
      (∫ t in (1 / 2 : ℝ)..1, gNorm C.g (e t) (deriv e t)) = _
    congr 1
    · change _ = curveLen C.g c
      rw [← C.enode_reparam hcD hcΩ hfD hfM (by norm_num) hf0 hf1]
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      have hloc : e =ᶠ[𝓝 t] c ∘ f :=
        (gt_mem_nhds ht.2).mono fun u hu => heL u hu.le
      dsimp only
      rw [hloc.self_of_nhds, hloc.deriv_eq]
      rfl
    · change _ = curveLen C.g d
      rw [← C.enode_reparam hdD hdΩ hgD hgM (by norm_num) hg0 hg1]
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      have hloc : e =ᶠ[𝓝 t] d ∘ g :=
        (lt_mem_nhds ht.1).mono fun u hu => heR u hu.le
      dsimp only
      rw [hloc.self_of_nhds, hloc.deriv_eq]
      rfl
  exact (iInf₂_le e he).trans (by
    rw [hlen, ENNReal.ofReal_add (C.enode_len_nonneg c) (C.enode_len_nonneg d), add_comm])

theorem enode_ed_self {x : E n} (hx : x ∈ C.Ω) : C.ed x x = 0 := by
  refine le_antisymm ((iInf₂_le (fun _ : ℝ => x) ⟨contDiff_const, rfl, rfl, fun _ _ => hx⟩).trans ?_)
    bot_le
  simp [curveLen, gNorm, gIn, gInner]

/-- The intrinsic distance is jointly continuous at pairs of points in the chart. -/
theorem enode_ed_continuousAt {p : P n} (hx : p.1 ∈ C.Ω) (hy : p.2 ∈ C.Ω) :
    ContinuousAt (fun q : P n => C.ed q.1 q.2) p := by
  have hnear (x : E n) (hx : x ∈ C.Ω) {ε : ℝ≥0∞} (hε : 0 < ε) :
      ∀ᶠ u in 𝓝 x, C.ed x u < ε := by
    have ho := (C.enode_ed_isOpen_lt ε).preimage (continuous_const.prodMk continuous_id :
      Continuous (fun u : E n => (x, u)))
    exact ho.mem_nhds (show C.ed x x < ε by rw [C.enode_ed_self hx]; exact hε)
  apply tendsto_order.2
  constructor
  · intro r hr
    obtain ⟨ε, hε, hsmall⟩ : ∃ ε : ℝ≥0∞, 0 < ε ∧ (ε + r + ε) < C.ed p.1 p.2 := by
      have h : ContinuousAt (fun ε : ℝ≥0∞ => ε + r + ε) (0 : ℝ≥0∞) := by fun_prop
      have he : ∀ᶠ ε : ℝ≥0∞ in 𝓝 0, ε + r + ε < C.ed p.1 p.2 :=
        h.eventually (by simpa using gt_mem_nhds hr)
      have hI : (Ioi (0 : ℝ≥0∞)).Nonempty := ⟨1, by simp⟩
      have hzero : (0 : ℝ≥0∞) ∈ closure (Ioi 0) := by
        rw [closure_Ioi' hI]
        exact self_mem_Ici
      obtain ⟨ε, hε', hsmall⟩ := ((mem_closure_iff_frequently.1 hzero).and_eventually he).exists
      exact ⟨ε, hε', hsmall⟩
    filter_upwards [continuous_fst.continuousAt.eventually (hnear p.1 hx hε),
      continuous_snd.continuousAt.eventually (hnear p.2 hy hε)] with q hq1 hq2
    by_contra! hn
    have h := (C.enode_ed_triangle p.1 q.2 p.2).trans
      (add_le_add (C.enode_ed_triangle p.1 q.1 q.2) le_rfl)
    rw [C.enode_ed_symm q.2 p.2] at h
    exact (not_le_of_gt hsmall) (h.trans (add_le_add (add_le_add hq1.le hn) hq2.le))
  · exact fun r hr => (C.enode_ed_isOpen_lt r).mem_nhds hr

end Collar
end LocalCalderon.Thm21.Geom
