module

public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.PropGermStrict
import Proof.LocalCalderon.CollarD1Elem
import Proof.LocalCalderon.CollarD4Euclid
import Mathlib

/-! # C8 (A): local comparison of the intrinsic metric with the Euclidean one

* `ell_lower`, `ell_upper`: uniform ellipticity of a continuous positive definite field on a
  compact set;
* `curveLen_lower`: a curve in `U` starting in `B(0,r) ⊆ U` has `g`-length at least
  `√a · min (r - ‖γ 0‖) ‖γ 1 - γ 0‖` (exit-time argument);
* `cedist_le_euclid`: `cedist g U x y ≤ C ‖x - y‖` on a small ball (the segment). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set MeasureTheory Filter Metric TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

theorem gIn_smul (g : MetricField n) (x : E n) (c : ℝ) (v : E n) :
    gIn g x (c • v) (c • v) = c ^ 2 * gIn g x v v := by
  unfold gIn
  have h : (fun i => (c • v) i) = c • (fun i => v i) := by funext i; simp
  rw [h, PG.gInner_smul_left, PG.gInner_smul_right]; ring

theorem gIn_zero (g : MetricField n) (x : E n) : gIn g x 0 0 = 0 := by
  unfold gIn
  have h : (fun i => (0 : E n) i) = 0 := by funext i; simp
  rw [h, PG.gInner_zero_left]

theorem ell_lower {U : Set (E n)} {g : MetricField n} (hg : SmoothElliptic U g)
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ a > 0, ∀ x ∈ K, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn g x v v := by
  have hcont : ContinuousOn (fun q : E n × E n => gIn g q.1 q.2 q.2) (K ×ˢ sphere (0 : E n) 1) := by
    unfold gIn gInner
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    have h1 : ContinuousOn (fun q : E n × E n => g q.1 i j) (K ×ˢ sphere (0 : E n) 1) :=
      ((hg.1 i j).continuousOn.mono hKU).comp continuous_fst.continuousOn
        (fun q hq => hq.1)
    have h2 : Continuous fun q : E n × E n => q.2 i := by fun_prop
    have h3 : Continuous fun q : E n × E n => q.2 j := by fun_prop
    exact (h1.mul h2.continuousOn).mul h3.continuousOn
  by_cases hne : (K ×ˢ sphere (0 : E n) 1).Nonempty
  · obtain ⟨q₀, hq₀, hmin⟩ := (hK.prod (isCompact_sphere (0 : E n) 1)).exists_isMinOn hne hcont
    have hpos : 0 < gIn g q₀.1 q₀.2 q₀.2 := by
      have hq2 : q₀.2 ≠ 0 := by
        intro h; have := hq₀.2; simp [h] at this
      have := PG.gInner_pos (g := g) (x := q₀.1) (hg.2 _ (hKU hq₀.1))
        (w := fun i => q₀.2 i) (fun h => hq2 (by ext i; simpa using congrFun h i))
      exact this
    refine ⟨_, hpos, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · subst hv; rw [gIn_zero]; simp
    · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hmem : (x, ‖v‖⁻¹ • v) ∈ K ×ˢ sphere (0 : E n) 1 := ⟨hx, by simpa using hu⟩
      have h1 := hmin hmem
      have h2 : gIn g x v v = ‖v‖ ^ 2 * gIn g x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
        rw [gIn_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne']; simp
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (by positivity) |>.trans_eq' (by ring)
  · refine ⟨1, one_pos, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · subst hv; rw [gIn_zero]; simp
    · exfalso
      apply hne
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
      exact ⟨(x, ‖v‖⁻¹ • v), hx, by simp [norm_smul, hn.ne']⟩

theorem ell_upper {U : Set (E n)} {g : MetricField n} (hg : SmoothElliptic U g)
    {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ v : E n, gIn g x v v ≤ B * ‖v‖ ^ 2 := by
  have hcont : ContinuousOn (fun x : E n => ∑ i, ∑ j, |g x i j|) K := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((hg.1 i j).continuousOn.mono hKU).abs
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, fun x hx v => ?_⟩
  have hM' : ∑ i, ∑ j, |g x i j| ≤ max M 0 := by
    have := hM x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this.trans (le_max_left _ _)
  unfold gIn gInner
  calc ∑ i, ∑ j, g x i j * v i * v j
      ≤ ∑ i, ∑ j, |g x i j| * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hi := PiLp.norm_apply_le v i
        have hj := PiLp.norm_apply_le v j
        rw [Real.norm_eq_abs] at hi hj
        calc g x i j * v i * v j ≤ |g x i j * v i * v j| := le_abs_self _
          _ = |g x i j| * |v i| * |v j| := by rw [abs_mul, abs_mul]
          _ ≤ |g x i j| * ‖v‖ * ‖v‖ := by gcongr
          _ = _ := by ring
    _ = (∑ i, ∑ j, |g x i j|) * ‖v‖ ^ 2 := by
        simp only [Finset.sum_mul]
    _ ≤ _ := by gcongr

/-- Exit-time lower bound for the `g`-length. -/
theorem curveLen_lower {g : MetricField n} {U : Set (E n)}
    (hg : ∀ i k, ContinuousOn (fun x => g x i k) U) {r a : ℝ} (ha : 0 < a)
    (hKU : closedBall (0 : E n) r ⊆ U)
    (hell : ∀ x ∈ closedBall (0 : E n) r, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn g x v v)
    {γ : ℝ → E n} (hγ : ContDiff ℝ 1 γ) (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U)
    (hy : ‖γ 0‖ < r) :
    Real.sqrt a * min (r - ‖γ 0‖) ‖γ 1 - γ 0‖ ≤ curveLen g γ := by
  have hcn : Continuous fun t => ‖γ t‖ := hγ.continuous.norm
  -- the exit time
  obtain ⟨τ, hτI, hτb, hτe⟩ : ∃ τ ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 τ, ‖γ t‖ ≤ r) ∧
      (τ = 1 ∨ ‖γ τ‖ = r) := by
    by_cases hS : {t ∈ Icc (0 : ℝ) 1 | r ≤ ‖γ t‖}.Nonempty
    · have hSc : IsCompact {t ∈ Icc (0 : ℝ) 1 | r ≤ ‖γ t‖} :=
        isCompact_Icc.inter_right (isClosed_le continuous_const hcn)
      obtain ⟨τ, ⟨hτI, hτr⟩, hτmin⟩ := hSc.exists_isLeast hS
      have hIVT := intermediate_value_Icc hτI.1 hcn.continuousOn
      obtain ⟨t', ht', hrt'⟩ := hIVT ⟨hy.le, hτr⟩
      have hτt' : τ ≤ t' := hτmin ⟨⟨ht'.1, ht'.2.trans hτI.2⟩, hrt'.ge⟩
      have ht'τ : t' = τ := le_antisymm ht'.2 hτt'
      have hτr' : ‖γ τ‖ = r := by rw [← ht'τ]; exact hrt'
      refine ⟨τ, hτI, fun t ht => ?_, Or.inr hτr'⟩
      rcases ht.2.eq_or_lt with h | h
      · rw [h, hτr']
      · by_contra hlt
        push Not at hlt
        exact absurd (hτmin ⟨⟨ht.1, ht.2.trans hτI.2⟩, hlt.le⟩) (not_le.2 h)
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, fun t ht => ?_, Or.inl rfl⟩
      by_contra hlt
      push Not at hlt
      exact hS ⟨t, ⟨ht.1, ht.2⟩, hlt.le⟩
  have hτ0 := hτI.1
  have hτ1 := hτI.2
  set f : ℝ → ℝ := fun t => gNorm g (γ t) (deriv γ t) with hf
  have hfI : IntervalIntegrable f volume 0 1 :=
    (Construct.curve_gNorm_continuousOn hg hγ hmem).intervalIntegrable_of_Icc zero_le_one
  have hfI' : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → IntervalIntegrable f volume a b := by
    intro a b ha hb
    refine hfI.mono_set ?_
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hftc : ∫ t in (0 : ℝ)..τ, deriv γ t = γ τ - γ 0 :=
    intervalIntegral.integral_deriv_eq_sub (fun t _ => (hγ.differentiable one_ne_zero) t)
      (hd.intervalIntegrable _ _)
  have hpt : ∀ t ∈ Icc (0 : ℝ) τ, Real.sqrt a * ‖deriv γ t‖ ≤ f t := by
    intro t ht
    have hbt : γ t ∈ closedBall (0 : E n) r := by
      rw [mem_closedBall, dist_zero_right]; exact hτb t ht
    simp only [hf, gNorm]
    have := Real.sqrt_le_sqrt (hell _ hbt (deriv γ t))
    rwa [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)] at this
  have h1 : Real.sqrt a * ‖γ τ - γ 0‖ ≤ ∫ t in (0 : ℝ)..τ, f t := by
    calc Real.sqrt a * ‖γ τ - γ 0‖ = Real.sqrt a * ‖∫ t in (0 : ℝ)..τ, deriv γ t‖ := by rw [hftc]
      _ ≤ Real.sqrt a * ∫ t in (0 : ℝ)..τ, ‖deriv γ t‖ :=
          mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hτ0)
            (Real.sqrt_nonneg _)
      _ = ∫ t in (0 : ℝ)..τ, Real.sqrt a * ‖deriv γ t‖ := by
          rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := intervalIntegral.integral_mono_on hτ0
          ((hd.norm.intervalIntegrable _ _).const_mul _) (hfI' 0 τ ⟨le_rfl, zero_le_one⟩ hτI)
          hpt
  have h2 : ∫ t in (0 : ℝ)..τ, f t ≤ curveLen g γ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hfI' 0 τ ⟨le_rfl, zero_le_one⟩ hτI) (hfI' τ 1 hτI ⟨zero_le_one, le_rfl⟩)
    have : 0 ≤ ∫ t in τ..1, f t :=
      intervalIntegral.integral_nonneg hτ1 fun t _ => Real.sqrt_nonneg _
    show _ ≤ ∫ t in (0 : ℝ)..1, f t
    linarith
  have h3 : min (r - ‖γ 0‖) ‖γ 1 - γ 0‖ ≤ ‖γ τ - γ 0‖ := by
    rcases hτe with h | h
    · subst h; exact min_le_right _ _
    · refine (min_le_left _ _).trans ?_
      have := norm_sub_norm_le (γ τ) (γ 0)
      rw [h] at this; exact this
  calc Real.sqrt a * min (r - ‖γ 0‖) ‖γ 1 - γ 0‖ ≤ Real.sqrt a * ‖γ τ - γ 0‖ :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ ≤ _ := h1.trans h2

/-- Intrinsic distance is bounded by a multiple of the Euclidean one on a small ball. -/
theorem cedist_le_euclid {U : Opens (E n)} {g : MetricField n} (hg : SmoothElliptic (U : Set (E n)) g)
    {r : ℝ} (hr : 0 < r) (hrU : closedBall (0 : E n) r ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball (0 : E n) r, ∀ y ∈ ball (0 : E n) r,
      cedist g U x y ≤ ENNReal.ofReal (C * ‖x - y‖) := by
  obtain ⟨B, hB, hu⟩ := ell_upper hg (isCompact_closedBall (0 : E n) r) hrU
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun x hx y hy => ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ closedBall (0 : E n) r := by
    intro t ht
    have hc := (convex_closedBall (0 : E n) r) (ball_subset_closedBall hx)
      (ball_subset_closedBall hy) (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert hc using 1
    simp only [smul_eq_mul, smul_sub, sub_smul, one_smul]; abel
  have h1 := D4Local.cedist_segment_le g hB
    (fun i j => (hg.1 i j).continuousOn.mono hrU)
    (fun z hz v => hu z hz v) hseg
  have h2 : cedist g U x y ≤ cedist g (closedBall (0 : E n) r) x y :=
    le_iInf₂ fun c hc => iInf₂_le c ⟨hc.1, hc.2.1, hc.2.2.1, fun t ht => hrU (hc.2.2.2 t ht)⟩
  rw [norm_sub_rev] at h1
  exact h2.trans h1

end LocalCalderon.Thm21.Geom.C8
