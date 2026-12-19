module

public import Proof.LocalCalderon.ENodeC8Ell
import Mathlib

/-! # C8 (A): the cone `coneSet` lies in a Euclidean cone

* `frontier_W_subset`: `frontier W ∩ U ⊆ {ρ = 0}`; `zero_mem_frontier_W`: `0 ∈ frontier W`.
* `sdist_lower`: on a small ball, `sdist g U W y ≥ c₀ ρ(y)` for `y ∉ W` (`c₀ > 0`).
* `coneSet_subset_euclid`: `coneSet U W g UA A ⊆ {ρ(y) < A' ‖x - y‖}` for `UA` in a small ball. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set MeasureTheory Filter Metric TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}

theorem W_isOpen (I : Interface n) : IsOpen I.W :=
  I.U.isOpen.inter (isOpen_lt I.smooth.continuous continuous_const)

theorem frontier_W_subset (I : Interface n) : frontier I.W ∩ (I.U : Set (E n)) ⊆ {z | I.ρ z = 0} := by
  rintro z ⟨hz, hzU⟩
  have hcl : closure I.W ⊆ {x | I.ρ x ≤ 0} :=
    closure_minimal (fun x hx => le_of_lt hx.2) (isClosed_le I.smooth.continuous continuous_const)
  have h1 : I.ρ z ≤ 0 := hcl hz.1
  by_contra h
  have h2 : I.ρ z < 0 := lt_of_le_of_ne h1 h
  exact hz.2 ((W_isOpen I).subset_interior_iff.2 le_rfl ⟨hzU, h2⟩)

theorem zero_mem_frontier_W (I : Interface n) : (0 : E n) ∈ frontier I.W := by
  refine ⟨?_, fun h0 => ?_⟩
  · -- a direction in which `ρ` decreases
    have hne : fderiv ℝ I.ρ 0 ≠ 0 := I.regular
    obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ I.ρ 0 w ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hne (ContinuousLinearMap.ext hcon)
    set v : E n := if fderiv ℝ I.ρ 0 w < 0 then w else -w with hv
    have hvneg : fderiv ℝ I.ρ 0 v < 0 := by
      by_cases hc : fderiv ℝ I.ρ 0 w < 0
      · simp [hv, hc]
      · simp only [hv, hc, if_false, map_neg]
        have : 0 < fderiv ℝ I.ρ 0 w := lt_of_le_of_ne (not_lt.1 hc) (Ne.symm hw)
        linarith
    have hder : HasDerivAt (fun t : ℝ => I.ρ (t • v)) (fderiv ℝ I.ρ 0 v) 0 := by
      have h1 : HasFDerivAt I.ρ (fderiv ℝ I.ρ 0) ((0 : ℝ) • v) := by
        rw [zero_smul]
        exact (I.smooth.differentiable (by simp) 0).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact (h1.comp_hasDerivAt (0 : ℝ) h2).congr_deriv (by simp)
    have hslope := hasDerivAt_iff_tendsto_slope.1 hder
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun t : ℝ => I.ρ (t • v)) 0 t < 0 :=
      (hslope.mono_left (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))).eventually
        (gt_mem_nhds hvneg)
    have hUe : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ (I.U : Set (E n)) := by
      have : Tendsto (fun t : ℝ => t • v) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E n)) := by
        have : Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • v)) :=
          (continuous_id.smul continuous_const).tendsto 0
        rw [zero_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact this.eventually (I.U.isOpen.mem_nhds I.zero_mem)
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ I.W := by
      filter_upwards [hev, hUe, hpos] with t ht htU htp
      refine ⟨htU, ?_⟩
      rw [slope_def_field, sub_zero, zero_smul, I.at_zero, sub_zero] at ht
      by_contra hge
      push Not at hge
      have : 0 ≤ I.ρ (t • v) / t := div_nonneg hge htp.le
      linarith
    have htend : Tendsto (fun t : ℝ => t • v) (𝓝[>] (0 : ℝ)) (𝓝 (0 : E n)) := by
      have : Tendsto (fun t : ℝ => t • v) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • v)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto htend hmem
  · have h1 : (0 : E n) ∈ I.W := interior_subset h0
    have h2 : I.ρ 0 < 0 := h1.2
    rw [I.at_zero] at h2
    exact lt_irrefl _ h2

/-- Lower bound for the signed distance. -/
theorem sdist_lower (I : Interface n) {g : MetricField n} (hg : SmoothElliptic (I.U : Set (E n)) g) :
    ∃ r > 0, ∃ c₀ > 0, closedBall (0 : E n) r ⊆ I.U ∧ ∀ y ∈ ball (0 : E n) r, y ∉ I.W →
      c₀ * I.ρ y ≤ sdist g I.U I.W y := by
  obtain ⟨K, t, ht, hK⟩ := (show ContDiffAt ℝ 1 I.ρ 0 from (I.smooth.of_le (by simp)).contDiffAt).exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (I.U.isOpen.mem_nhds I.zero_mem))
  set r₁ := ε / 2 with hr₁
  have hr₁0 : 0 < r₁ := by positivity
  have hclU : closedBall (0 : E n) r₁ ⊆ ball 0 ε := closedBall_subset_ball (by rw [hr₁]; linarith)
  have hcl_t : closedBall (0 : E n) r₁ ⊆ t := fun x hx => (hball (hclU hx)).1
  have hcl_U : closedBall (0 : E n) r₁ ⊆ I.U := fun x hx => (hball (hclU hx)).2
  obtain ⟨a, ha, hell⟩ := ell_lower hg (isCompact_closedBall (0 : E n) r₁) hcl_U
  obtain ⟨C, hC0, hCd⟩ := cedist_le_euclid hg hr₁0 hcl_U
  set L : ℝ := (K : ℝ) + 1 with hL
  have hL0 : 0 < L := by have := K.coe_nonneg; linarith
  set r := r₁ / 2 with hr
  have hr0 : 0 < r := by positivity
  refine ⟨r, hr0, Real.sqrt a / L, by positivity, ?_, ?_⟩
  · exact (closedBall_subset_closedBall (by rw [hr]; linarith)).trans hcl_U
  intro y hy hyW
  have hyr : ‖y‖ < r := by simpa using hy
  have hy1 : y ∈ closedBall (0 : E n) r₁ := by
    rw [mem_closedBall, dist_zero_right]; rw [hr] at hyr; linarith
  have hρy : I.ρ y ≤ K * ‖y‖ := by
    have := hK.dist_le_mul y (hcl_t hy1) 0 (hcl_t (mem_closedBall_self hr₁0.le))
    rw [Real.dist_eq, dist_eq_norm, sub_zero, I.at_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hρy0 : 0 ≤ I.ρ y := by
    by_contra h; push Not at h; exact hyW ⟨hcl_U hy1, h⟩
  have hρL : I.ρ y / L ≤ r₁ / 2 := by
    rw [div_le_iff₀ hL0]
    have hy2 : ‖y‖ ≤ r₁ / 2 := by rw [hr] at hyr; linarith
    have hK0 := K.coe_nonneg
    have : (K : ℝ) * ‖y‖ ≤ L * (r₁ / 2) := by
      have h1 : (K : ℝ) * ‖y‖ ≤ K * (r₁ / 2) := mul_le_mul_of_nonneg_left hy2 hK0
      have h2 : (K : ℝ) * (r₁ / 2) ≤ L * (r₁ / 2) := by rw [hL]; nlinarith
      linarith
    linarith
  -- the infimum is nonempty and finite
  have h0mem : (0 : E n) ∈ frontier I.W ∩ (I.U : Set (E n)) := ⟨zero_mem_frontier_W I, I.zero_mem⟩
  have hfin : cedist g I.U y 0 ≤ ENNReal.ofReal (C * ‖y - 0‖) :=
    hCd y (ball_subset_ball (by rw [hr]; linarith) hy) 0 (mem_ball_self hr₁0)
  have hinf_le : (⨅ z ∈ frontier I.W ∩ (I.U : Set (E n)), cedist g I.U y z) ≤
      ENNReal.ofReal (C * ‖y - 0‖) := (iInf₂_le 0 h0mem).trans hfin
  have hlow : ENNReal.ofReal (Real.sqrt a * (I.ρ y / L)) ≤
      ⨅ z ∈ frontier I.W ∩ (I.U : Set (E n)), cedist g I.U y z := by
    refine le_iInf₂ fun z hz => ?_
    refine le_iInf₂ fun γ hγ => ?_
    obtain ⟨hγ1, hγ0, hγ1', hγm⟩ := hγ
    have hcl := curveLen_lower (fun i k => (hg.1 i k).continuousOn) ha hcl_U
      (fun x hx v => hell x hx v) hγ1 hγm (by rw [hγ0]; rw [hr] at hyr; linarith)
    rw [hγ0, hγ1'] at hcl
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)).trans hcl)
    refine le_min ?_ ?_
    · rw [hr] at hyr; have : ‖y‖ < r₁ / 2 := by linarith
      linarith
    · have hzρ : I.ρ z = 0 := frontier_W_subset I hz
      by_cases hz1 : z ∈ closedBall (0 : E n) r₁
      · have := hK.dist_le_mul y (hcl_t hy1) z (hcl_t hz1)
        rw [Real.dist_eq, dist_eq_norm, hzρ, sub_zero] at this
        have h2 : I.ρ y ≤ L * ‖z - y‖ := by
          rw [norm_sub_rev]
          calc I.ρ y ≤ |I.ρ y| := le_abs_self _
            _ ≤ K * ‖y - z‖ := this
            _ ≤ L * ‖y - z‖ := by rw [hL]; nlinarith [norm_nonneg (y - z)]
        rw [div_le_iff₀ hL0]; linarith
      · rw [mem_closedBall, dist_zero_right] at hz1
        push Not at hz1
        have : r₁ - ‖y‖ ≤ ‖z - y‖ := by
          have := norm_sub_norm_le z y
          linarith
        have h3 : ‖y‖ < r₁ / 2 := by rw [hr] at hyr; linarith
        calc I.ρ y / L ≤ r₁ / 2 := hρL
          _ ≤ r₁ - ‖y‖ := by linarith
          _ ≤ ‖z - y‖ := this
  have hne_top : (⨅ z ∈ frontier I.W ∩ (I.U : Set (E n)), cedist g I.U y z) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hinf_le
  have := (ENNReal.ofReal_le_iff_le_toReal hne_top).1 hlow
  unfold sdist
  rw [if_neg hyW, one_mul]
  calc Real.sqrt a / L * I.ρ y = Real.sqrt a * (I.ρ y / L) := by ring
    _ ≤ _ := this

/-- The cone of the statement lies in a Euclidean cone. -/
theorem coneSet_subset_euclid (I : Interface n) {g : MetricField n}
    (hg : SmoothElliptic (I.U : Set (E n)) g) {A : ℝ} (hA : 0 ≤ A) :
    ∃ r > 0, ∃ A' > 0, closedBall (0 : E n) r ⊆ I.U ∧ ∀ UA : Set (E n), UA ⊆ ball 0 r →
      coneSet I.U I.W g UA A ⊆
        {p | p.1 ∈ UA ∧ p.2 ∈ UA ∧ p.1 ≠ p.2 ∧ I.ρ p.2 < A' * ‖p.1 - p.2‖} := by
  obtain ⟨r, hr, c₀, hc₀, hrU, hs⟩ := sdist_lower I hg
  obtain ⟨C, hC0, hCd⟩ := cedist_le_euclid hg hr hrU
  refine ⟨r, hr, A * C / c₀ + 1, by positivity, hrU, fun UA hUA p hp => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨h1, h2, h3, ?_⟩
  have hxy : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 h3)
  by_cases hW : p.2 ∈ I.W
  · have : I.ρ p.2 < 0 := hW.2
    have : 0 < (A * C / c₀ + 1) * ‖p.1 - p.2‖ := by positivity
    linarith
  · have hρ := hs p.2 (hUA h2) hW
    have hce : cdist g I.U p.1 p.2 ≤ C * ‖p.1 - p.2‖ := by
      have := hCd p.1 (hUA h1) p.2 (hUA h2)
      unfold cdist
      have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      rwa [ENNReal.toReal_ofReal (by positivity)] at h5
    have h6 : c₀ * I.ρ p.2 < c₀ * ((A * C / c₀) * ‖p.1 - p.2‖) := by
      calc c₀ * I.ρ p.2 ≤ sdist g I.U I.W p.2 := hρ
        _ < A * cdist g I.U p.1 p.2 := h4
        _ ≤ A * (C * ‖p.1 - p.2‖) := mul_le_mul_of_nonneg_left hce hA
        _ = c₀ * ((A * C / c₀) * ‖p.1 - p.2‖) := by field_simp
    have h7 := lt_of_mul_lt_mul_left h6 hc₀.le
    nlinarith

end LocalCalderon.Thm21.Geom.C8
