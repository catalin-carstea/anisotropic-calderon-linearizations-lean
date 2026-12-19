module

public import Proof.LocalCalderon.CollarBGUPicard
public import Proof.LocalCalderon.CollarBGUSprayPosition
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric
open scoped NNReal ContDiff
variable {n : ℕ}

/-- Geodesic spray with the velocity variable rescaled by the small parameter. -/
def scaledSpray (k : MetricField n) (δ : ℝ) (z : E n × E n) : E n × E n :=
  δ • (z.2, -chr k z.1 z.2 z.2)

private theorem scaled_spray_closedBall_control {q : E n × E n}
    (hq : q ∈ closedBall 0 (1 / 2)) : q.1 ∈ ball (0 : E n) 1 ∧ ‖q.2‖ ≤ 1 := by
  have he : ‖q‖ ≤ (1 : ℝ) / 2 := by simpa [dist_zero_right] using hq
  exact ⟨mem_ball_zero_iff.mpr ((norm_fst_le q).trans_lt (he.trans_lt (by norm_num))),
    (norm_snd_le q).trans (he.trans (by norm_num))⟩

/-- Lipschitz bound for the rescaled spray on the full state ball. -/
theorem scaled_spray_lipschitz (k : MetricField n) (A D : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hA : ∀ x ∈ ball (0 : E n) 1, ∀ i j l, |christoffel k x i j l| ≤ A)
    (hD : ∀ x ∈ ball (0 : E n) 1, ∀ y ∈ ball (0 : E n) 1, ∀ i j l,
      |christoffel k x i j l - christoffel k y i j l| ≤ D * ‖x - y‖) :
    LipschitzOnWith ⟨δ * (1 + (n : ℝ)^3 * ((D : ℝ) + 2 * A)), by positivity⟩
      (scaledSpray k δ) (closedBall 0 (1 / 2)) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro q hq p hp
  obtain ⟨hq₁, hq₂⟩ := scaled_spray_closedBall_control hq
  obtain ⟨hp₁, hp₂⟩ := scaled_spray_closedBall_control hp
  have hx := norm_fst_le (q - p)
  have hv := norm_snd_le (q - p)
  change ‖q.1 - p.1‖ ≤ ‖q - p‖ at hx
  change ‖q.2 - p.2‖ ≤ ‖q - p‖ at hv
  have hpos := chr_position_difference k p.1 q.1 q.2 q.2 D (hD q.1 hq₁ p.1 hp₁)
  have hvel := chr_velocity_difference k p.1 q.2 p.2 A (hA p.1 hp₁)
  have hpos' : ‖chr k q.1 q.2 q.2 - chr k p.1 q.2 q.2‖ ≤
      (n : ℝ)^3 * D * ‖q - p‖ := by
    refine hpos.trans ?_
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((D : ℝ) * ‖q - p‖ * 1 * 1))) := by
        gcongr
      _ = _ := by ring
  have hvel' : ‖chr k p.1 q.2 q.2 - chr k p.1 p.2 p.2‖ ≤
      (n : ℝ)^3 * (2 * A) * ‖q - p‖ := by
    refine hvel.trans ?_
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((A : ℝ) * 1 * ‖q - p‖))) +
        (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((A : ℝ) * ‖q - p‖ * 1))) := by gcongr
      _ = _ := by ring
  have hchr : ‖chr k q.1 q.2 q.2 - chr k p.1 p.2 p.2‖ ≤
      (n : ℝ)^3 * ((D : ℝ) + 2 * A) * ‖q - p‖ := by
    calc
      _ ≤ ‖chr k q.1 q.2 q.2 - chr k p.1 q.2 q.2‖ +
          ‖chr k p.1 q.2 q.2 - chr k p.1 p.2 p.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := (add_le_add hpos' hvel').trans (by ring_nf; exact le_rfl)
  rw [dist_eq_norm, dist_eq_norm]
  change ‖δ • (q.2, -chr k q.1 q.2 q.2) - δ • (p.2, -chr k p.1 p.2 p.2)‖ ≤
    (δ * (1 + (n : ℝ)^3 * ((D : ℝ) + 2 * A))) * ‖q - p‖
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hδ
  change max ‖q.2 - p.2‖ ‖-chr k q.1 q.2 q.2 - -chr k p.1 p.2 p.2‖ ≤ _
  rw [neg_sub_neg, norm_sub_rev (chr k p.1 p.2 p.2), add_mul, one_mul]
  apply max_le
  · exact hv.trans (le_add_of_nonneg_right (by positivity))
  · exact hchr.trans (le_add_of_nonneg_left (norm_nonneg _))

/-- Bound the speed of the rescaled flow on the full state ball. -/
theorem scaled_spray_norm_le (k : MetricField n) (A : ℝ≥0) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : δ * (1 + (n : ℝ)^3 * A) ≤ 1 / 8)
    (hA : ∀ x ∈ ball (0 : E n) 1, ∀ i j l, |christoffel k x i j l| ≤ A)
    {q : E n × E n} (hq : q ∈ closedBall 0 (1 / 2)) :
    ‖scaledSpray k δ q‖ ≤ 1 / 8 := by
  obtain ⟨hq₁, hq₂⟩ := scaled_spray_closedBall_control hq
  have hc := chr_norm_bound k q.1 q.2 q.2 A (hA q.1 hq₁)
  have hc' : ‖chr k q.1 q.2 q.2‖ ≤ (n : ℝ)^3 * A := by
    refine hc.trans ?_
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((A : ℝ) * 1 * 1))) := by gcongr
      _ = _ := by ring
  simp only [scaledSpray, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, Prod.norm_def,
    norm_neg]
  refine (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hδ).trans hsmall
  · exact hq₂.trans (le_add_of_nonneg_right (by positivity))
  · exact hc'.trans (le_add_of_nonneg_left zero_le_one)

/-- Small initial data give a uniformly controlled flow on an interval
strictly containing the interval used to measure length. -/
theorem scaled_spray_exists (k : MetricField n) (A D : ℝ≥0) (δ : ℝ)
    (hδ : 0 ≤ δ) (hsmall : δ * (1 + (n : ℝ)^3 * A) ≤ 1 / 8)
    (hA : ∀ x ∈ ball (0 : E n) 1, ∀ i j l, |christoffel k x i j l| ≤ A)
    (hD : ∀ x ∈ ball (0 : E n) 1, ∀ y ∈ ball (0 : E n) 1, ∀ i j l,
      |christoffel k x i j l - christoffel k y i j l| ≤ D * ‖x - y‖)
    (z : E n × E n) (hz : ‖z‖ ≤ 1 / 4) :
    ∃ α : ℝ → E n × E n, α 0 = z ∧
      (∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (scaledSpray k δ (α t)) t) ∧
      ∀ t, ‖α t‖ ≤ 1 / 2 := by
  let t₀ : Icc (-1 : ℝ) 2 := ⟨0, by norm_num⟩
  let a : ℝ≥0 := 1 / 2
  let r : ℝ≥0 := 1 / 4
  let L : ℝ≥0 := 1 / 8
  let K : ℝ≥0 := ⟨δ * (1 + (n : ℝ)^3 * ((D : ℝ) + 2 * A)), by positivity⟩
  have hp : IsPicardLindelof (fun _ => scaledSpray k δ) t₀ 0 a r L K := by
    constructor
    · intro _ _
      have h := scaled_spray_lipschitz k A D δ hδ hA hD
      convert h using 1; norm_num [K, a]
    · intro x hx
      exact continuousOn_const
    · intro _ _ q hq
      exact scaled_spray_norm_le k A δ hδ hsmall hA (by simpa [a] using hq)
    · norm_num [t₀, a, r, L]
  have hz' : z ∈ closedBall 0 r := by simpa [r, dist_zero_right] using hz
  obtain ⟨α, h₀, hd, hball⟩ := picard_exists_stays_in_ball hp hz'
  refine ⟨α, h₀, ?_, fun t => ?_⟩
  · intro t ht
    exact (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · simpa [a, dist_zero_right] using hball t

/-- The time interval and admissible scale are uniform over the metric family. -/
theorem uniform_scaled_spray_exists (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ δ₀ > (0 : ℝ), ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n, Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      ∀ δ ∈ Icc 0 δ₀, ∀ z : E n × E n, ‖z‖ ≤ 1 / 4 →
        ∃ α : ℝ → E n × E n, α 0 = z ∧
          (∀ t ∈ Ioo (-1 : ℝ) 2, HasDerivAt α (scaledSpray k δ (α t)) t) ∧
          ∀ t, ‖α t‖ ≤ 1 / 2 := by
  let A : ℝ≥0 := ⟨|D1.ccΓB n (jetConstant Λ B)|, abs_nonneg _⟩
  let D : ℝ≥0 := ⟨(n : ℝ) * (1 + |D1.ccDΓB n (jetConstant Λ B)|), by positivity⟩
  let Q : ℝ := 1 + (n : ℝ)^3 * (A : ℝ)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨(1 / 8) / Q, by positivity, ?_⟩
  intro k hs hm he hb δ hδ z hz
  refine scaled_spray_exists k A D δ hδ.1 ((le_div_iff₀ hQ).mp hδ.2) ?_ ?_ z hz
  · intro x hx i j l
    exact (christoffel_bounds Λ B hΛ k hs hm he hb hx i j l l).1.trans (le_abs_self _)
  · intro x hx y hy i j l
    exact christoffel_difference_bound Λ B hΛ k hs hm he hb hy hx i j l

end LocalCalderon.Thm21.Geom.BG
