module
public import Proof.LocalCalderon.CollarF2SourceGeometry
public import Proof.LocalCalderon.CollarF2Source
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CollarD4Comp
import Proof.LocalCalderon.CollarBridge2
import Mathlib.Tactic

public section
namespace LocalCalderon.Thm21.Geom.Trace

/-- Both signs of the source exponent are covered by the two distance comparisons. -/
theorem source_power_le (a b u d e : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hlo : a * u ≤ d) (hhi : d ≤ b * u) :
    d ^ e ≤ max (a ^ e) (b ^ e) * u ^ e := by
  by_cases he : 0 ≤ e
  · calc
      d ^ e ≤ (b * u) ^ e :=
        Real.rpow_le_rpow ((mul_pos ha hu).le.trans hlo) hhi he
      _ = b ^ e * u ^ e := Real.mul_rpow hb.le hu.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.le _)
  · calc
      d ^ e ≤ (a * u) ^ e :=
        Real.rpow_le_rpow_of_nonpos (mul_pos ha hu) hlo (le_of_not_ge he)
      _ = a ^ e * u ^ e := Real.mul_rpow ha.le hu.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.le _)

/-- Combining the outer weight with an inverse distance power gives the radial
majorant for the source on the comparison region. -/
theorem weighted_source_power_le (W c r a b u d k σ : ℝ)
    (hc : 0 ≤ c) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hlo : a * u ≤ d) (hhi : d ≤ b * u)
    (hW : W ≤ c * (d / r) ^ k) :
    W * d ^ (-2 * σ) ≤
      c * r ^ (-k) * max (a ^ (k - 2 * σ)) (b ^ (k - 2 * σ)) *
        u ^ (k - 2 * σ) := by
  have hd : 0 < d := (mul_pos ha hu).trans_le hlo
  calc
    W * d ^ (-2 * σ) ≤ (c * (d / r) ^ k) * d ^ (-2 * σ) :=
      mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg hd.le _)
    _ = (c * r ^ (-k)) * d ^ (k - 2 * σ) := by
      rw [Real.div_rpow hd.le hr.le, Real.rpow_neg hr.le, show k - 2 * σ = k + (-2 * σ) by ring,
        Real.rpow_add hd]
      ring
    _ ≤ _ := by
      rw [mul_assoc (c * r ^ (-k)) (max (a ^ (k - 2 * σ)) (b ^ (k - 2 * σ)))]
      exact mul_le_mul_of_nonneg_left (source_power_le a b u d _ ha hb hu hlo hhi)
        (mul_nonneg hc (Real.rpow_nonneg hr.le _))

open Set MeasureTheory ENNReal LocalCalderon.Thm21

/-- The exact product weight admits the Euclidean radial majorant on its
cutoff source region, uniformly in the collar and cutoff scale. -/
theorem source_region_majorant {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ) (σ : ℝ) :
    ∃ (m₀ : ℕ) (D : ℝ), 0 ≤ D ∧
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ p ∈ C.Ωs m s, ENNReal.ofReal (2 * C.r m s p.2 / 3) < C.ed p.1 p.2 →
          C.W₀ m s p * C.d p.1 p.2 ^ (-2 * σ) ≤
            D * C.r m s p.2 ^ (-((n : ℝ) - 1 / 2)) *
              ‖p.1 - p.2‖ ^ ((n : ℝ) - 1 / 2 - 2 * σ) := by
  by_cases hK : 0 < K 0
  · obtain ⟨m₁, hd⟩ := source_region_distance hn K
    obtain ⟨m₂, hW⟩ := source_region_weight hn K
    let k : ℝ := (n : ℝ) - 1 / 2
    let a := F2b.aK K
    let b := F2b.bK K n
    let c : ℝ := (5 / 4 : ℝ) ^ k
    let D := c * max (a ^ (k - 2 * σ)) (b ^ (k - 2 * σ))
    have hc : 0 ≤ c := Real.rpow_nonneg (by norm_num) _
    have ha := F2b.aK_pos hK
    have hb := F2b.bK_pos hK (by omega : 1 ≤ n)
    refine ⟨max m₁ m₂, D, mul_nonneg hc ((Real.rpow_nonneg ha.le _).trans (le_max_left _ _)),
      fun m hm s hs C hC p hp hlo => ?_⟩
    rcases hd m ((le_max_left _ _).trans hm) s hs C hC p.2 (interior_subset hp.1)
      p.1 hlo hp.2.2.2 with ⟨hl, hh, hu, -, -⟩
    have hr := BG.Collar_r_pos C hs.1 p.2 (m := m)
    have hnorm : 0 < ‖p.1 - p.2‖ := (by positivity : 0 < 2 * C.r m s p.2 / (3 * b)).trans hu
    have hbnd := weighted_source_power_le _ c _ a b _ _ k σ hc hr ha hb hnorm hl hh
      (hW m ((le_max_right _ _).trans hm) s hs C hC p hp)
    exact hbnd.trans_eq (by dsimp [D]; ring)
  · exact ⟨0, 0, le_rfl, fun _ _ _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩

/-- A section on which the source majorant holds can use the full Euclidean
shell integral, even when the original integrand is only a lower integral. -/
theorem source_section_transfer {n : ℕ} {T : Set (E n)} (f : E n → ℝ≥0∞)
    (y : E n) (r k e D c B : ℝ) (hD : 0 ≤ D) (hr : 0 ≤ r) (hTm : MeasurableSet T)
    (hT : T ⊆ {x | ‖x - y‖ ∈ Ioo c B})
    (hf : ∀ x ∈ T, f x ≤ ENNReal.ofReal (D * r ^ (-k) * ‖x - y‖ ^ e)) :
    (∫⁻ x in T, f x) ≤ ENNReal.ofReal D *
      (ENNReal.ofReal (r ^ (-k)) *
        ∫⁻ x in {x | ‖x - y‖ ∈ Ioo c B}, ENNReal.ofReal (‖x - y‖ ^ e)) := by
  have hbase : Measurable (fun x : E n => ENNReal.ofReal (‖x - y‖ ^ e)) :=
    ((measurable_id.sub_const y).norm.pow_const e).ennreal_ofReal
  calc
    (∫⁻ x in T, f x) ≤ ∫⁻ x in T, ENNReal.ofReal D *
        (ENNReal.ofReal (r ^ (-k)) * ENNReal.ofReal (‖x - y‖ ^ e)) := by
      apply setLIntegral_mono'
      · exact hTm
      · intro x hx
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr _),
          ← ENNReal.ofReal_mul hD, ← mul_assoc]
        exact hf x hx
    _ ≤ ∫⁻ x in {x | ‖x - y‖ ∈ Ioo c B}, ENNReal.ofReal D *
        (ENNReal.ofReal (r ^ (-k)) * ENNReal.ofReal (‖x - y‖ ^ e)) :=
      lintegral_mono_set hT
    _ = _ := by
      simp_rw [← mul_assoc]
      rw [lintegral_const_mul _ hbase]


/-- The affine source weight has the required (r^{-n}) integral on each
vertical section of the cutoff source region. -/
theorem affine_weighted_source_section {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ y ∈ C.Y, ∀ T : Set (E n), MeasurableSet T →
          (∀ x ∈ T, (x, y) ∈ C.Ωs m s ∧
            ENNReal.ofReal (2 * C.r m s y / 3) < C.ed x y) →
          (∫⁻ x in T, ENNReal.ofReal (C.W₀ m s (x, y) * C.d x y ^ (-2 * (n : ℝ)))) ≤
            ENNReal.ofReal (M * C.r m s y ^ (-(n : ℝ))) := by
  by_cases hK : 0 < K 0
  · obtain ⟨m₁, hd⟩ := source_region_distance hn K
    obtain ⟨m₂, D, hD, hW⟩ := source_region_majorant hn K n
    let c : ℝ := 2 / (3 * F2b.bK K n)
    have hc : 0 < c := div_pos (by norm_num) (mul_pos (by norm_num)
      (F2b.bK_pos hK (by omega)))
    let R : ℝ := (n : ℝ) * volume.real (Metric.ball (0 : E n) 1) * (2 * c ^ (-1 / 2 : ℝ))
    refine ⟨max m₁ m₂, D * R, by dsimp [R]; positivity,
      fun m hm s hs C hC y hy T hTm hT => ?_⟩
    let r := C.r m s y
    let B := 4 * C.z m s y / F2b.aK K
    have hr : 0 < r := BG.Collar_r_pos C hs.1 y (m := m)
    have hsub : T ⊆ {x | ‖x - y‖ ∈ Ioo (c * r) B} := by
      intro x hx
      have h := hT x hx
      rcases hd m ((le_max_left _ _).trans hm) s hs C hC y hy x h.2 h.1.2.2.2
        with ⟨-, -, hl, hu, -⟩
      refine ⟨?_, hu⟩
      convert hl using 1
      dsimp [c, r]
      ring
    have htrans := source_section_transfer (T := T)
      (fun x => ENNReal.ofReal (C.W₀ m s (x, y) * C.d x y ^ (-2 * (n : ℝ))))
      y r ((n : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2 - 2 * n) D (c * r) B hD hr.le hTm hsub
      (fun x hx => ENNReal.ofReal_le_ofReal
        (hW m ((le_max_right _ _).trans hm) s hs C hC (x, y) (hT x hx).1 (hT x hx).2))
    refine htrans.trans ((mul_le_mul_right (radial_affine_euclidean n hn y (B := B) hr hc)
      (ENNReal.ofReal D)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hD, mul_assoc]
    simp only [R, r, mul_assoc]
  · exact ⟨0, 0, le_rfl, fun _ _ _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩


/-- The electric source weight has an extra (r^{1/4}) on each vertical
section of the cutoff source region. -/
theorem electric_weighted_source_section {n : ℕ} (hn : 2 ≤ n) (K : ℕ → ℝ) :
    ∃ (m₀ : ℕ) (M : ℝ), 0 ≤ M ∧
      ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
        ∀ y ∈ C.Y, ∀ T : Set (E n), MeasurableSet T →
          (∀ x ∈ T, (x, y) ∈ C.Ωs m s ∧
            ENNReal.ofReal (2 * C.r m s y / 3) < C.ed x y) →
          (∫⁻ x in T, ENNReal.ofReal (C.W₀ m s (x, y) *
            C.d x y ^ (-2 * ((n : ℝ) - 2 * alphaN n)))) ≤
            ENNReal.ofReal (M * C.r m s y ^ (1 / 4 - n : ℝ)) := by
  by_cases hK : 0 < K 0
  · obtain ⟨m₁, hd⟩ := source_region_distance hn K
    obtain ⟨m₂, D, hD, hW⟩ := source_region_majorant hn K ((n : ℝ) - 2 * alphaN n)
    obtain ⟨m₃, hsmall⟩ := radius_small (n := n) 1 one_pos
    let b : ℝ := 4 / F2b.aK K
    have hb : 0 < b := div_pos (by norm_num) (F2b.aK_pos hK)
    let p := 4 * alphaN n - 1 / 2
    have hp : 0 < p := by
      by_cases h : 3 ≤ n <;> norm_num [p, alphaN, h]
    let R : ℝ := (n : ℝ) * volume.real (Metric.ball (0 : E n) 1) * (b ^ p / p)
    refine ⟨max (max m₁ m₂) m₃, D * R, by dsimp [R]; positivity,
      fun m hm s hs C hC y hy T hTm hT => ?_⟩
    let r := C.r m s y
    have hr : 0 < r := BG.Collar_r_pos C hs.1 y (m := m)
    have hr₁ : r ≤ 1 := (hsmall m ((le_max_right _ _).trans hm) s hs C y hy).le
    have hsub : T ⊆ {x | ‖x - y‖ ∈ Ioo 0 b} := by
      intro x hx
      have h := hT x hx
      rcases hd m ((le_max_left _ _).trans ((le_max_left _ _).trans hm)) s hs C hC
        y hy x h.2 h.1.2.2.2 with ⟨-, -, hl, hu, hz⟩
      have hden : 0 < 3 * F2b.bK K n := by
        exact mul_pos (by norm_num) (F2b.bK_pos hK (by omega))
      exact ⟨(div_pos (mul_pos (by norm_num) hr) hden).trans hl,
        hu.trans_le (div_le_div_of_nonneg_right (by linarith) (F2b.aK_pos hK).le)⟩
    have htrans := source_section_transfer (T := T)
      (fun x => ENNReal.ofReal (C.W₀ m s (x, y) *
        C.d x y ^ (-2 * ((n : ℝ) - 2 * alphaN n))))
      y r ((n : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2 - 2 * ((n : ℝ) - 2 * alphaN n))
      D 0 b hD hr.le hTm hsub
      (fun x hx => ENNReal.ofReal_le_ofReal
        (hW m ((le_max_right _ _).trans ((le_max_left _ _).trans hm))
          s hs C hC (x, y) (hT x hx).1 (hT x hx).2))
    refine htrans.trans ((mul_le_mul_right (radial_electric_euclidean n hn y hr hr₁ hb)
      (ENNReal.ofReal D)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hD]
    simp only [R, p, r, mul_assoc]
  · exact ⟨0, 0, le_rfl, fun _ _ _ _ C hC => (hK (D4Local.K0_pos C hC)).elim⟩

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.source_power_le
#print axioms LocalCalderon.Thm21.Geom.Trace.weighted_source_power_le
#print axioms LocalCalderon.Thm21.Geom.Trace.source_region_majorant
#print axioms LocalCalderon.Thm21.Geom.Trace.source_section_transfer
#print axioms LocalCalderon.Thm21.Geom.Trace.affine_weighted_source_section
#print axioms LocalCalderon.Thm21.Geom.Trace.electric_weighted_source_section
