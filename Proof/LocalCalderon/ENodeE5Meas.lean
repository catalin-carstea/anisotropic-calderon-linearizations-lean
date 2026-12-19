module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE5Geom
public import Proof.LocalCalderon.ENodeE5Holder
import Proof.LocalCalderon.ENodeGlue
import Proof.LocalCalderon.ENodeGlueDistance
import Proof.LocalCalderon.ENodeGlueMetric
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.CollarBG
import Mathlib

/-! # E5: the region `D2` of centers near `supp φ`, and the weighted `M2` integral over it -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Centers `y ∈ Y` with `χ y = 1` and `r y ≤ 2ρ`. -/
def D2 (C : Collar n) (m : ℕ) (s ρ : ℝ) : Set (E n) :=
  {y | y ∈ C.Y ∧ C.χ y = 1 ∧ C.r m s y ≤ 2 * ρ}

theorem D2_meas (C : Collar n) (m : ℕ) (s ρ : ℝ) : MeasurableSet (D2 C m s ρ) := by
  have hY : IsClosed C.Y := C.Y_compact.isClosed
  have h1 : IsClosed (C.Y ∩ C.r m s ⁻¹' Iic (2 * ρ)) :=
    (C.enode_r_continuousOn m s).preimage_isClosed_of_isClosed hY isClosed_Iic
  have h2 : IsClosed (C.χ ⁻¹' {1}) := isClosed_singleton.preimage C.χ_smooth.continuous
  have : D2 C m s ρ = (C.Y ∩ C.r m s ⁻¹' Iic (2 * ρ)) ∩ C.χ ⁻¹' {1} := by
    ext y; simp only [D2, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iic, mem_singleton_iff]
    tauto
  rw [this]; exact (h1.inter h2).measurableSet

theorem D2_sub_Y (C : Collar n) (m : ℕ) (s ρ : ℝ) : D2 C m s ρ ⊆ C.Y := fun _ hy => hy.1

theorem D2_sub_tsupport (C : Collar n) (m : ℕ) (s ρ : ℝ) : D2 C m s ρ ⊆ tsupport C.χ :=
  fun y hy => subset_tsupport _ (by simp [Function.mem_support, hy.2.1])

theorem rsup_le_W0 (C : Collar n) {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {φ : E n → ℂ}
    (hφY : tsupport φ ⊆ C.Y) : C.rsup m s φ ≤ ENNReal.ofReal (BG.W0 ^ m) :=
  iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (r_le_W0pow C hs (hφY hx))

theorem rsup_ne_top (C : Collar n) {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {φ : E n → ℂ}
    (hφY : tsupport φ ⊆ C.Y) : C.rsup m s φ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (rsup_le_W0 C hs hφY)

theorem r_le_rsup (C : Collar n) {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {φ : E n → ℂ}
    (hφY : tsupport φ ⊆ C.Y) {x : E n} (hx : x ∈ tsupport φ) :
    C.r m s x ≤ (C.rsup m s φ).toReal := by
  have h : ENNReal.ofReal (C.r m s x) ≤ C.rsup m s φ := le_iSup₂ (f := fun x _ =>
    ENNReal.ofReal (C.r m s x)) x hx
  have hr := BG.Collar_r_pos C (m := m) hs.1 x
  rw [← ENNReal.ofReal_toReal (rsup_ne_top C hs hφY)] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h

theorem rsup_toReal_le (C : Collar n) {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {φ : E n → ℂ}
    (hφY : tsupport φ ⊆ C.Y) : (C.rsup m s φ).toReal ≤ BG.W0 ^ m := by
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (rsup_le_W0 C (m := m) hs hφY)
  rwa [ENNReal.toReal_ofReal (pow_nonneg BG.W0_pos.le _)] at this

/-- A center within `4r` of `supp φ` lies in `D2`, where `χ = 1`. -/
theorem mem_D2 {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {φ : E n → ℂ} (hφY : tsupport φ ⊆ C.Y₀) {x y : E n} (hx : x ∈ tsupport φ) (hy : y ∈ C.Y)
    (hxy : C.ed x y < ENNReal.ofReal (4 * C.r m s y)) :
    y ∈ D2 C m s (C.rsup m s φ).toReal ∧ C.ed x y < ENNReal.ofReal (2 * C.R) := by
  have hφY' : tsupport φ ⊆ C.Y := fun z hz => interior_subset (C.Y₀_sub_int (hφY hz))
  have hr := BG.Collar_r_pos C (m := m) hs.1 y
  have h2R : C.ed x y < ENNReal.ofReal (2 * C.R) :=
    hxy.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hsmall y hy]))
  refine ⟨⟨hy, C.near_one x (hφY hx) y h2R, ?_⟩, h2R⟩
  have := (near_facts C hC hs hy h1 h2 hxy).2.2.2
  linarith [r_le_rsup C (m := m) hs hφY' hx]

/-- Tonelli in the swapped order, for an arbitrary integrand. -/
theorem lintegral_swap_le (f : P n → ℝ≥0∞) :
    ∫⁻ p, f p ≤ ∫⁻ y, ∫⁻ x, f (x, y) := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure (E n)))
    (ν := (volume : Measure (E n)))).lintegral_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding (fun q : P n => f q)
  have hv : (volume : Measure (P n)) = (volume : Measure (E n)).prod volume := rfl
  rw [hv, ← h]
  exact lintegral_prod_le (fun q : E n × E n => f q.swap)

/-- Real algebra behind the `M2`-weights of the pairing bounds. -/
theorem Kr_real {r A E : ℝ} (hr : 0 < r) (hE : 0 < E) (l : ℕ) :
    ((r ^ 2)⁻¹ * (A * r ^ (1 + l)) + r⁻¹ * (A * r ^ l)) * ((E * r) ^ n) ^ (1 / 2 : ℝ) * r =
      2 * A * E ^ ((n : ℝ) / 2) * r ^ ((n : ℝ) / 2 + l) := by
  have e1 : ((E * r) ^ n) ^ (1 / 2 : ℝ) = E ^ ((n : ℝ) / 2) * r ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow hE.le hr.le]
    congr 2 <;> ring
  have e2 : r ^ ((n : ℝ) / 2 + l) = r ^ ((n : ℝ) / 2) * r ^ l := by
    rw [Real.rpow_add hr, Real.rpow_natCast]
  rw [e1, e2, pow_add]
  field_simp
  ring

/-- The weighted `M2` integral over `D2`. -/
theorem Kr_int (C : Collar n) {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (l : ℕ) {A E ρ : ℝ}
    (hA : 0 ≤ A) (hE : 0 < E) (hρ : 0 ≤ ρ) {V : ℝ≥0∞} (hV : V ≠ ⊤) (H : P n → ℂ) {X : ℝ≥0∞}
    (hM : ∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y ≤ X) :
    ∫⁻ y in D2 C m s ρ, ENNReal.ofReal ((C.r m s y ^ 2)⁻¹ * (A * C.r m s y ^ (1 + l)) +
        (C.r m s y)⁻¹ * (A * C.r m s y ^ l)) *
      ((ENNReal.ofReal ((E * C.r m s y) ^ n) * V) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (C.r m s y ^ 2) * C.M2 m s H y) ^ (1 / 2 : ℝ)) ≤
    ENNReal.ofReal (2 * A * E ^ ((n : ℝ) / 2) * (2 * ρ) ^ ((n : ℝ) / 2 + l)) * V ^ (1 / 2 : ℝ) *
      (volume (D2 C m s ρ) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := by
  have hDm := D2_meas C m s ρ
  have hpt : ∀ y ∈ D2 C m s ρ, ENNReal.ofReal ((C.r m s y ^ 2)⁻¹ * (A * C.r m s y ^ (1 + l)) +
        (C.r m s y)⁻¹ * (A * C.r m s y ^ l)) *
      ((ENNReal.ofReal ((E * C.r m s y) ^ n) * V) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (C.r m s y ^ 2) * C.M2 m s H y) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (2 * A * E ^ ((n : ℝ) / 2) * (2 * ρ) ^ ((n : ℝ) / 2 + l)) *
        V ^ (1 / 2 : ℝ) * C.M2 m s H y ^ (1 / 2 : ℝ) := by
    intro y hy
    set r := C.r m s y
    have hr : 0 < r := BG.Collar_r_pos C (m := m) hs.1 y
    have ha : 0 ≤ (r ^ 2)⁻¹ * (A * r ^ (1 + l)) + r⁻¹ * (A * r ^ l) := by positivity
    have hb : 0 ≤ (E * r) ^ n := by positivity
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_rpow_of_nonneg hb (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    have hr2 : (r ^ 2) ^ (1 / 2 : ℝ) = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
    rw [hr2]
    have hkey : ENNReal.ofReal ((r ^ 2)⁻¹ * (A * r ^ (1 + l)) + r⁻¹ * (A * r ^ l)) *
        ENNReal.ofReal (((E * r) ^ n) ^ (1 / 2 : ℝ)) * ENNReal.ofReal r ≤
        ENNReal.ofReal (2 * A * E ^ ((n : ℝ) / 2) * (2 * ρ) ^ ((n : ℝ) / 2 + l)) := by
      rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (by positivity), Kr_real hr hE l]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow hr.le hy.2.2 (by positivity)
    calc _ = (ENNReal.ofReal ((r ^ 2)⁻¹ * (A * r ^ (1 + l)) + r⁻¹ * (A * r ^ l)) *
          ENNReal.ofReal (((E * r) ^ n) ^ (1 / 2 : ℝ)) * ENNReal.ofReal r) *
          V ^ (1 / 2 : ℝ) * C.M2 m s H y ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ ∫⁻ y in D2 C m s ρ, ENNReal.ofReal (2 * A * E ^ ((n : ℝ) / 2) *
          (2 * ρ) ^ ((n : ℝ) / 2 + l)) * V ^ (1 / 2 : ℝ) * C.M2 m s H y ^ (1 / 2 : ℝ) :=
        setLIntegral_mono' hDm hpt
    _ = ENNReal.ofReal (2 * A * E ^ ((n : ℝ) / 2) * (2 * ρ) ^ ((n : ℝ) / 2 + l)) *
          V ^ (1 / 2 : ℝ) * ∫⁻ y in D2 C m s ρ, C.M2 m s H y ^ (1 / 2 : ℝ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hV))]
    _ ≤ _ := by
        gcongr
        refine (lintegral_le_sqrt_mul volume _ hDm _).trans ?_
        gcongr
        calc ∫⁻ y in D2 C m s ρ, (C.M2 m s H y ^ (1 / 2 : ℝ)) ^ 2
            = ∫⁻ y in D2 C m s ρ, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y := by
              refine setLIntegral_congr_fun hDm fun y hy => ?_
              rw [hy.2.1]
              simp only [one_pow, ENNReal.ofReal_one, one_mul]
              rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
          _ ≤ ∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y :=
              lintegral_mono_set (D2_sub_Y C m s ρ)
          _ ≤ X := hM

end LocalCalderon.Thm21.Geom.E5
