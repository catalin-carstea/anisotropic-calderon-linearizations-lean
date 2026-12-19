module
public import Proof.LocalCalderon.GreenBdBounds
import Mathlib

/-! # E1 support: the Green function against `L¹` coefficients

`|x - y|^a` with `a > -n` is integrable on balls (`e12_rpow_ball`), uniformly in the centre over
a compact set (`e12_kernel_slice`).  With (Greenbounds) this shows that `G(x,y) c(y) g(x,y)` is
integrable for `c ∈ L²_loc` and `g` continuous with compact support in `U × U`
(`e12_G_mul_integrable`), including near the diagonal. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_finrank (n : ℕ) : Module.finrank ℝ (E n) = n := by simp

theorem e12_rpow_ball (hn : 1 ≤ n) {a : ℝ} (ha : -(n : ℝ) < a) (D : ℝ) :
    IntegrableOn (fun z : E n => ‖z‖ ^ a) (Metric.ball 0 D) := by
  have : Nontrivial (E n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  rw [integrableOn_fun_norm_addHaar volume (f := fun t : ℝ => t ^ a), e12_finrank]
  rcases le_or_gt D 0 with hD | hD
  · rw [Ioo_eq_empty (not_lt.2 hD)]; exact integrableOn_empty
  · have h1 : IntegrableOn (fun y : ℝ => y ^ (a + (n - 1 : ℕ))) (Ioo 0 D) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff hD]
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn]; simp
      rw [this]; linarith
    refine h1.congr_fun (fun y hy => ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    rw [Real.rpow_add hy.1, Real.rpow_natCast, mul_comm]

theorem e12_rpow_ball_center (hn : 1 ≤ n) {a : ℝ} (ha : -(n : ℝ) < a) (y : E n) (D : ℝ) :
    IntegrableOn (fun x : E n => ‖x - y‖ ^ a) (Metric.ball y D) ∧
      ∫ x in Metric.ball y D, ‖x - y‖ ^ a = ∫ z in Metric.ball (0 : E n) D, ‖z‖ ^ a := by
  have hmp : MeasurePreserving (fun x : E n => x - y) volume volume :=
    measurePreserving_sub_right volume y
  have hemb : MeasurableEmbedding (fun x : E n => x - y) :=
    (Homeomorph.subRight y).measurableEmbedding
  have hpre : (fun x : E n => x - y) ⁻¹' Metric.ball 0 D = Metric.ball y D := by
    ext x; simp [dist_eq_norm]
  constructor
  · have := (hmp.integrableOn_comp_preimage hemb (f := fun z : E n => ‖z‖ ^ a)
      (s := Metric.ball 0 D)).2 (e12_rpow_ball hn ha D)
    rwa [hpre] at this
  · have := hmp.setIntegral_preimage_emb hemb (fun z : E n => ‖z‖ ^ a) (Metric.ball 0 D)
    rwa [hpre] at this

/-- Uniform integrability of `|x - y|^a` over a compact set. -/
theorem e12_kernel_slice (hn : 1 ≤ n) {a : ℝ} (ha : -(n : ℝ) < a) {K : Set (E n)}
    (hK : IsCompact K) : ∃ M : ℝ, ∀ y ∈ K,
      IntegrableOn (fun x : E n => ‖x - y‖ ^ a) K ∧ ∫ x in K, ‖x - y‖ ^ a ≤ M := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨∫ z in Metric.ball (0 : E n) (2 * R + 1), ‖z‖ ^ a, fun y hy => ?_⟩
  have hsub : K ⊆ Metric.ball y (2 * R + 1) := by
    intro x hx
    have h1 := hR hx; have h2 := hR hy
    simp only [Metric.mem_closedBall, dist_zero_right] at h1 h2
    simp only [Metric.mem_ball, dist_eq_norm]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ < 2 * R + 1 := by linarith
  obtain ⟨hI, hE⟩ := e12_rpow_ball_center hn ha y (2 * R + 1)
  refine ⟨hI.mono_set hsub, ?_⟩
  rw [← hE]
  exact setIntegral_mono_set hI (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)
    (Eventually.of_forall hsub)

theorem e12_diagonal_null (hn : 1 ≤ n) : (volume : Measure (P n)) (diagonal (E n)) = 0 := by
  have : Nontrivial (E n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  rw [show (volume : Measure (P n)) = (volume : Measure (E n)).prod volume from rfl,
    Measure.measure_prod_null isClosed_diagonal.measurableSet]
  refine Eventually.of_forall fun x => ?_
  have : Prod.mk x ⁻¹' diagonal (E n) = {x} := by ext y; simp [eq_comm]
  simp [this]

theorem e12_ae_offDiag (hn : 1 ≤ n) : ∀ᵐ p : P n, p.1 ≠ p.2 := by
  have := e12_diagonal_null hn
  rw [← compl_mem_ae_iff] at this
  filter_upwards [this] with p hp using hp

/-- **(b)** `G(x,y) c(y) g(x,y)` is integrable. -/
theorem e12_G_mul_integrable (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {G : P n → ℂ} (hG : GreenKernel L U G) {c : E n → ℂ} (hc : L2Loc (U : Set (E n)) c)
    {g : P n → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ (U : Set (E n)) ×ˢ (U : Set (E n))) :
    Integrable (fun p => G p * (c p.2 * g p)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨G', hG'eq, hG'c, hbd⟩ := greenBounds hn hL hG
  set T := tsupport g
  have hT : IsCompact T := hgc
  set K₁ : Set (E n) := Prod.fst '' T ∪ Prod.snd '' T
  have hK₁ : IsCompact K₁ := (hT.image continuous_fst).union (hT.image continuous_snd)
  have hK₁U : K₁ ⊆ U := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (hgU hp).1
    · exact (hgU hp).2
  obtain ⟨CG, hCG⟩ := hbd K₁ hK₁U hK₁
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hgc
  set a : ℝ := 2 * alpha n - n
  have ha : -(n : ℝ) < a := by
    have : 0 < alpha n := by unfold alpha; split_ifs <;> norm_num
    simp only [a]; linarith
  obtain ⟨M, hM⟩ := e12_kernel_slice hn1 ha hK₁
  -- the coefficient, localized
  set c' : E n → ℂ := K₁.indicator c
  have hcK : IntegrableOn c K₁ := by
    have : IsFiniteMeasure (volume.restrict K₁) :=
      isFiniteMeasure_restrict.2 hK₁.measure_lt_top.ne
    exact (hc K₁ hK₁U hK₁).integrable (by norm_num)
  have hc' : Integrable c' := (integrable_indicator_iff hK₁.measurableSet).2 hcK
  have hcg : ∀ p : P n, c p.2 * g p = c' p.2 * g p := by
    intro p
    by_cases hp : g p = 0
    · simp [hp]
    · have : p.2 ∈ K₁ := Or.inr ⟨p, subset_tsupport g hp, rfl⟩
      simp [c', this]
  -- measurability of `G' g`
  set V : Set (P n) := ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag
  have hV : IsOpen V := (U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl
  have hGg : AEStronglyMeasurable (fun p => G' p * g p) := by
    have h1 : AEStronglyMeasurable (V.indicator fun p => G' p * g p) :=
      (aestronglyMeasurable_indicator_iff hV.measurableSet).2
        ((hG'c.continuousOn.mul hg.continuousOn).aestronglyMeasurable hV.measurableSet)
    refine h1.congr ?_
    filter_upwards [e12_ae_offDiag hn1] with p hp
    by_cases hpV : p ∈ V
    · simp [hpV]
    · have : g p = 0 := by
        by_contra h
        exact hpV ⟨hgU (subset_tsupport g h), hp⟩
      simp [hpV, this]
  have hc2 : AEStronglyMeasurable (fun p : P n => c' p.2) := by
    have := hc'.1.comp_snd (μ := (volume : Measure (E n))); exact this
  have hmeas : AEStronglyMeasurable (fun p : P n => G' p * (c' p.2 * g p)) := by
    refine (hGg.mul hc2).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]; ring
  -- the dominating function
  set h₀ : P n → ℝ := fun p => ‖p.1 - p.2‖ ^ a * (K₁.indicator (fun _ => (1 : ℝ)) p.1 * ‖c' p.2‖)
  have hh₀m : AEStronglyMeasurable h₀ := by
    have h1 : Measurable fun p : P n => ‖p.1 - p.2‖ ^ a :=
      ((measurable_fst.sub measurable_snd).norm).pow_const a
    have h2 : Measurable fun p : P n => K₁.indicator (fun _ => (1 : ℝ)) p.1 :=
      (measurable_const.indicator hK₁.measurableSet).comp measurable_fst
    exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul hc2.norm)
  have hh₀ : Integrable h₀ := by
    rw [show (volume : Measure (P n)) = (volume : Measure (E n)).prod volume from rfl] at hh₀m ⊢
    rw [integrable_prod_iff' hh₀m]
    constructor
    · refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ K₁
      · have := ((hM y hy).1.integrable_indicator hK₁.measurableSet).mul_const ‖c' y‖
        refine this.congr (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ K₁ <;> simp [h₀, hx, indicator]
      · have : c' y = 0 := by simp [c', hy]
        simp [h₀, this]
    · refine Integrable.mono' (hc'.norm.const_mul |M|)
        (hh₀m.norm.prod_swap.integral_prod_right') (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ K₁
      · have e : ∫ x, ‖h₀ (x, y)‖ = (∫ x in K₁, ‖x - y‖ ^ a) * ‖c' y‖ := by
          rw [← integral_mul_const, ← integral_indicator hK₁.measurableSet]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ K₁
          · simp [h₀, hx, indicator, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) a)]
          · simp [h₀, hx, indicator]
        rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (setIntegral_nonneg hK₁.measurableSet fun x _ => Real.rpow_nonneg (norm_nonneg _) a)
          (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right ((hM y hy).2.trans (le_abs_self M)) (norm_nonneg _)
      · have : c' y = 0 := by simp [c', hy]
        simp [h₀, this]
  have hdom : ∀ᵐ p : P n, ‖G' p * (c' p.2 * g p)‖ ≤ (|CG| * |Mg|) * h₀ p := by
    filter_upwards [e12_ae_offDiag hn1] with p hp
    by_cases hgp : g p = 0
    · simp only [hgp, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) a)
          (mul_nonneg (by unfold indicator; split_ifs <;> norm_num) (norm_nonneg _)))
    · have hT' : p ∈ T := subset_tsupport g hgp
      have h1 : p.1 ∈ K₁ := Or.inl ⟨p, hT', rfl⟩
      have h2 : p.2 ∈ K₁ := Or.inr ⟨p, hT', rfl⟩
      have hb := hCG p.1 h1 p.2 h2 hp
      have hG1 : ‖G' p‖ ≤ |CG| * ‖p.1 - p.2‖ ^ a := by
        have : ‖G' (p.1, p.2)‖ ≤ CG * ‖p.1 - p.2‖ ^ (2 * alpha n - n) :=
          le_trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hb
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg (norm_nonneg _) _))
      have hg1 : ‖g p‖ ≤ |Mg| := (hMg p).trans (le_abs_self _)
      simp only [h₀, h1, indicator, ite_true, one_mul, norm_mul]
      calc ‖G' p‖ * (‖c' p.2‖ * ‖g p‖) ≤ (|CG| * ‖p.1 - p.2‖ ^ a) * (‖c' p.2‖ * |Mg|) := by
            gcongr
        _ = _ := by ring
  have hint' : Integrable (fun p : P n => G' p * (c' p.2 * g p)) :=
    Integrable.mono' (hh₀.const_mul _) hmeas hdom
  refine hint'.congr ?_
  have hae := (ae_restrict_iff' ((U.isOpen.prod U.isOpen).measurableSet)).1 hG'eq
  filter_upwards [hae] with p hp
  rw [hcg p]
  by_cases hgp : g p = 0
  · simp [hgp]
  · rw [hp (hgU (subset_tsupport g hgp))]

end LocalCalderon.Thm21.E12
