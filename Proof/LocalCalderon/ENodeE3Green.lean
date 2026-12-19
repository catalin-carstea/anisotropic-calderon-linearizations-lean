module
public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.GreenBdAlpha
import Proof.LocalCalderon.GreenBdBounds
import Mathlib

/-! Green kernel estimates for E3: null diagonal, row/column bounds and Schur tests. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem e3_alpha_pos : 0 < alpha n := by
  unfold alpha; split_ifs <;> norm_num

theorem e3_nontrivial (hn : 1 ≤ n) : Nontrivial (E n) := by
  have : 0 < Module.finrank ℝ (E n) := by simp; omega
  exact Module.nontrivial_of_finrank_pos this

/-- The diagonal of `E n × E n` is null. -/
theorem e3_diag_null (hn : 1 ≤ n) : (volume : Measure (P n)) (diagonal (E n)) = 0 := by
  have : Nontrivial (E n) := by
    have : 0 < Module.finrank ℝ (E n) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  rw [show (volume : Measure (P n)) = (volume : Measure (E n)).prod volume from rfl,
    Measure.prod_apply measurableSet_diagonal]
  have : ∀ x : E n, (volume : Measure (E n)) (Prod.mk x ⁻¹' diagonal (E n)) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' diagonal (E n) = {x} := by ext y; simp [eq_comm]
    rw [this, measure_singleton]
  simp [this]

/-- A function continuous off the diagonal on `U × U` is a.e. strongly measurable there. -/
theorem e3_aesm_offDiag (hn : 1 ≤ n) {U : Set (E n)} (hU : IsOpen U) {F : P n → ℂ}
    (hF : ContinuousOn F ((U ×ˢ U) ∩ offDiag)) :
    AEStronglyMeasurable F (volume.restrict (U ×ˢ U)) := by
  have hm : MeasurableSet ((U ×ˢ U) ∩ (offDiag : Set (P n))) :=
    (hU.prod hU).measurableSet.inter measurableSet_diagonal.compl
  have h1 := hF.aestronglyMeasurable (μ := volume) hm
  have heq : (volume : Measure (P n)).restrict ((U ×ˢ U) ∩ (offDiag : Set (P n))) =
      volume.restrict (U ×ˢ U) := by
    apply Measure.restrict_congr_set
    have : (U ×ˢ U) ∩ (offDiag : Set (P n)) = (U ×ˢ U) \ diagonal (E n) := by
      ext p; simp [offDiag, and_assoc]
    rw [this]
    exact sdiff_null_ae_eq_self (e3_diag_null hn)
  rwa [heq] at h1

/-- `∫_{B(0,ρ)} C |z|^β < ∞` for `β > -n`. -/
theorem e3_rpow_ball_finite (hn : 1 ≤ n) {C β ρ : ℝ} (hβ : -(n : ℝ) < β) :
    ∫⁻ z in Metric.ball (0 : E n) ρ, ENNReal.ofReal (C * ‖z‖ ^ β) < ⊤ := by
  have hd : 1 ≤ Module.finrank ℝ (E n) := by simp; omega
  have hint : IntegrableOn (fun z : E n => C * ‖z‖ ^ β) (Metric.ball 0 ρ) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := |C|) (α := -β) hd ?_ ?_ ?_
    · simp; linarith
    · refine ae_of_all _ fun z => ?_
      rw [neg_neg, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    · exact (measurable_const.mul (measurable_norm.pow_const β)).aestronglyMeasurable
  have := hint.hasFiniteIntegral
  refine lt_of_le_of_lt ?_ this
  exact lintegral_mono fun z => by
    rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- Translation of a set lintegral over a ball. -/
theorem e3_lintegral_ball_translate (f : E n → ℝ≥0∞) (x : E n) (ρ : ℝ) :
    ∫⁻ y in Metric.ball x ρ, f (y - x) = ∫⁻ z in Metric.ball (0 : E n) ρ, f z := by
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
    ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  have : (Metric.ball x ρ).indicator (fun y => f (y - x)) =
      fun y => (Metric.ball (0 : E n) ρ).indicator f (y - x) := by
    ext y
    by_cases hy : y ∈ Metric.ball x ρ
    · have : y - x ∈ Metric.ball (0 : E n) ρ := by simpa [dist_eq_norm] using hy
      simp [hy, this]
    · have : y - x ∉ Metric.ball (0 : E n) ρ := by simpa [dist_eq_norm] using hy
      simp [hy, this]
  rw [this, lintegral_sub_right_eq_self (fun z => (Metric.ball (0 : E n) ρ).indicator f z) x]

/-- Uniform row and column `L¹` bounds for a Green kernel on a compact set. -/
theorem e3_green_rows (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {G : P n → ℂ} (hG : GreenKernel L U G) {K : Set (E n)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      AEStronglyMeasurable G (volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))) ∧
      (∀ᵐ x ∂(volume.restrict K), ∫⁻ y in K, ‖G (x, y)‖ₑ ≤ A) ∧
      (∀ᵐ y ∂(volume.restrict K), ∫⁻ x in K, ‖G (x, y)‖ₑ ≤ A) := by
  have hn1 : 1 ≤ n := by omega
  have := e3_nontrivial hn1
  obtain ⟨G', hG'eq, hG'c, hbd⟩ := greenBounds hn hL hG
  obtain ⟨C, hC⟩ := hbd K hKU hK
  set β : ℝ := 2 * alpha n - n with hβdef
  have hβ : -(n : ℝ) < β := by have := e3_alpha_pos (n := n); rw [hβdef]; linarith
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : E n)
  set ρ : ℝ := 2 * R
  have hρ : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ < ρ := by
    intro x hx y hy
    have h1 := hR hx; have h2 := hR hy
    rw [Metric.mem_ball, dist_zero_right] at h1 h2
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le _ _
      _ < ρ := by simp only [ρ]; linarith
  set A : ℝ≥0∞ := ∫⁻ z in Metric.ball (0 : E n) ρ, ENNReal.ofReal (C * ‖z‖ ^ β)
  have hA : A ≠ ⊤ := (e3_rpow_ball_finite hn1 hβ).ne
  have hpt : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ‖G' (x, y)‖ₑ ≤ ENNReal.ofReal (C * ‖y - x‖ ^ β) := by
    intro x hx y hy hxy
    have h := hC x hx y hy hxy
    rw [← ofReal_norm, norm_sub_rev]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [norm_nonneg (x - y), norm_nonneg (fderiv ℝ G' (x, y))]
  have hrow : ∀ x ∈ K, ∫⁻ y in K, ‖G' (x, y)‖ₑ ≤ A := by
    intro x hx
    have hne : ∀ᵐ y ∂(volume.restrict K), y ≠ x :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton x))
    calc ∫⁻ y in K, ‖G' (x, y)‖ₑ ≤ ∫⁻ y in K, ENNReal.ofReal (C * ‖y - x‖ ^ β) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hne, ae_restrict_mem hK.measurableSet] with y hy hyK
          exact hpt x hx y hyK (Ne.symm hy)
      _ ≤ ∫⁻ y in Metric.ball x ρ, ENNReal.ofReal (C * ‖y - x‖ ^ β) := by
          refine lintegral_mono_set fun y hy => ?_
          rw [Metric.mem_ball, dist_eq_norm]; exact hρ x hx y hy
      _ = A := e3_lintegral_ball_translate (fun z => ENNReal.ofReal (C * ‖z‖ ^ β)) x ρ
  have hcol : ∀ y ∈ K, ∫⁻ x in K, ‖G' (x, y)‖ₑ ≤ A := by
    intro y hy
    have hne : ∀ᵐ x ∂(volume.restrict K), x ≠ y :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y))
    calc ∫⁻ x in K, ‖G' (x, y)‖ₑ ≤ ∫⁻ x in K, ENNReal.ofReal (C * ‖x - y‖ ^ β) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hne, ae_restrict_mem hK.measurableSet] with x hx hxK
          rw [norm_sub_rev]
          exact hpt x hxK y hy hx
      _ ≤ ∫⁻ x in Metric.ball y ρ, ENNReal.ofReal (C * ‖x - y‖ ^ β) := by
          refine lintegral_mono_set fun x hx => ?_
          rw [Metric.mem_ball, dist_eq_norm]; exact hρ y hy x hx
      _ = A := e3_lintegral_ball_translate (fun z => ENNReal.ofReal (C * ‖z‖ ^ β)) y ρ
  -- transfer to `G`
  have hKK : volume.restrict (K ×ˢ K) = (volume.restrict K).prod (volume.restrict K) := by
    rw [Measure.prod_restrict]; rfl
  have hae : G' =ᵐ[(volume.restrict K).prod (volume.restrict K)] G := by
    rw [← hKK]
    exact ae_restrict_of_ae_restrict_of_subset (prod_mono hKU hKU) hG'eq
  have hae' : G' ∘ Prod.swap =ᵐ[(volume.restrict K).prod (volume.restrict K)] G ∘ Prod.swap :=
    (Measure.measurePreserving_swap (μ := volume.restrict K) (ν := volume.restrict K)).quasiMeasurePreserving.ae_eq_comp hae
  refine ⟨A, hA, (e3_aesm_offDiag hn1 U.isOpen hG'c.continuousOn).congr hG'eq, ?_, ?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod hae, ae_restrict_mem hK.measurableSet] with x hx hxK
    calc ∫⁻ y in K, ‖G (x, y)‖ₑ = ∫⁻ y in K, ‖G' (x, y)‖ₑ :=
          lintegral_congr_ae (hx.mono fun y hy => by simp only [hy])
      _ ≤ A := hrow x hxK
  · filter_upwards [Measure.ae_ae_of_ae_prod hae', ae_restrict_mem hK.measurableSet] with y hy hyK
    calc ∫⁻ x in K, ‖G (x, y)‖ₑ = ∫⁻ x in K, ‖G' (x, y)‖ₑ :=
          lintegral_congr_ae (hy.mono fun x hx => by
            simp only [Function.comp_apply, Prod.swap_prod_mk] at hx; simp only [hx])
      _ ≤ A := hcol y hyK

section Schur
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- Cauchy–Schwarz for lintegrals, squared form. -/
theorem e3_cs {a b : X → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ x, a x * b x ∂μ) ^ 2 ≤ (∫⁻ x, a x ^ 2 ∂μ) * ∫⁻ x, b x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two ha hb
  have h2 : ∀ f : X → ℝ≥0∞, (fun x => f x ^ (2 : ℝ)) = fun x => f x ^ 2 := fun f => by
    ext x; exact ENNReal.rpow_two (f x)
  simp only [h2] at h
  calc (∫⁻ x, a x * b x ∂μ) ^ 2 ≤
      ((∫⁻ x, a x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, b x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr; exact h
    _ = (∫⁻ x, a x ^ 2 ∂μ) * ∫⁻ x, b x ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- Schur's test, operator form. -/
theorem e3_schur_op {k : X × X → ℝ≥0∞} (hk : AEMeasurable k (μ.prod μ)) {A B : ℝ≥0∞}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, k (x, y) ∂μ ≤ A) (hcol : ∀ᵐ y ∂μ, ∫⁻ x, k (x, y) ∂μ ≤ B)
    {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ x, (∫⁻ y, k (x, y) * g y ∂μ) ^ 2 ∂μ ≤ A * B * ∫⁻ y, g y ^ 2 ∂μ := by
  set k' := hk.mk k
  have hk' : Measurable k' := hk.measurable_mk
  have hkk : k =ᵐ[μ.prod μ] k' := hk.ae_eq_mk
  have hsl : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, k (x, y) = k' (x, y) := Measure.ae_ae_of_ae_prod hkk
  have hsl' : ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, k (x, y) = k' (x, y) := by
    have := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      hkk
    exact (Measure.ae_ae_of_ae_prod this).mono fun y hy => hy.mono fun x hx => hx
  set g' := hg.mk g
  have hg' : Measurable g' := hg.measurable_mk
  have hgg : g =ᵐ[μ] g' := hg.ae_eq_mk
  have hrow' : ∀ᵐ x ∂μ, ∫⁻ y, k' (x, y) ∂μ ≤ A := by
    filter_upwards [hrow, hsl] with x hx hx'
    rwa [← lintegral_congr_ae hx']
  have hcol' : ∀ᵐ y ∂μ, ∫⁻ x, k' (x, y) ∂μ ≤ B := by
    filter_upwards [hcol, hsl'] with y hy hy'
    rwa [← lintegral_congr_ae hy']
  have hsq : ∀ f : X → ℝ≥0∞, ∀ x, (f x ^ (1 / 2 : ℝ)) ^ 2 = f x := fun f x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc ∫⁻ x, (∫⁻ y, k (x, y) * g y ∂μ) ^ 2 ∂μ
      = ∫⁻ x, (∫⁻ y, k' (x, y) * g' y ∂μ) ^ 2 ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hsl] with x hx
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hx, hgg] with y h1 h2
        rw [h1, h2]
    _ ≤ ∫⁻ x, A * ∫⁻ y, k' (x, y) * g' y ^ 2 ∂μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hrow'] with x hx
        have hm1 : Measurable fun y => k' (x, y) ^ (1 / 2 : ℝ) :=
          (hk'.comp measurable_prodMk_left).pow_const _
        have hcs := e3_cs (μ := μ) (a := fun y => k' (x, y) ^ (1 / 2 : ℝ))
          (b := fun y => k' (x, y) ^ (1 / 2 : ℝ) * g' y) hm1.aemeasurable (hm1.mul hg').aemeasurable
        have i1 : ∫⁻ y, k' (x, y) ^ (1 / 2 : ℝ) * (k' (x, y) ^ (1 / 2 : ℝ) * g' y) ∂μ =
            ∫⁻ y, k' (x, y) * g' y ∂μ := lintegral_congr fun y => by
          rw [← mul_assoc, ← sq, hsq (fun y => k' (x, y)) y]
        have i2 : ∫⁻ y, (k' (x, y) ^ (1 / 2 : ℝ)) ^ 2 ∂μ = ∫⁻ y, k' (x, y) ∂μ :=
          lintegral_congr fun y => hsq (fun y => k' (x, y)) y
        have i3 : ∫⁻ y, (k' (x, y) ^ (1 / 2 : ℝ) * g' y) ^ 2 ∂μ =
            ∫⁻ y, k' (x, y) * g' y ^ 2 ∂μ := lintegral_congr fun y => by
          rw [mul_pow, hsq (fun y => k' (x, y)) y]
        rw [i1, i2, i3] at hcs
        exact hcs.trans (by gcongr)
    _ = A * ∫⁻ y, g' y ^ 2 * ∫⁻ x, k' (x, y) ∂μ ∂μ := by
        rw [lintegral_const_mul _ ?_]
        · congr 1
          rw [lintegral_lintegral_swap ((hk'.mul ((hg'.pow_const 2).comp measurable_snd)).aemeasurable)]
          congr 1; ext y
          exact (lintegral_mul_const _ (hk'.comp measurable_prodMk_right)).trans (mul_comm _ _)
        · exact (hk'.mul ((hg'.pow_const 2).comp measurable_snd)).lintegral_prod_right'
    _ ≤ A * ∫⁻ y, g' y ^ 2 * B ∂μ := by
        gcongr A * ?_
        refine lintegral_mono_ae ?_
        filter_upwards [hcol'] with y hy
        gcongr
    _ = A * B * ∫⁻ y, g y ^ 2 ∂μ := by
        rw [lintegral_mul_const _ (hg'.pow_const 2),
          lintegral_congr_ae (hgg.mono fun y hy => by simp only [hy] : (fun y => g y ^ 2) =ᵐ[μ] fun y => g' y ^ 2)]
        ring

/-- Schur's test, bilinear form (squared). -/
theorem e3_schur_bilin {k : X × X → ℝ≥0∞} (hk : AEMeasurable k (μ.prod μ)) {A B : ℝ≥0∞}
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, k (x, y) ∂μ ≤ A) (hcol : ∀ᵐ y ∂μ, ∫⁻ x, k (x, y) ∂μ ≤ B)
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ p, k p * f p.1 * g p.2 ∂(μ.prod μ)) ^ 2 ≤
      A * B * (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ y, g y ^ 2 ∂μ := by
  set k' := hk.mk k
  have hk' : Measurable k' := hk.measurable_mk
  set f' := hf.mk f
  have hf' : Measurable f' := hf.measurable_mk
  set g' := hg.mk g
  have hg' : Measurable g' := hg.measurable_mk
  have e1 : ∫⁻ p, k p * f p.1 * g p.2 ∂(μ.prod μ) = ∫⁻ p, k' p * f' p.1 * g' p.2 ∂(μ.prod μ) := by
    refine lintegral_congr_ae ?_
    have h1 : (fun p : X × X => f p.1) =ᵐ[μ.prod μ] fun p => f' p.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp hf.ae_eq_mk
    have h2 : (fun p : X × X => g p.2) =ᵐ[μ.prod μ] fun p => g' p.2 :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hg.ae_eq_mk
    filter_upwards [hk.ae_eq_mk, h1, h2] with p a b c
    rw [a, b, c]
  have e2 : ∫⁻ x, f x ^ 2 ∂μ = ∫⁻ x, f' x ^ 2 ∂μ :=
    lintegral_congr_ae (hf.ae_eq_mk.mono fun x hx => by show f x ^ 2 = f' x ^ 2; rw [hx])
  have hop := e3_schur_op hk hrow hcol hg
  rw [e1, e2]
  rw [lintegral_prod (fun p : X × X => k' p * f' p.1 * g' p.2)
    ((hk'.mul (hf'.comp measurable_fst)).mul (hg'.comp measurable_snd)).aemeasurable]
  have e : ∀ x, ∫⁻ y, k' (x, y) * f' (x, y).1 * g' (x, y).2 ∂μ = f' x * ∫⁻ y, k' (x, y) * g' y ∂μ :=
    fun x => by
      refine (lintegral_congr fun y => ?_).trans (lintegral_const_mul (f' x)
        (f := fun y => k' (x, y) * g' y) ((hk'.comp measurable_prodMk_left).mul hg'))
      simp only; ring
  simp only [e]
  have hop' : ∫⁻ x, (∫⁻ y, k' (x, y) * g' y ∂μ) ^ 2 ∂μ ≤ A * B * ∫⁻ y, g y ^ 2 ∂μ := by
    refine le_trans (le_of_eq ?_) hop
    refine lintegral_congr_ae ?_
    have hsl : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, k (x, y) = k' (x, y) := Measure.ae_ae_of_ae_prod hk.ae_eq_mk
    filter_upwards [hsl] with x hx
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hx, hg.ae_eq_mk] with y a b
    rw [a, b]
  have hm2 : AEMeasurable (fun x => ∫⁻ y, k' (x, y) * g' y ∂μ) μ :=
    ((hk'.mul (hg'.comp measurable_snd)).lintegral_prod_right').aemeasurable
  have hcs := e3_cs hf'.aemeasurable hm2
  have e3 : ∫⁻ y, g y ^ 2 ∂μ = ∫⁻ y, g' y ^ 2 ∂μ :=
    lintegral_congr_ae (hg.ae_eq_mk.mono fun x hx => by show g x ^ 2 = g' x ^ 2; rw [hx])
  rw [e3] at hop'
  calc _ ≤ (∫⁻ x, f' x ^ 2 ∂μ) * ∫⁻ x, (∫⁻ y, k' (x, y) * g' y ∂μ) ^ 2 ∂μ := hcs
    _ ≤ (∫⁻ x, f' x ^ 2 ∂μ) * (A * B * ∫⁻ y, g' y ^ 2 ∂μ) := by gcongr
    _ = _ := by rw [e3]; ring

end Schur

/-- Packaged Green kernel estimates on a compact `K ⊆ U`. -/
theorem e3_green_pack (hn : 2 ≤ n) {L : Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {G : P n → ℂ} (hG : GreenKernel L U G) {K : Set (E n)} (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      AEStronglyMeasurable G (volume.restrict ((U : Set (E n)) ×ˢ (U : Set (E n)))) ∧
      (∀ f g : E n → ℝ≥0∞, AEMeasurable f (volume.restrict K) →
        AEMeasurable g (volume.restrict K) →
        (∫⁻ p in K ×ˢ K, ‖G p‖ₑ * f p.1 * g p.2) ^ 2 ≤
          A * A * (∫⁻ x in K, f x ^ 2) * ∫⁻ y in K, g y ^ 2) ∧
      (∀ g : E n → ℝ≥0∞, AEMeasurable g (volume.restrict K) →
        ∫⁻ x in K, (∫⁻ y in K, ‖G (x, y)‖ₑ * g y) ^ 2 ≤ A * A * ∫⁻ y in K, g y ^ 2) ∧
      (∀ g : E n → ℝ≥0∞, AEMeasurable g (volume.restrict K) →
        ∫⁻ p in K ×ˢ K, ‖G p‖ₑ * g p.2 ≤ A * ∫⁻ y in K, g y) := by
  obtain ⟨A, hA, hGm, hrow, hcol⟩ := e3_green_rows hn hL hG hK hKU
  have hKK : volume.restrict (K ×ˢ K) = (volume.restrict K).prod (volume.restrict K) := by
    rw [Measure.prod_restrict]; rfl
  have hGK : AEMeasurable (fun p => ‖G p‖ₑ) ((volume.restrict K).prod (volume.restrict K)) := by
    rw [← hKK]
    exact (hGm.mono_measure (Measure.restrict_mono (prod_mono hKU hKU) le_rfl)).enorm
  refine ⟨A, hA, hGm, ?_, ?_, ?_⟩
  · intro f g hf hg
    rw [hKK]
    exact e3_schur_bilin hGK hrow hcol hf hg
  · intro g hg
    exact e3_schur_op hGK hrow hcol hg
  · intro g hg
    set k' := hGK.mk _
    have hk' : Measurable k' := hGK.measurable_mk
    have hkk := hGK.ae_eq_mk
    have hsl' : ∀ᵐ y ∂(volume.restrict K), ∀ᵐ x ∂(volume.restrict K),
        ‖G (x, y)‖ₑ = k' (x, y) := by
      have := (Measure.measurePreserving_swap (μ := volume.restrict K)
        (ν := volume.restrict K)).quasiMeasurePreserving.ae_eq_comp hkk
      exact (Measure.ae_ae_of_ae_prod this).mono fun y hy => hy.mono fun x hx => hx
    rw [hKK]
    calc ∫⁻ p, ‖G p‖ₑ * g p.2 ∂((volume.restrict K).prod (volume.restrict K))
        = ∫⁻ p, k' p * g p.2 ∂((volume.restrict K).prod (volume.restrict K)) :=
          lintegral_congr_ae (hkk.mono fun p hp => by simp only at hp ⊢; rw [hp])
      _ = ∫⁻ y in K, ∫⁻ x in K, k' (x, y) * g y :=
          lintegral_prod_symm (fun p : P n => k' p * g p.2) (hk'.aemeasurable.mul hg.comp_snd)
      _ ≤ ∫⁻ y in K, A * g y := by
          refine lintegral_mono_ae ?_
          filter_upwards [hcol, hsl'] with y hy hy'
          rw [lintegral_mul_const (g y) (f := fun x => k' (x, y)) (hk'.comp measurable_prodMk_right)]
          have : ∫⁻ x in K, k' (x, y) = ∫⁻ x in K, ‖G (x, y)‖ₑ :=
            lintegral_congr_ae (hy'.mono fun x hx => hx.symm)
          rw [this]; gcongr
      _ = A * ∫⁻ y in K, g y := lintegral_const_mul' _ _ hA

end LocalCalderon.Thm21.Geom
