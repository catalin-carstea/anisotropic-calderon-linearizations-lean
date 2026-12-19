module
public import Proof.LocalCalderon.ENodeE3MassD
public import Proof.LocalCalderon.ENodeE3Ibp
import Proof.LocalCalderon.Thm21CrossEnergy
import Mathlib

/-! E3 mass, component (e): the second moment solves `A₁ᵀ(R₂u) = -B(χu)` on `Y₀`
(smooth branch by integration by parts; multiplication branch by `H²` approximation of `χu`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem e3_lint_ne_top_of_sq {X : ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : X ^ 2 ≤ C) : X ≠ ⊤ := by
  intro hX; rw [hX] at h; simp at h; exact hC h

theorem e3_lint_prod_le2 {Q D : Set (E n)} {F g : E n → ℂ} {Cg : ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict D))
    (hg : AEStronglyMeasurable g (volume.restrict Q)) (hgb : ∀ᵐ y ∂(volume.restrict Q), ‖g y‖ ≤ Cg) :
    ∫⁻ p in Q ×ˢ D, ‖g p.1 * F p.2‖ₑ ^ 2 ≤
      (ENNReal.ofReal Cg ^ 2 * volume Q) * ∫⁻ x in D, ‖F x‖ₑ ^ 2 := by
  rw [Cross.volume_restrict_rect]
  have e : ∀ p : P n, ‖g p.1 * F p.2‖ₑ ^ 2 = ‖g p.1‖ₑ ^ 2 * ‖F p.2‖ₑ ^ 2 := fun p => by
    rw [eNorm_mul, mul_pow]
  simp only [e]
  rw [lintegral_prod_mul (hg.eNorm.pow_const 2) (hF.eNorm.pow_const 2)]
  gcongr
  calc ∫⁻ y in Q, ‖g y‖ₑ ^ 2 ≤ ∫⁻ y in Q, ENNReal.ofReal Cg ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgb] with y hy
        gcongr
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy
    _ = ENNReal.ofReal Cg ^ 2 * volume Q := by
        rw [setLIntegral_const]

/-- Limit of `∫ R(p) g(p.1) f_k(p.2)` along `L²` convergence of `f_k`. -/
theorem e3_lim_prod2 {R : P n → ℂ} {Q D : Set (E n)}
    (hQ : IsCompact Q) {W : Set (P n)} (hW : W ⊆ Q ×ˢ D)
    (hR : MemLp R 2 (volume.restrict W)) {g : E n → ℂ} {Cg : ℝ}
    (hg : AEStronglyMeasurable g volume) (hgb : ∀ᵐ y ∂(volume : Measure (E n)), ‖g y‖ ≤ Cg)
    (hsupp : ∀ p : P n, R p ≠ 0 → g p.1 ≠ 0 → p ∈ W)
    {f : ℕ → E n → ℂ} {f₀ : E n → ℂ} (hf : ∀ k, MemLp (f k) 2 (volume.restrict D))
    (hf₀ : MemLp f₀ 2 (volume.restrict D))
    (hlim : Tendsto (fun k => ∫⁻ x in D, ‖f k x - f₀ x‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ p, R p * (g p.1 * f k p.2)) atTop
      (𝓝 (∫ p, R p * (g p.1 * f₀ p.2))) := by
  have hrw : ∀ F : E n → ℂ, ∫ p, R p * (g p.1 * F p.2) = ∫ p in W, R p * (g p.1 * F p.2) := by
    intro F
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro p hp
    by_cases hR0 : R p = 0
    · simp [hR0]
    by_cases hg0 : g p.1 = 0
    · simp [hg0]
    exact absurd (hsupp p hR0 hg0) hp
  simp only [hrw]
  have hQf : volume Q ≠ ⊤ := hQ.measure_lt_top.ne
  have hgQ : AEStronglyMeasurable g (volume.restrict Q) := hg.restrict
  have hgbQ : ∀ᵐ y ∂(volume.restrict Q), ‖g y‖ ≤ Cg := ae_restrict_of_ae hgb
  have hWle : volume.restrict W ≤ volume.restrict (Q ×ˢ D) := Measure.restrict_mono hW le_rfl
  have hfg : ∀ F : E n → ℂ, AEStronglyMeasurable F (volume.restrict D) →
      AEStronglyMeasurable (fun p : P n => g p.1 * F p.2) (volume.restrict (Q ×ˢ D)) := by
    intro F hF
    rw [Cross.volume_restrict_rect]
    exact hgQ.comp_fst.mul hF.comp_snd
  have hbound : ∀ F : E n → ℂ, AEStronglyMeasurable F (volume.restrict D) →
      ∫⁻ p in W, ‖g p.1 * F p.2‖ₑ ^ 2 ≤
        (ENNReal.ofReal Cg ^ 2 * volume Q) * ∫⁻ x in D, ‖F x‖ₑ ^ 2 := fun F hF =>
    (lintegral_mono' hWle le_rfl).trans (e3_lint_prod_le2 hF hgQ hgbQ)
  have hmem : ∀ F : E n → ℂ, MemLp F 2 (volume.restrict D) →
      MemLp (fun p : P n => g p.1 * F p.2) 2 (volume.restrict W) := by
    intro F hF
    refine e3_memLp_iff_lint ((hfg F hF.aestronglyMeasurable).mono_measure hWle) ?_
    refine ne_top_of_le_ne_top ?_ (hbound F hF.aestronglyMeasurable)
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hQf) ?_
    rw [e3_lint_sq hF.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hF.eLpNorm_ne_top
  refine e3_tendsto_pair' hR (fun k => hmem _ (hf k)) (hmem _ hf₀) ?_
  have h2 : Tendsto (fun k => (ENNReal.ofReal Cg ^ 2 * volume Q) *
      ∫⁻ x in D, ‖f k x - f₀ x‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.mul_ne_top (by simp) hQf))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) ?_
  intro k
  have := hbound (fun x => f k x - f₀ x)
    ((hf k).aestronglyMeasurable.sub hf₀.aestronglyMeasurable)
  refine le_trans (le_of_eq ?_) this
  refine lintegral_congr fun p => ?_
  simp only [mul_sub]

/-- Integrability of the Green term. -/
theorem e3_int_Gab (hn : 2 ≤ n) (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {Kc T : Set (E n)}
    (hKc : IsCompact Kc) (hKcΩ : Kc ⊆ S.C.Ω) (hT : IsCompact T) (hTΩ : T ⊆ S.C.Ω)
    {β : P n → ℂ} (hβsupp : ∀ p, β p ≠ 0 → p.1 ∈ Kc ∧ p.2 ∈ T) {M : ℝ} (hM0 : 0 ≤ M)
    (hβM : ∀ p, ‖β p‖ ≤ M * e3cn c2 c1 c0 p.2) (hβm : AEStronglyMeasurable β volume)
    {a : E n → ℂ} (ham : AEStronglyMeasurable a volume) (haL : MemLp a 2 (volume.restrict Kc)) :
    Integrable (fun p : P n => S.G p * (a p.1 * β p)) := by
  obtain ⟨A, hA, hGm, hbil, -, -⟩ :=
    e3_green_pack hn S.adm₁ S.green (hKc.union hT) (union_subset hKcΩ hTΩ)
  have hcn := e3_cn_memLp S hB hT hTΩ
  have hGβ := e3_aesm_Gbeta S hGm hβm fun p hp =>
    ⟨hKcΩ (hβsupp p hp).1, hTΩ (hβsupp p hp).2⟩
  refine ⟨(ham.comp_fst.mul hGβ).congr (ae_of_all _ fun p => by
    simp only [Pi.mul_apply]; ring), ?_⟩
  have hb := e3_gt_bilin (hKc.union hT).measurableSet hKc.measurableSet hT.measurableSet
    subset_union_left subset_union_right hbil hcn.aestronglyMeasurable.aemeasurable
    hβsupp hβM (a := a) ham.restrict
  have hfin : A * A * (∫⁻ x in Kc, ‖a x‖ₑ ^ 2) *
      ∫⁻ y in T, ENNReal.ofReal (M * e3cn c2 c1 c0 y) ^ 2 ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hA) ?_)
      (e3_lint_sq_real (hcn.const_mul M) fun y => mul_nonneg hM0 (e3_cn_nonneg y))
    rw [e3_lint_sq ham.restrict]
    exact ENNReal.pow_ne_top haL.eLpNorm_ne_top
  have := e3_lint_ne_top_of_sq hfin hb
  refine lt_top_iff_ne_top.2 (ne_top_of_le_ne_top this (le_of_eq ?_))
  refine lintegral_congr fun p => ?_
  rw [eNorm_mul, eNorm_mul, mul_assoc]

/-- Column bound for the Green term with an essentially bounded `a`. -/
theorem e3_gt_col {G : P n → ℂ} {A : ℝ≥0∞} {K K₁ K₂ : Set (E n)} (hKm : MeasurableSet K)
    (hK₂m : MeasurableSet K₂) (h1 : K₁ ⊆ K) (h2 : K₂ ⊆ K)
    (hcol : ∀ g : E n → ℝ≥0∞, AEMeasurable g (volume.restrict K) →
      ∫⁻ p in K ×ˢ K, ‖G p‖ₑ * g p.2 ≤ A * ∫⁻ y in K, g y)
    {a : E n → ℂ} {Ca : ℝ} (ha : ∀ᵐ x ∂(volume : Measure (E n)), ‖a x‖ ≤ Ca)
    {γ : P n → ℂ} (hγsupp : ∀ p, γ p ≠ 0 → p.1 ∈ K₁ ∧ p.2 ∈ K₂) {g : E n → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict K₂)) (hγg : ∀ p, ‖γ p‖ₑ ≤ g p.2) :
    ∫⁻ p, ‖G p‖ₑ * ‖a p.1‖ₑ * ‖γ p‖ₑ ≤ ENNReal.ofReal Ca * (A * ∫⁻ y in K₂, g y) := by
  set g' := K₂.indicator g
  have hg' : AEMeasurable g' (volume.restrict K) := e3_aem_indicator hK₂m hg
  have ha' : ∀ᵐ p ∂(volume : Measure (P n)), ‖a p.1‖ ≤ Ca :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (E n)))
      (ν := (volume : Measure (E n)))).ae ha
  calc ∫⁻ p, ‖G p‖ₑ * ‖a p.1‖ₑ * ‖γ p‖ₑ
      ≤ ∫⁻ p, (K ×ˢ K).indicator (fun p => ENNReal.ofReal Ca * (‖G p‖ₑ * g' p.2)) p := by
        refine lintegral_mono_ae ?_
        filter_upwards [ha'] with p hp
        by_cases hγ : γ p = 0
        · simp [hγ]
        obtain ⟨hp1, hp2⟩ := hγsupp p hγ
        have hpK : p ∈ K ×ˢ K := ⟨h1 hp1, h2 hp2⟩
        rw [indicator_of_mem hpK]
        simp only [g', indicator_of_mem hp2]
        have e1 : ‖a p.1‖ₑ ≤ ENNReal.ofReal Ca := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hp
        calc ‖G p‖ₑ * ‖a p.1‖ₑ * ‖γ p‖ₑ ≤ ‖G p‖ₑ * ENNReal.ofReal Ca * g p.2 := by
              gcongr
              exact hγg p
          _ = _ := by ring
    _ = ENNReal.ofReal Ca * ∫⁻ p in K ×ˢ K, ‖G p‖ₑ * g' p.2 := by
        rw [lintegral_indicator (hKm.prod hKm), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal Ca * (A * ∫⁻ y in K, g' y) := by gcongr; exact hcol g' hg'
    _ = _ := by
        rw [lintegral_indicator hK₂m, Measure.restrict_restrict hK₂m, inter_eq_left.2 h2]

theorem e3_step_bdd {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) : ∃ Mθ : ℝ, ∀ u, |θ₀ u| ≤ Mθ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (2 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hθ.1.continuous.continuousOn
  refine ⟨max M 1, fun u => ?_⟩
  by_cases h2 : u ≤ 2
  · rw [hθ.2.1 u h2]; simp
  by_cases h3 : 3 ≤ u
  · rw [hθ.2.2 u h3]; simp
  push_neg at h2 h3
  exact (hM u ⟨h2.le, h3.le⟩).trans (le_max_left _ _)

theorem e3_one_sub_cut_bdd (C : Collar n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (m : ℕ) (s : ℝ) :
    ∃ Mθ : ℝ, 0 ≤ Mθ ∧ ∀ p : P n, ‖1 - (C.cut θ₀ m s p : ℂ)‖ ≤ Mθ := by
  obtain ⟨M, hM⟩ := e3_step_bdd hθ
  refine ⟨1 + max M 1, by positivity, fun p => ?_⟩
  have hc : |C.cut θ₀ m s p| ≤ max M 1 := by
    unfold Collar.cut
    split_ifs
    · exact (hM _).trans (le_max_left _ _)
    · simp
  calc ‖1 - (C.cut θ₀ m s p : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖(C.cut θ₀ m s p : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 + max M 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; simp only [norm_one]; linarith

/-- The second moment paired with `A₁ᵀψ`, as an integral over the product. -/
theorem e3_mom2_pair (hn : 2 ≤ n) (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (u : E n → ℂ) (hu : ContinuousOn u S.C.Ω)
    (hbr : ContDiffOn ℝ ∞ u S.C.Ω ∨ ∃ b0 : E n → ℂ, ∀ φ y, S.B φ y = b0 y * φ y)
    (ψ : E n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψY : tsupport ψ ⊆ S.C.Y₀) :
    ∫ x, S.mom2 θ₀ m s R₂ u x * S.L₁.appT ψ x =
      (∫ p, R₂ p * (S.L₁.appT ψ p.1 * ((S.C.χ p.2 : ℂ) * u p.2))) -
      ∫ p in {p : P n | p.2 ∈ interior S.C.Y},
        S.G p * (S.L₁.appT ψ p.1 * e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * u y) p) := by
  obtain ⟨Kc, hKc, hKcΩc, hnear⟩ := S.C.near_collar
  have hKcΩ : Kc ⊆ S.C.Ω := hKcΩc.trans S.C.Ωc_sub
  have hnear' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ Kc :=
    fun y hy x hx => (hnear y hy x hx).1
  obtain ⟨hφcont, hcc, hct⟩ := e3_chiu S hu
  set φ := fun y => (S.C.χ y : ℂ) * u y with hφdef
  set T := tsupport φ
  have hTY : T ⊆ interior S.C.Y := hct.trans S.C.χ_supp
  have hTΩ : T ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hTY hy))
  have hψΩ : tsupport ψ ⊆ S.C.Ω := fun x hx =>
    S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hψY hx)))
  have hΩo : IsOpen (S.C.Ω : Set (E n)) := S.C.Ω.isOpen
  have gT := Cross.goodOp_appT S.adm₁ hΩo
  have hψT : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ, hψc, hψΩ⟩
  set a := S.L₁.appT ψ with ha_def
  have ham : AEStronglyMeasurable a volume := gT.meas ψ hψT
  have ha0 : ∀ x ∉ tsupport ψ, a x = 0 := gT.zero ψ hψT
  set Z := e3Z S.C m s Kc T with hZdef
  have hZc : IsCompact Z := e3_Z_compact S.C m s hKc hKcΩ hcc (hTY.trans interior_subset)
  have hZT : Z ⊆ S.C.innerTube := e3_Z_tube S.C m s hTY hsmall
  obtain ⟨Cφ, hCφ⟩ := hφcont.bounded_above_of_compact_support hcc
  -- first term
  have hint1 : Integrable (fun p : P n => R₂ p * (a p.1 * φ p.2)) :=
    e3_integrable_prod (D := Kc) hcc (W := Z) inter_subset_left (h.2.2.2.1 Z hZT hZc)
      hφcont.aestronglyMeasurable (Cg := Cφ) (ae_of_all _ hCφ)
      (fun p hR hg => by
        obtain ⟨hy, -, -, hd⟩ := h.2.1 p hR
        have hlt := e3_lt_two_R S.C m s hsmall (interior_subset hy) hd
        rw [S.C.enode_ed_symm] at hlt
        exact ⟨⟨hnear' p.2 (interior_subset hy) p.1 hlt, subset_tsupport _ hg⟩, hd⟩)
      (e3_memLp_cpt gT hψT hKc)
  have hP : ∀ x, ∫ y, R₂ (x, y) * (a x * φ y) = a x * ∫ y, R₂ (x, y) * u y := fun x => by
    rw [← integral_const_mul]
    congr 1; funext y
    by_cases hx : x ∈ tsupport ψ
    · by_cases hR : R₂ (x, y) = 0
      · simp [hR]
      obtain ⟨hy, -, -, hd⟩ := h.2.1 (x, y) hR
      have hlt := e3_lt_two_R S.C m s hsmall (interior_subset hy) hd
      have h1 : S.C.χ y = 1 := S.C.near_one x (hψY hx) y hlt
      simp only [φ, h1]; push_cast; ring
    · simp [ha0 x hx]
  -- second term
  obtain ⟨A, hA, hGm, hbil, -, -⟩ :=
    e3_green_pack hn S.adm₁ S.green (hKc.union hcc) (union_subset hKcΩ hTΩ)
  obtain ⟨hβ0, ⟨M, hM0, hβM⟩, hβm⟩ :=
    e3_beta_chiu S hB θ₀ m s hcut hsmall hKc hKcΩ hnear' hu hbr
  set β := e3β S θ₀ m s φ
  have hβsupp : ∀ p, β p ≠ 0 → p.1 ∈ Kc ∧ p.2 ∈ T := fun p hp => by
    by_contra hc; exact hp (hβ0 p fun hz => hc ⟨hz.1.1, hz.1.2⟩)
  have hcn := e3_cn_memLp S hB hcc hTΩ
  have hGβ := e3_aesm_Gbeta S hGm hβm fun p hp =>
    ⟨hKcΩ (hβsupp p hp).1, hTΩ (hβsupp p hp).2⟩
  have hint2 : Integrable (fun p : P n => S.G p * (a p.1 * β p)) := by
    refine ⟨(ham.comp_fst.mul hGβ).congr (ae_of_all _ fun p => by
      simp only [Pi.mul_apply]; ring), ?_⟩
    have hb := e3_gt_bilin (hKc.union hcc).measurableSet hKc.measurableSet hcc.measurableSet
      subset_union_left subset_union_right hbil hcn.aestronglyMeasurable.aemeasurable
      hβsupp hβM (a := a) ham.restrict
    have hfin : A * A * (∫⁻ x in Kc, ‖a x‖ₑ ^ 2) *
        ∫⁻ y in T, ENNReal.ofReal (M * e3cn c2 c1 c0 y) ^ 2 ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hA) ?_)
        (e3_lint_sq_real (hcn.const_mul M) fun y => mul_nonneg hM0 (e3_cn_nonneg y))
      rw [e3_lint_sq ham.restrict]
      exact ENNReal.pow_ne_top (e3_memLp_cpt gT hψT hKc).eLpNorm_ne_top
    have := e3_lint_ne_top_of_sq hfin hb
    refine lt_top_iff_ne_top.2 (ne_top_of_le_ne_top this (le_of_eq ?_))
    refine lintegral_congr fun p => ?_
    rw [eNorm_mul, eNorm_mul, mul_assoc]
  have hβY : ∀ x y, y ∉ interior S.C.Y → β (x, y) = 0 := fun x y hy => by
    by_contra hb; exact hy (hTY (hβsupp _ hb).2)
  have hQ : ∀ x, ∫ y, S.G (x, y) * (a x * β (x, y)) =
      a x * ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) := fun x => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp [hβY x y hy]),
      ← integral_const_mul]
    congr 1; funext y; ring
  have hT2 : ∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (a p.1 * β p) =
      ∫ x, a x * ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
      simp [hβY p.1 p.2 hp])]
    refine (integral_prod _ hint2).trans ?_
    congr 1; funext x; exact hQ x
  have hT1 : ∫ p, R₂ p * (a p.1 * φ p.2) = ∫ x, a x * ∫ y, R₂ (x, y) * u y := by
    refine (integral_prod _ hint1).trans ?_
    congr 1; funext x; exact hP x
  have hi1 : Integrable fun x => a x * ∫ y, R₂ (x, y) * u y :=
    hint1.integral_prod_left.congr (ae_of_all _ fun x => hP x)
  have hi2 : Integrable fun x => a x * ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) :=
    hint2.integral_prod_left.congr (ae_of_all _ fun x => hQ x)
  rw [hT1, hT2, ← integral_sub hi1 hi2, e3_mom2_eq]
  congr 1; funext x; ring

theorem e3_inY_beta (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφY : tsupport φ ⊆ interior S.C.Y) (a : E n → ℂ)
    (p : P n) :
    inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * (a q.1 * φ q.2)) p =
      a p.1 * e3β S θ₀ m s φ p := by
  have hg : ContDiff ℝ ∞ (fun y => e3F S.C θ₀ m s φ (p.1, y)) :=
    (e3F_contDiff S.C θ₀ m s hcut hφ hφY).comp (contDiff_const.prodMk contDiff_id)
  have := e3_B_cmul S hB hg (a p.1) p.2
  simp only [inY, e3β]
  rw [← this]
  congr 1; funext y; simp only [e3F]; ring

/-- **E3 mass, component (e)**, smooth branch. -/
theorem e3_mass_e_smooth (hn : 2 ≤ n) (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂) (hI : S.Inner θ₀ m s H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (u : E n → ℂ) (hu : ContDiffOn ℝ ∞ u S.C.Ω) (hus : S.Sol u)
    (ψ : E n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψY : tsupport ψ ⊆ S.C.Y₀) :
    ∫ x, S.mom2 θ₀ m s R₂ u x * S.L₁.appT ψ x =
      -∫ x, ψ x * S.B (fun y => (S.C.χ y : ℂ) * u y) x := by
  have hΩo : IsOpen (S.C.Ω : Set (E n)) := S.C.Ω.isOpen
  have hu0 : ContinuousOn u S.C.Ω := hu.continuousOn
  rw [e3_mom2_pair hn S θ₀ m s Cc H R₁ R₂ h hsmall hcut hB u hu0 (Or.inl hu) ψ hψ hψc hψY]
  obtain ⟨-, hcc, hct⟩ := e3_chiu S hu0
  have hTY := hct.trans S.C.χ_supp
  have hφs := e3_chiu_smooth S hu
  have hψΩ : tsupport ψ ⊆ S.C.Ω := fun x hx =>
    S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hψY hx)))
  have hInn := hI.1 ψ (fun y => (S.C.χ y : ℂ) * u y) hψ hψc hψΩ hφs hcc hTY
  simp only [Setting.R2pair, e3_inY_beta S hB θ₀ m s hcut hφs hTY] at hInn
  have hz := e3_app_zero S.L₂ hΩo S.adm₂ hu (fun φ hφ hφc hφs => hus φ hφ hφc hφs)
  have hz' : ∀ᵐ p ∂(volume : Measure (P n)), p.2 ∈ S.C.Ω → S.L₂.app u p.2 = 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (E n)))
      (ν := (volume : Measure (E n)))).ae hz
  have hT3 : ∫ p, R₁ p * (ψ p.1 * S.L₂.app (fun y => (S.C.χ y : ℂ) * u y) p.2) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz'] with p hp
    by_cases hR : R₁ p = 0
    · simp [hR]
    by_cases hψp : ψ p.1 = 0
    · simp [hψp]
    obtain ⟨hy, -, -, hd⟩ := h.1 p hR
    have hx1 : p.1 ∈ tsupport ψ := subset_tsupport _ hψp
    have hlt := e3_lt_two_R S.C m s hsmall (interior_subset hy) hd
    have hO : IsOpen {y : E n | S.C.ed p.1 y < ENNReal.ofReal (2 * S.C.R)} :=
      (S.C.enode_ed_isOpen_lt _).preimage (continuous_const.prodMk continuous_id)
    have hev : (fun y => (S.C.χ y : ℂ) * u y) =ᶠ[𝓝 p.2] u :=
      Filter.eventually_of_mem (hO.mem_nhds hlt) fun y hy => by
        simp [S.C.near_one p.1 (hψY hx1) y hy]
    rw [e3_app_local_eq S.L₂ hev, hp (S.C.Y_sub_Ω (interior_subset hy))]
    simp
  linear_combination hInn + hT3


/-- **E3 mass, component (e)**, multiplication branch. -/
theorem e3_mass_e_mul (hn : 2 ≤ n) (S : Setting n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (m : ℕ)
    (s Cc : ℝ) (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hI : S.Inner θ₀ m s H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (b0 : E n → ℂ) (hmul : ∀ φ y, S.B φ y = b0 y * φ y)
    (u : E n → ℂ) (hu : ContinuousOn u S.C.Ω) (hus : S.Sol u)
    (ψ : E n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψY : tsupport ψ ⊆ S.C.Y₀) :
    ∫ x, S.mom2 θ₀ m s R₂ u x * S.L₁.appT ψ x =
      -∫ x, ψ x * S.B (fun y => (S.C.χ y : ℂ) * u y) x := by
  rw [e3_mom2_pair hn S θ₀ m s Cc H R₁ R₂ h hsmall hcut hB u hu (Or.inr ⟨b0, hmul⟩) ψ hψ hψc hψY]
  have hb0c : b0 = c0 := funext (e3_b0_eq S hB hmul)
  subst b0
  obtain ⟨Kc, hKc, hKcΩc, hnear⟩ := S.C.near_collar
  have hKcΩ : Kc ⊆ S.C.Ω := hKcΩc.trans S.C.Ωc_sub
  have hnear' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ Kc :=
    fun y hy x hx => (hnear y hy x hx).1
  have hΩo : IsOpen (S.C.Ω : Set (E n)) := S.C.Ω.isOpen
  set T := tsupport S.C.χ with hTdef
  have hTY : T ⊆ interior S.C.Y := S.C.χ_supp
  have hTΩ : T ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hTY hy))
  have hχc : HasCompactSupport S.C.χ :=
    IsCompact.of_isClosed_subset S.C.Y_compact (isClosed_tsupport _)
      (S.C.χ_supp.trans interior_subset)
  have hTc : IsCompact T := hχc
  have hψΩ : tsupport ψ ⊆ S.C.Ω := fun x hx =>
    S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hψY hx)))
  have hψT : Cross.TestFn (S.C.Ω : Set (E n)) ψ := ⟨hψ, hψc, hψΩ⟩
  have gT := Cross.goodOp_appT S.adm₁ hΩo
  have gA := Cross.goodOp_app S.adm₂ hΩo
  set a := S.L₁.appT ψ with ha_def
  have ham : AEStronglyMeasurable a volume := gT.meas ψ hψT
  have ha0 : ∀ x ∉ tsupport ψ, a x = 0 := gT.zero ψ hψT
  obtain ⟨Ca, hCa⟩ := gT.bdd ψ hψT
  obtain ⟨hχuc, hχucc, hχut⟩ := e3_chiu S hu
  set w := fun y => (S.C.χ y : ℂ) * u y with hwdef
  have hwL : MemLp w 2 volume := hχuc.memLp_of_hasCompactSupport hχucc
  -- the approximation
  set V : Set (E n) := ⋃ x ∈ S.C.Y₀, {y | S.C.ed x y < ENNReal.ofReal (2 * S.C.R)} with hVdef
  have hV : IsOpen V := isOpen_biUnion fun x _ =>
    (S.C.enode_ed_isOpen_lt _).preimage (continuous_const.prodMk continuous_id)
  have hVχ : ∀ y ∈ V, S.C.χ y = 1 := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
    exact S.C.near_one x hx y hxy
  have hw : VeryWeakSol S.L₂ S.C.Ω u (fun _ => 0) := by
    refine ⟨fun K hKU hK => e3_memLp_contOn hu hK hKU, fun φ hφ hφc hφΩ => ?_⟩
    rw [hus φ hφ hφc hφΩ]; simp
  obtain ⟨φ, hφs, hφt, hφlim, hφL⟩ :=
    e3_h2_approx S.L₂ S.C.Ω S.adm₂ u hw S.C.χ S.C.χ_smooth hχc hTΩ V hV hVχ
  have hφc : ∀ k, HasCompactSupport (φ k) := fun k =>
    IsCompact.of_isClosed_subset hχc (isClosed_tsupport _) (hφt k)
  have hφY : ∀ k, tsupport (φ k) ⊆ interior S.C.Y := fun k => (hφt k).trans hTY
  have hφT : ∀ k, Cross.TestFn (S.C.Ω : Set (E n)) (φ k) := fun k =>
    ⟨hφs k, hφc k, (hφt k).trans hTΩ⟩
  have hφL2 : ∀ k, MemLp (φ k) 2 volume := fun k =>
    (hφs k).continuous.memLp_of_hasCompactSupport (hφc k)
  have hsq : ∀ D : Set (E n),
      Tendsto (fun k => ∫⁻ x in D, ‖φ k x - w x‖ₑ ^ 2) atTop (𝓝 0) := fun D => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (e3_tendsto_sq hφlim)
      (fun _ => bot_le) fun k => ?_
    calc ∫⁻ x in D, ‖φ k x - w x‖ₑ ^ 2 ≤ ∫⁻ x, ‖φ k x - w x‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
      _ = _ := e3_lint_sq ((hφL2 k).aestronglyMeasurable.sub hwL.aestronglyMeasurable)
  have hnrm : ∀ D : Set (E n),
      Tendsto (fun k => eLpNorm (fun x => φ k x - w x) 2 (volume.restrict D)) atTop (𝓝 0) :=
    fun D => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφlim
      (fun _ => bot_le) fun k => eLpNorm_mono_measure _ Measure.restrict_le_self
  -- geometry: where `R(p) a(p.1) ≠ 0`
  have hχ1 : ∀ p : P n, p.1 ∈ tsupport ψ → p.2 ∈ S.C.Y →
      S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2) → S.C.χ p.2 = 1 := fun p hx hy hd =>
    S.C.near_one p.1 (hψY hx) p.2 (e3_lt_two_R S.C m s hsmall hy hd)
  have hpT : ∀ p : P n, p.1 ∈ tsupport ψ → p.2 ∈ S.C.Y →
      S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2) → p.2 ∈ T := fun p hx hy hd =>
    subset_tsupport _ (by rw [Function.mem_support, hχ1 p hx hy hd]; norm_num)
  -- first limit
  have hZ1c := e3_Z_compact S.C m s hKc hKcΩ hTc (hTY.trans interior_subset)
  have hZ1t := e3_Z_tube S.C m s (D := Kc) hTY hsmall
  have hL1 : Tendsto (fun k => ∫ p, R₂ p * (a p.1 * φ k p.2)) atTop
      (𝓝 (∫ p, R₂ p * (a p.1 * w p.2))) :=
    e3_lim_prod2 (Q := Kc) (D := T) hKc (W := e3Z S.C m s Kc T) inter_subset_left
      (h.2.2.2.1 _ hZ1t hZ1c) ham hCa
      (fun p hR hg => by
        have hx : p.1 ∈ tsupport ψ := by by_contra hc; exact hg (ha0 _ hc)
        obtain ⟨hy, -, -, hd⟩ := h.2.1 p hR
        have hlt := e3_lt_two_R S.C m s hsmall (interior_subset hy) hd
        rw [S.C.enode_ed_symm] at hlt
        exact ⟨⟨hnear' p.2 (interior_subset hy) p.1 hlt,
          hpT p hx (interior_subset hy) hd⟩, hd⟩)
      (fun k => (hφL2 k).restrict T) (hwL.restrict T) (hsq T)
  -- fourth limit (`R₁` term)
  obtain ⟨Cψ, hCψ⟩ := hψ.continuous.bounded_above_of_compact_support hψc
  have hZ4c := e3_Z_compact S.C m s hψc hψΩ hTc (hTY.trans interior_subset)
  have hZ4t := e3_Z_tube S.C m s (D := tsupport ψ) hTY hsmall
  have hL4 : Tendsto (fun k => ∫ p, R₁ p * (ψ p.1 * S.L₂.app (φ k) p.2)) atTop (𝓝 0) := by
    have := e3_lim_prod2 (Q := tsupport ψ) (D := V ∩ T) hψc
      (W := e3Z S.C m s (tsupport ψ) T)
      (fun p hp => ⟨hp.1.1, mem_iUnion₂.2 ⟨p.1, hψY hp.1.1,
        e3_lt_two_R S.C m s hsmall (interior_subset (hTY hp.1.2)) hp.2⟩, hp.1.2⟩)
      (h.2.2.1 _ hZ4t hZ4c) hψ.continuous.aestronglyMeasurable (ae_of_all _ hCψ)
      (fun p hR hg => by
        have hx : p.1 ∈ tsupport ψ := subset_tsupport _ hg
        obtain ⟨hy, -, -, hd⟩ := h.1 p hR
        exact ⟨⟨hx, hpT p hx (interior_subset hy) hd⟩, hd⟩)
      (f := fun k => S.L₂.app (φ k)) (f₀ := 0)
      (fun k => (e3_memLp_cpt gA (hφT k) hTc).mono_measure
        (Measure.restrict_mono inter_subset_right le_rfl))
      MemLp.zero
      (by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (e3_tendsto_sq hφL) (fun _ => bot_le) fun k => ?_
        calc ∫⁻ x in V ∩ T, ‖S.L₂.app (φ k) x - (0 : E n → ℂ) x‖ₑ ^ 2
            ≤ ∫⁻ x in V, ‖S.L₂.app (φ k) x‖ₑ ^ 2 := by
              simp only [Pi.zero_apply, sub_zero]
              exact lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
          _ = _ := e3_lint_sq ((gA.meas _ (hφT k)).restrict))
    simpa using this
  -- third limit (`B` term)
  have hc0T : MemLp c0 2 (volume.restrict T) := hB.2.2.2.1 T hTΩ hTc
  have hc0ψ : MemLp c0 2 (volume.restrict (tsupport ψ)) := hB.2.2.2.1 _ hψΩ hψc
  have hψc0 : MemLp (fun x => ψ x * c0 x) 2 (volume.restrict (tsupport ψ)) :=
    hc0ψ.of_le_mul (c := Cψ) (hψ.continuous.aestronglyMeasurable.restrict.mul
      hc0ψ.aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hCψ x) (norm_nonneg _))
  have hB3 : ∀ f : E n → ℂ, ∫ x, ψ x * S.B f x = ∫ x in tsupport ψ, (ψ x * c0 x) * f x :=
    fun f => by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])]
      congr 1; funext x; rw [hmul]; ring
  have hL3 : Tendsto (fun k => ∫ x, ψ x * S.B (φ k) x) atTop
      (𝓝 (∫ x, ψ x * S.B w x)) := by
    simp only [hB3]
    exact e3_tendsto_pair hψc0 (fun k => (hφL2 k).restrict _) (hwL.restrict _) (hnrm _)
  -- second limit (Green term)
  obtain ⟨A, hA, hGm, hbil, -, hcol⟩ :=
    e3_green_pack hn S.adm₁ S.green (hKc.union hTc) (union_subset hKcΩ hTΩ)
  obtain ⟨Mθ, hMθ0, hMθ⟩ := e3_one_sub_cut_bdd S.C hθ m s
  have hβe : ∀ f : E n → ℂ, ∀ p : P n,
      e3β S θ₀ m s f p = c0 p.2 * ((1 - (S.C.cut θ₀ m s p : ℂ)) * f p.2) := fun f p => by
    simp only [e3β, hmul, e3F]
  have hint : ∀ f : E n → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ T →
      Integrable (fun p : P n => S.G p * (a p.1 * e3β S θ₀ m s f p)) := by
    intro f hf hfc hfT
    obtain ⟨hβ0, ⟨M, hM0, hβM⟩, hβm⟩ := e3_beta_mul S hB hmul θ₀ m s hcut hsmall hKc hKcΩ
      hnear' hf hfc (hfT.trans hTY)
    exact e3_int_Gab hn S hB hKc hKcΩ hfc (hfT.trans hTΩ)
      (fun p hp => by
        by_contra hc; exact hp (hβ0 p fun hz => hc ⟨hz.1.1, hz.1.2⟩)) hM0 hβM hβm ham
      (e3_memLp_cpt gT hψT hKc)
  have hL2 : Tendsto (fun k => ∫ p in {p : P n | p.2 ∈ interior S.C.Y},
      S.G p * (a p.1 * e3β S θ₀ m s (φ k) p)) atTop
      (𝓝 (∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (a p.1 * e3β S θ₀ m s w p))) := by
    have hCfin : ENNReal.ofReal Ca * (A * (ENNReal.ofReal Mθ * eLpNorm c0 2 (volume.restrict T)))
        ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top hA (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc0T.eLpNorm_ne_top))
    refine e3_tendsto_of_enorm_le hCfin (fun k => ?_) (hnrm T)
    have i1 := (hint (φ k) (hφs k).continuous (hφc k) (hφt k)).integrableOn
      (s := {p : P n | p.2 ∈ interior S.C.Y})
    have i2 := (hint w hχuc hχucc hχut).integrableOn (s := {p : P n | p.2 ∈ interior S.C.Y})
    rw [← integral_sub i1 i2]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((setLIntegral_le_lintegral _ _).trans ?_)
    set γ : P n → ℂ := fun p => e3β S θ₀ m s (φ k) p - e3β S θ₀ m s w p
    have hγ : ∀ p, γ p = c0 p.2 * ((1 - (S.C.cut θ₀ m s p : ℂ)) * (φ k p.2 - w p.2)) :=
      fun p => by simp only [γ, hβe]; ring
    have hdiffT : ∀ y, φ k y - w y ≠ 0 → y ∈ T := fun y hy => by
      by_contra hc
      apply hy
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hc (hφt k h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hc (hχut h')), sub_zero]
    have hγsupp : ∀ p, γ p ≠ 0 → p.1 ∈ Kc ∧ p.2 ∈ T := fun p hp => by
      rw [hγ] at hp
      have h1 : (1 - (S.C.cut θ₀ m s p : ℂ)) ≠ 0 := fun h0 => hp (by simp [h0])
      have h2 : φ k p.2 - w p.2 ≠ 0 := fun h0 => hp (by simp [h0])
      have hy := hdiffT _ h2
      have hlt := e3_lt_two_R S.C m s hsmall (interior_subset (hTY hy)) (e3_cut_ne S.C θ₀ m s h1).le
      rw [S.C.enode_ed_symm] at hlt
      exact ⟨hnear' p.2 (interior_subset (hTY hy)) p.1 hlt, hy⟩
    set g : E n → ℝ≥0∞ := fun y => ENNReal.ofReal Mθ * (‖c0 y‖ₑ * ‖φ k y - w y‖ₑ)
    have hgm : AEMeasurable g (volume.restrict T) :=
      (hc0T.aestronglyMeasurable.eNorm.mul
        ((hφL2 k).aestronglyMeasurable.sub hwL.aestronglyMeasurable).restrict.eNorm).const_mul _
    have hγg : ∀ p, ‖γ p‖ₑ ≤ g p.2 := fun p => by
      rw [hγ, eNorm_mul, eNorm_mul]
      have : ‖1 - (S.C.cut θ₀ m s p : ℂ)‖ₑ ≤ ENNReal.ofReal Mθ := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hMθ p)
      calc ‖c0 p.2‖ₑ * (‖1 - (S.C.cut θ₀ m s p : ℂ)‖ₑ * ‖φ k p.2 - w p.2‖ₑ)
          ≤ ‖c0 p.2‖ₑ * (ENNReal.ofReal Mθ * ‖φ k p.2 - w p.2‖ₑ) := by gcongr
        _ = g p.2 := by simp only [g]; ring
    have hcolb := e3_gt_col (hKc.union hTc).measurableSet hTc.measurableSet subset_union_left
      subset_union_right hcol hCa hγsupp hgm hγg
    have hho := e3_holder2 (μ := volume.restrict T) hc0T.aestronglyMeasurable
      ((hφL2 k).aestronglyMeasurable.sub hwL.aestronglyMeasurable).restrict
    calc ∫⁻ p, ‖S.G p * (a p.1 * e3β S θ₀ m s (φ k) p) -
          S.G p * (a p.1 * e3β S θ₀ m s w p)‖ₑ
        = ∫⁻ p, ‖S.G p‖ₑ * ‖a p.1‖ₑ * ‖γ p‖ₑ := by
          refine lintegral_congr fun p => ?_
          rw [← mul_sub, ← mul_sub, eNorm_mul, eNorm_mul, mul_assoc]
      _ ≤ ENNReal.ofReal Ca * (A * ∫⁻ y in T, g y) := hcolb
      _ ≤ ENNReal.ofReal Ca * (A * (ENNReal.ofReal Mθ *
            (eLpNorm c0 2 (volume.restrict T) *
              eLpNorm (fun x => φ k x - w x) 2 (volume.restrict T)))) := by
          gcongr
          simp only [g]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          gcongr
          exact hho
      _ = _ := by ring
  -- pass to the limit in the inner identity
  have hk : ∀ k, (∫ p, R₂ p * (a p.1 * φ k p.2)) -
      (∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (a p.1 * e3β S θ₀ m s (φ k) p)) -
      ∫ p, R₁ p * (ψ p.1 * S.L₂.app (φ k) p.2) = -∫ x, ψ x * S.B (φ k) x := fun k => by
    have hInn := hI.1 ψ (φ k) hψ hψc hψΩ (hφs k) (hφc k) (hφY k)
    simp only [Setting.R2pair, e3_inY_beta S hB θ₀ m s hcut (hφs k) (hφY k)] at hInn
    exact hInn
  have hlimL := (hL1.sub hL2).sub hL4
  have hlimR := hL3.neg
  rw [show (fun k => -∫ x, ψ x * S.B (φ k) x) = fun k => (∫ p, R₂ p * (a p.1 * φ k p.2)) -
      (∫ p in {p : P n | p.2 ∈ interior S.C.Y}, S.G p * (a p.1 * e3β S θ₀ m s (φ k) p)) -
      ∫ p, R₁ p * (ψ p.1 * S.L₂.app (φ k) p.2) from funext fun k => (hk k).symm] at hlimR
  have := tendsto_nhds_unique hlimL hlimR
  rw [sub_zero] at this
  exact this

end LocalCalderon.Thm21.Geom
