module
public import Proof.LocalCalderon.ENodeE3MassB
public import Proof.LocalCalderon.ENodeE3Support
import Proof.LocalCalderon.Thm21CrossEnergy
import Mathlib

/-! E3 mass, components (d) and (f): the second moment is `L²_loc` and vanishes near `W`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- `G β` is measurable when `β` lives in `Ω × Ω`. -/
theorem e3_aesm_Gbeta (S : Setting n) {β : P n → ℂ} (hGm : AEStronglyMeasurable S.G
      (volume.restrict ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)))))
    (hβm : AEStronglyMeasurable β volume)
    (hβΩ : ∀ p, β p ≠ 0 → p ∈ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) :
    AEStronglyMeasurable (fun p => S.G p * β p) volume := by
  have hΩm : MeasurableSet ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))) :=
    S.C.Ω.isOpen.measurableSet.prod S.C.Ω.isOpen.measurableSet
  have e : (fun p => S.G p * β p) =
      ((S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))).indicator (fun p => S.G p * β p) := by
    funext p
    by_cases hp : p ∈ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n))
    · simp [hp]
    · have : β p = 0 := by by_contra hb; exact hp (hβΩ p hb)
      simp [hp, this]
  rw [e]
  exact (aestronglyMeasurable_indicator_iff hΩm).2 (hGm.mul hβm.restrict)

/-- The Green part of the second moment is globally `L²`. -/
theorem e3_green_beta_l2 (hn : 2 ≤ n) (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {Kc T : Set (E n)}
    (hKc : IsCompact Kc) (hKcΩ : Kc ⊆ S.C.Ω) (hT : IsCompact T) (hTΩ : T ⊆ S.C.Ω)
    (hTY : T ⊆ interior S.C.Y) {β : P n → ℂ}
    (hβ0 : ∀ p, β p ≠ 0 → p.1 ∈ Kc ∧ p.2 ∈ T) {M : ℝ} (hM0 : 0 ≤ M)
    (hβM : ∀ p, ‖β p‖ ≤ M * e3cn c2 c1 c0 p.2) (hβm : AEStronglyMeasurable β volume) :
    MemLp (fun x => ∫ y in interior S.C.Y, S.G (x, y) * β (x, y)) 2 volume := by
  obtain ⟨A, hA, hGm, -, hop, -⟩ :=
    e3_green_pack hn S.adm₁ S.green (hKc.union hT) (union_subset hKcΩ hTΩ)
  have hGβ := e3_aesm_Gbeta S hGm hβm fun p hp => ⟨hKcΩ (hβ0 p hp).1, hTΩ (hβ0 p hp).2⟩
  have e : ∀ x, ∫ y in interior S.C.Y, S.G (x, y) * β (x, y) = ∫ y, S.G (x, y) * β (x, y) :=
    fun x => setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have : β (x, y) = 0 := by
        by_contra hb; exact hy (hTY (hβ0 _ hb).2)
      simp [this]
  simp only [e]
  have hm : AEStronglyMeasurable (fun x => ∫ y, S.G (x, y) * β (x, y)) volume :=
    AEStronglyMeasurable.integral_prod_right' (μ := volume) (ν := volume)
      (f := fun p => S.G p * β p) hGβ
  have h1 : ∫⁻ x, ‖∫ y, S.G (x, y) * β (x, y)‖ₑ ^ 2 ≤
      ∫⁻ x, (∫⁻ y, ‖S.G (x, y)‖ₑ * ‖β (x, y)‖ₑ) ^ 2 := by
    refine lintegral_mono fun x => ?_
    gcongr ?_ ^ 2
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun y => ?_
    rw [eNorm_mul]
  have h2 := e3_gt_op hKc.measurableSet hT.measurableSet subset_union_left subset_union_right hop
      (e3_cn_memLp S hB hT hTΩ).aestronglyMeasurable.aemeasurable hβ0 hβM
  refine e3_memLp_iff_lint hm (ne_top_of_le_ne_top ?_ (h1.trans h2))
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hA)
    (e3_lint_sq_real ((e3_cn_memLp S hB hT hTΩ).const_mul M)
      fun y => mul_nonneg hM0 (e3_cn_nonneg y))

/-- The cut-off solution `χ u`. -/
theorem e3_chiu (S : Setting n) {u : E n → ℂ} (hu : ContinuousOn u S.C.Ω) :
    Continuous (fun y => (S.C.χ y : ℂ) * u y) ∧ HasCompactSupport (fun y => (S.C.χ y : ℂ) * u y) ∧
      tsupport (fun y => (S.C.χ y : ℂ) * u y) ⊆ tsupport S.C.χ := by
  have hχY : tsupport S.C.χ ⊆ S.C.Ω := fun y hy =>
    S.C.Y_sub_Ω (interior_subset (S.C.χ_supp hy))
  have hχc : HasCompactSupport S.C.χ :=
    IsCompact.of_isClosed_subset S.C.Y_compact (isClosed_tsupport _)
      (S.C.χ_supp.trans interior_subset)
  refine ⟨e3_cont_cutoff S.C.χ_smooth.continuous S.C.Ω.isOpen hχY hu,
    (hχc.comp_left Complex.ofReal_zero).mul_right, ?_⟩
  exact (tsupport_mul_subset_left).trans (tsupport_comp_subset Complex.ofReal_zero _)

theorem e3_chiu_smooth (S : Setting n) {u : E n → ℂ} (hu : ContDiffOn ℝ ∞ u S.C.Ω) :
    ContDiff ℝ ∞ (fun y => (S.C.χ y : ℂ) * u y) := by
  have hχY : tsupport S.C.χ ⊆ S.C.Ω := fun y hy =>
    S.C.Y_sub_Ω (interior_subset (S.C.χ_supp hy))
  have h := Cross.contDiff_mul_of_tsub S.C.Ω.isOpen hu
    (Complex.ofRealCLM.contDiff.comp S.C.χ_smooth)
    ((tsupport_comp_subset Complex.ofReal_zero _).trans hχY)
  convert h using 1
  funext y; simp [mul_comm]

/-- The `β` data of `χ u`, in both branches. -/
theorem e3_beta_chiu (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R) {Kc : Set (E n)} (hKc : IsCompact Kc)
    (hKcΩ : Kc ⊆ S.C.Ω)
    (hnear : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ Kc)
    {u : E n → ℂ} (hu : ContinuousOn u S.C.Ω)
    (hbr : ContDiffOn ℝ ∞ u S.C.Ω ∨ ∃ b0 : E n → ℂ, ∀ φ y, S.B φ y = b0 y * φ y) :
    (∀ p ∉ e3Z S.C m s Kc (tsupport fun y => (S.C.χ y : ℂ) * u y),
      e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * u y) p = 0) ∧
    (∃ M, 0 ≤ M ∧ ∀ p, ‖e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * u y) p‖ ≤
      M * e3cn c2 c1 c0 p.2) ∧
    AEStronglyMeasurable (e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * u y)) volume := by
  obtain ⟨hc, hcc, hct⟩ := e3_chiu S hu
  rcases hbr with hsm | ⟨b0, hmul⟩
  · exact e3_beta_smooth S hB θ₀ m s hcut hsmall hKc hKcΩ hnear (e3_chiu_smooth S hsm) hcc
      (hct.trans S.C.χ_supp)
  · exact e3_beta_mul S hB hmul θ₀ m s hcut hsmall hKc hKcΩ hnear hc hcc (hct.trans S.C.χ_supp)

theorem e3_mom2_eq (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (R₂ : P n → ℂ)
    (u : E n → ℂ) :
    S.mom2 θ₀ m s R₂ u = fun x => (∫ y, R₂ (x, y) * u y) -
      ∫ y in interior S.C.Y, S.G (x, y) * e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * u y) (x, y) := by
  funext x
  simp only [Setting.mom2, e3β, e3F, mul_assoc]

/-- **E3 mass, component (d)**. -/
theorem e3_mass_d (hn : 2 ≤ n) (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (u : E n → ℂ) (hu : ContinuousOn u S.C.Ω)
    (hbr : ContDiffOn ℝ ∞ u S.C.Ω ∨ ∃ b0 : E n → ℂ, ∀ φ y, S.B φ y = b0 y * φ y) :
    L2Loc S.C.Y₀ (S.mom2 θ₀ m s R₂ u) := by
  intro A hAY hA
  have h1 := e3_mom2c_l2 S θ₀ m s Cc H R₁ R₂ h hsmall u hu A hAY hA
  obtain ⟨Kc, hKc, hKcΩc, hnear⟩ := S.C.near_collar
  have hKcΩ : Kc ⊆ S.C.Ω := hKcΩc.trans S.C.Ωc_sub
  have hnear' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ Kc :=
    fun y hy x hx => (hnear y hy x hx).1
  obtain ⟨-, hcc, hct⟩ := e3_chiu S hu
  set T := tsupport fun y => (S.C.χ y : ℂ) * u y
  have hTY : T ⊆ interior S.C.Y := hct.trans S.C.χ_supp
  have hTΩ : T ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hTY hy))
  obtain ⟨hβ0, ⟨M, hM0, hβM⟩, hβm⟩ :=
    e3_beta_chiu S hB θ₀ m s hcut hsmall hKc hKcΩ hnear' hu hbr
  have hβ0' : ∀ p, e3β S θ₀ m s (fun y => (S.C.χ y : ℂ) * u y) p ≠ 0 → p.1 ∈ Kc ∧ p.2 ∈ T :=
    fun p hp => by
      by_contra hc; exact hp (hβ0 p fun hz => hc ⟨hz.1.1, hz.1.2⟩)
  have h2 := e3_green_beta_l2 hn S hB hKc hKcΩ hcc hTΩ hTY hβ0' hM0 hβM hβm
  rw [e3_mom2_eq]
  exact h1.sub (h2.restrict A)

/-- **E3 mass, component (f)**: the second moment vanishes on a ball in `Y₀ ∩ W`. -/
theorem e3_mass_f (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (u : E n → ℂ) (hu : ContinuousOn u S.C.Ω)
    (hbr : ContDiffOn ℝ ∞ u S.C.Ω ∨ ∃ b0 : E n → ℂ, ∀ φ y, S.B φ y = b0 y * φ y) :
    ∃ b : E n, ∃ ρb > (0 : ℝ), Metric.ball b ρb ⊆ S.C.Y₀ ∩ S.C.W ∧
      ∀ x ∈ Metric.ball b ρb, S.mom2 θ₀ m s R₂ u x = 0 := by
  rcases hbr with hsm | ⟨b0, hmul⟩
  swap
  · exact e3_mom2_vanishes_mul S θ₀ m s Cc H R₁ R₂ h hsmall c2 c1 c0 b0 hB hmul u
  obtain ⟨b, ρ, hρ, hb, hnW⟩ := S.C.near_W
  refine ⟨b, ρ, hρ, hb, fun x hx => ?_⟩
  have hxΩ : x ∈ S.C.Ω := S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hb hx).1))
  have h1 : ∫ y, R₂ (x, y) * u y = 0 := by
    have : ∀ y, R₂ (x, y) = 0 := fun y => by
      by_contra hn
      obtain ⟨hy, hyW, -, hd⟩ := h.2.1 (x, y) hn
      exact hyW (hnW x hx y (e3_lt_two_R S.C m s hsmall (interior_subset hy) hd))
    simp [this]
  obtain ⟨-, hcc, hct⟩ := e3_chiu S hu
  set φ := fun y => (S.C.χ y : ℂ) * u y with hφdef
  set T := tsupport φ
  have hTY : T ⊆ interior S.C.Y := hct.trans S.C.χ_supp
  set g := fun y => e3F S.C θ₀ m s φ (x, y) with hgdef
  have hφs := e3_chiu_smooth S hsm
  have hg : ContDiff ℝ ∞ g :=
    (e3F_contDiff S.C θ₀ m s hcut hφs hTY).comp (contDiff_const.prodMk contDiff_id)
  set Cl := (fun y : E n => ((x, y) : P n)) ⁻¹' e3Z S.C m s {x} T
  have hCl : IsClosed Cl := (e3_Z_compact S.C m s isCompact_singleton
    (singleton_subset_iff.2 hxΩ) hcc (hTY.trans interior_subset)).isClosed.preimage
    (continuous_const.prodMk continuous_id)
  have hgCl : tsupport g ⊆ Cl := closure_minimal (fun y hy => by
    have h1' : (1 - (S.C.cut θ₀ m s (x, y) : ℂ)) ≠ 0 := left_ne_zero_of_mul hy
    have h2' : φ y ≠ 0 := right_ne_zero_of_mul hy
    exact ⟨⟨rfl, subset_tsupport _ h2'⟩, (e3_cut_ne S.C θ₀ m s h1').le⟩) hCl
  have hgW : tsupport g ⊆ S.C.W := fun y hy => by
    obtain ⟨⟨-, hyT⟩, hd⟩ := hgCl hy
    exact hnW x hx y (e3_lt_two_R S.C m s hsmall (interior_subset (hTY hyT)) hd)
  have hβg : ∀ y, e3β S θ₀ m s φ (x, y) = S.B g y := fun y => rfl
  have hz : ∀ y ∉ tsupport g, e3β S θ₀ m s φ (x, y) = 0 := fun y hy' => by
    have hev : g =ᶠ[𝓝 y] 0 := Cross.ev_zero_of_notMem hy'
    have e1 : ∀ i, d1 g i y = 0 := fun i => PU.d1_eq_zero_of_eventuallyEq hev i
    have e2 : ∀ i k, d2 g i k y = 0 := fun i k => PU.d2_eq_zero_of_eventuallyEq hev i k
    rw [hβg, hB.1 g hg y]
    simp [e1, e2, image_eq_zero_of_notMem_tsupport hy']
  have hon : ∀ᵐ y ∂(volume.restrict S.C.W), e3β S θ₀ m s φ (x, y) = 0 := by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun k => hB.2.2.2.2.1 i k,
      eventually_all.2 fun i => hB.2.2.2.2.2.1 i, hB.2.2.2.2.2.2] with y e2 e1 e0
    rw [hβg, hB.1 g hg y]
    simp only [Pi.zero_apply] at e2 e1 e0
    simp [e2, e1, e0]
  have h2 : ∫ y in interior S.C.Y, S.G (x, y) * e3β S θ₀ m s φ (x, y) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have : e3β S θ₀ m s φ (x, y) = 0 := by
          by_contra hne
          by_cases hyg : y ∈ tsupport g
          · exact hy (hTY (hgCl hyg).1.2)
          · exact hne (hz y hyg)
        simp [this]),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S.C.W) (fun y hy => by
        simp [hz y fun h' => hy (hgW h')])]
    exact integral_eq_zero_of_ae (by filter_upwards [hon] with y hy; simp [hy])
  rw [e3_mom2_eq]
  simp only
  rw [h1, h2, sub_zero]

end LocalCalderon.Thm21.Geom
