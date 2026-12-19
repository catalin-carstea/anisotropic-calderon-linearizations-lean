module
public import Proof.LocalCalderon.ENodeE3Lim
public import Proof.LocalCalderon.ENodeE3Slice
public import Proof.LocalCalderon.ENodeE3H2
public import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.Thm21CrossEnergy
import Mathlib

/-! E3 mass, component (b): `A₂ᵀ(R₁ᵀv) = Bᵀv`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem e3_lint_sq_real {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : MemLp f 2 μ) (h0 : ∀ x, 0 ≤ f x) : ∫⁻ x, ENNReal.ofReal (f x) ^ 2 ∂μ ≠ ⊤ := by
  have e : ∀ x, ENNReal.ofReal (f x) = ‖f x‖ₑ := fun x => (Real.enorm_eq_ofReal (h0 x)).symm
  simp only [e]
  have : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hf.aestronglyMeasurable, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [this]
  exact ENNReal.pow_ne_top hf.eLpNorm_ne_top

theorem e3_memLp_cpt {T : (E n → ℂ) → E n → ℂ} {Ω : Set (E n)} (hT : Cross.GoodOp T Ω)
    {ψ : E n → ℂ} (hψ : Cross.TestFn Ω ψ) {K : Set (E n)} (hK : IsCompact K) :
    MemLp (T ψ) 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hT.bdd ψ hψ
  exact MemLp.of_bound (hT.meas ψ hψ).restrict C (ae_restrict_of_ae hC)

theorem e3_memLp_contOn {v : E n → ℂ} {U K : Set (E n)} (hv : ContinuousOn v U)
    (hK : IsCompact K) (hKU : K ⊆ U) : MemLp v 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hcont := hv.mono hKU
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont.norm
  exact MemLp.of_bound (hcont.aestronglyMeasurable hK.measurableSet) M
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx => hM (mem_image_of_mem _ hx))

/-- `ζ v` is continuous when `ζ` is supported in the open set where `v` is continuous. -/
theorem e3_cont_cutoff {ζ : E n → ℝ} (hζ : Continuous ζ) {U : Set (E n)} (hU : IsOpen U)
    (hζU : tsupport ζ ⊆ U) {v : E n → ℂ} (hv : ContinuousOn v U) :
    Continuous fun x => (ζ x : ℂ) * v x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (Complex.continuous_ofReal.comp hζ).continuousAt.mul (hv.continuousAt (hU.mem_nhds hx))
  · have hx' : x ∉ tsupport ζ := fun h => hx (hζU h)
    have hev : ∀ᶠ z in 𝓝 x, ζ z = 0 := by
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hx'] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have h2 : (fun z => (ζ z : ℂ) * v z) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hev] with z hz; simp [hz]
    have h0 : (ζ x : ℂ) * v x = 0 := by simp [image_eq_zero_of_notMem_tsupport hx']
    rw [ContinuousAt, h0]
    exact tendsto_const_nhds.congr' h2.symm

/-- Integrability of `R(p) F(p.1) g(p.2)` for `R ∈ L²(W)`, `W ⊆ D × Q`. -/
theorem e3_integrable_prod {R : P n → ℂ} {D Q : Set (E n)} (hQ : IsCompact Q)
    {W : Set (P n)} (hW : W ⊆ D ×ˢ Q)
    (hR : MemLp R 2 (volume.restrict W)) {g : E n → ℂ} {Cg : ℝ}
    (hg : AEStronglyMeasurable g volume) (hgb : ∀ᵐ y ∂(volume : Measure (E n)), ‖g y‖ ≤ Cg)
    (hsupp : ∀ p : P n, R p ≠ 0 → g p.2 ≠ 0 → p ∈ W)
    {F : E n → ℂ} (hF : MemLp F 2 (volume.restrict D)) :
    Integrable (fun p => R p * (F p.1 * g p.2)) := by
  have hQf : volume Q ≠ ⊤ := hQ.measure_lt_top.ne
  have hWle : volume.restrict W ≤ volume.restrict (D ×ˢ Q) := Measure.restrict_mono hW le_rfl
  have hfg : AEStronglyMeasurable (fun p : P n => F p.1 * g p.2) (volume.restrict (D ×ˢ Q)) := by
    rw [Cross.volume_restrict_rect]
    exact hF.aestronglyMeasurable.comp_fst.mul hg.restrict.comp_snd
  have hm : MemLp (fun p : P n => F p.1 * g p.2) 2 (volume.restrict W) := by
    refine e3_memLp_iff_lint (hfg.mono_measure hWle) ?_
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono' hWle le_rfl).trans
      (e3_lint_prod_le hF.aestronglyMeasurable hg.restrict (ae_restrict_of_ae hgb)))
    refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top (by simp) hQf)
    rw [e3_lint_sq hF.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hF.eLpNorm_ne_top
  have hi : IntegrableOn (fun p => R p * (F p.1 * g p.2)) W := hR.integrable_mul hm
  refine hi.integrable_of_forall_notMem_eq_zero fun p hp => ?_
  by_cases hR0 : R p = 0
  · simp [hR0]
  by_cases hg0 : g p.2 = 0
  · simp [hg0]
  exact absurd (hsupp p hR0 hg0) hp

/-- **E3 mass, component (b)**: `R₁ᵀ v` is a very weak solution of `A₂ᵀ(R₁ᵀv) = Bᵀ v`. -/
theorem e3_mass_b (hn : 2 ≤ n) (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂) (hI : S.Inner θ₀ m s H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ}
    (hB : S.BForm c2 c1 c0) (v : E n → ℂ) (hv : ContinuousOn v S.C.Ω) (hvs : S.SolT v)
    (φ : E n → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφY : tsupport φ ⊆ interior S.C.Y) :
    ∫ y, mom1 R₁ v y * S.L₂.app φ y = ∫ y, v y * S.B φ y := by
  obtain ⟨Kc, hKc, hKcΩc, hnear⟩ := S.C.near_collar
  have hKcΩ : Kc ⊆ S.C.Ω := hKcΩc.trans S.C.Ωc_sub
  have hnear' : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ Kc :=
    fun y hy x hx => (hnear y hy x hx).1
  set Q := tsupport φ with hQdef
  have hQ : IsCompact Q := hφc
  have hQY : Q ⊆ S.C.Y := hφY.trans interior_subset
  have hQΩ : Q ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (hQY hy)
  obtain ⟨ζ, hζ, hζc, hζΩ, V, hV, hKV, hζV⟩ :=
    e3_exists_cutoff (hKc.union hQ) S.C.Ω.isOpen (union_subset hKcΩ hQΩ)
  have hVΩ : V ⊆ S.C.Ω := fun x hx => hζΩ (subset_tsupport _ (by
    rw [Function.mem_support, hζV x hx]; norm_num))
  have hKcV : Kc ⊆ V := subset_union_left.trans hKV
  have hQV : Q ⊆ V := subset_union_right.trans hKV
  obtain ⟨ha1, hb1, -⟩ := S.adm₁
  have hΩo : IsOpen (S.C.Ω : Set (E n)) := S.C.Ω.isOpen
  have hw : VeryWeakSol (PU.Lt S.L₁) S.C.Ω v (fun _ => 0) := by
    refine ⟨fun K hKU hK => e3_memLp_contOn hv hK hKU, fun ψ hψ hψc hψΩ => ?_⟩
    have e : ∀ x, v x * (PU.Lt S.L₁).appT ψ x = v x * S.L₁.app ψ x := fun x => by
      rw [PU.Op.appT_Lt S.L₁ hΩo ha1 hb1 hψ hψΩ x]
    simp only [e, hvs ψ hψ hψc hψΩ, zero_mul, integral_zero]
  obtain ⟨ψ, hψs, hψt, hψlim, hψL⟩ :=
    e3_h2_approx (PU.Lt S.L₁) S.C.Ω (PU.Lt_admissible hΩo S.adm₁) v hw ζ hζ hζc hζΩ V hV hζV
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k =>
    IsCompact.of_isClosed_subset hζc (isClosed_tsupport _) (hψt k)
  have hψΩ : ∀ k, tsupport (ψ k) ⊆ S.C.Ω := fun k => (hψt k).trans hζΩ
  have hψT : ∀ k, Cross.TestFn (S.C.Ω : Set (E n)) (ψ k) := fun k => ⟨hψs k, hψc k, hψΩ k⟩
  have gT := Cross.goodOp_appT S.adm₁ hΩo
  have gA := Cross.goodOp_app S.adm₂ hΩo
  have hφT : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hφ, hφc, hQΩ⟩
  have hVeq : ∀ k, ∀ x ∈ V, S.L₁.appT (ψ k) x = (PU.Lt S.L₁).app (ψ k) x := fun k x hx =>
    PU.Op.appT_eq S.L₁ hΩo ha1 hb1 ((hψs k).contDiffAt.of_le (by simp)) (hVΩ hx)
  have hae : Tendsto (fun k => ∫⁻ x in Kc, ‖S.L₁.appT (ψ k) x - 0‖ₑ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (e3_tendsto_sq hψL)
      (fun _ => bot_le) fun k => ?_
    calc ∫⁻ x in Kc, ‖S.L₁.appT (ψ k) x - 0‖ₑ ^ 2 ≤ ∫⁻ x in V, ‖S.L₁.appT (ψ k) x‖ₑ ^ 2 := by
          simp only [sub_zero]; exact lintegral_mono' (Measure.restrict_mono hKcV le_rfl) le_rfl
      _ = eLpNorm (S.L₁.appT (ψ k)) 2 (volume.restrict V) ^ 2 :=
          e3_lint_sq ((gT.meas _ (hψT k)).restrict)
      _ = eLpNorm ((PU.Lt S.L₁).app (ψ k)) 2 (volume.restrict V) ^ 2 := by
          rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem hV.measurableSet (hVeq k))]
  set Z := e3Z S.C m s Kc Q with hZdef
  have hZc : IsCompact Z := e3_Z_compact S.C m s hKc hKcΩ hQ hQY
  have hZT : Z ⊆ S.C.innerTube := e3_Z_tube S.C m s hφY hsmall
  have hZmem : ∀ p : P n, p.2 ∈ Q → p.2 ∈ S.C.Y →
      S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2) → p ∈ Z := fun p hq hy hd => by
    have hlt := e3_lt_two_R S.C m s hsmall hy hd
    rw [S.C.enode_ed_symm] at hlt
    exact ⟨⟨hnear' p.2 hy p.1 hlt, hq⟩, hd⟩
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  -- first term
  have hT1 : Tendsto (fun k => ∫ p, R₂ p * (S.L₁.appT (ψ k) p.1 * φ p.2)) atTop (𝓝 0) := by
    have := e3_lim_prod (R := R₂) (D := Kc) hQ (W := Z) inter_subset_left
      (h.2.2.2.1 Z hZT hZc) hφ.continuous.aestronglyMeasurable (Cg := Cφ) (ae_of_all _ hCφ)
      (fun p hR hg => by
        obtain ⟨hy, -, -, hd⟩ := h.2.1 p hR
        exact hZmem p (subset_tsupport _ hg) (interior_subset hy) hd)
      (f := fun k => S.L₁.appT (ψ k)) (f₀ := 0) (fun k => e3_memLp_cpt gT (hψT k) hKc)
      MemLp.zero hae
    simpa using this
  -- Green term
  have hβeq : ∀ k (p : P n), inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) *
      (S.L₁.appT (ψ k) q.1 * φ q.2)) p = S.L₁.appT (ψ k) p.1 * e3β S θ₀ m s φ p := by
    intro k p
    have hg : ContDiff ℝ ∞ (fun y => e3F S.C θ₀ m s φ (p.1, y)) :=
      (e3F_contDiff S.C θ₀ m s hcut hφ hφY).comp (contDiff_const.prodMk contDiff_id)
    have := e3_B_cmul S hB hg (S.L₁.appT (ψ k) p.1) p.2
    simp only [inY, e3β]
    rw [← this]
    congr 1; funext y; simp only [e3F]; ring
  obtain ⟨A, hA, -, hbil, -, -⟩ :=
    e3_green_pack hn S.adm₁ S.green (hKc.union hQ) (union_subset hKcΩ hQΩ)
  obtain ⟨hβ0, ⟨M, hM0, hβM⟩, -⟩ :=
    e3_beta_smooth S hB θ₀ m s hcut hsmall hKc hKcΩ hnear' hφ hφc hφY
  have hcn := e3_cn_memLp S hB hQ hQΩ
  have hβsupp : ∀ p, e3β S θ₀ m s φ p ≠ 0 → p.1 ∈ Kc ∧ p.2 ∈ Q := fun p hp => by
    by_contra hc; exact hp (hβ0 p fun hz => hc ⟨hz.1.1, hz.1.2⟩)
  have hCfin : A * A * ∫⁻ y in Q, ENNReal.ofReal (M * e3cn c2 c1 c0 y) ^ 2 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hA hA)
      (e3_lint_sq_real (hcn.const_mul M) fun y => mul_nonneg hM0 (e3_cn_nonneg y))
  have hT2 : Tendsto (fun k => ∫ p in {p : P n | p.2 ∈ interior S.C.Y},
      S.G p * (S.L₁.appT (ψ k) p.1 * e3β S θ₀ m s φ p)) atTop (𝓝 0) := by
    refine e3_tendsto_of_enorm_sq_le hCfin (fun k => ?_) hae
    rw [sub_zero]
    have hle : ‖∫ p in {p : P n | p.2 ∈ interior S.C.Y},
        S.G p * (S.L₁.appT (ψ k) p.1 * e3β S θ₀ m s φ p)‖ₑ ≤
        ∫⁻ p, ‖S.G p‖ₑ * ‖S.L₁.appT (ψ k) p.1‖ₑ * ‖e3β S θ₀ m s φ p‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
      refine lintegral_congr fun p => ?_
      rw [eNorm_mul, eNorm_mul, mul_assoc]
    have hb := e3_gt_bilin (hKc.union hQ).measurableSet hKc.measurableSet hQ.measurableSet
      subset_union_left subset_union_right hbil hcn.aestronglyMeasurable.aemeasurable
      hβsupp hβM (a := S.L₁.appT (ψ k)) ((gT.meas _ (hψT k)).restrict)
    calc _ ≤ (∫⁻ p, ‖S.G p‖ₑ * ‖S.L₁.appT (ψ k) p.1‖ₑ * ‖e3β S θ₀ m s φ p‖ₑ) ^ 2 := by
          gcongr
      _ ≤ _ := hb
      _ = _ := by simp only [sub_zero]; ring
  -- `R₁` term
  have hζv : Continuous fun x => (ζ x : ℂ) * v x := e3_cont_cutoff hζ.continuous hΩo hζΩ hv
  have hζvc : HasCompactSupport fun x => (ζ x : ℂ) * v x :=
    (hζc.comp_left Complex.ofReal_zero).mul_right
  have hζvL : MemLp (fun x => (ζ x : ℂ) * v x) 2 volume := hζv.memLp_of_hasCompactSupport hζvc
  have hψL2 : ∀ k, MemLp (ψ k) 2 volume := fun k =>
    (hψs k).continuous.memLp_of_hasCompactSupport (hψc k)
  obtain ⟨CL, hCL⟩ := gA.bdd φ hφT
  have hsupp1 : ∀ p : P n, R₁ p ≠ 0 → S.L₂.app φ p.2 ≠ 0 → p ∈ Z := fun p hR hg => by
    obtain ⟨hy, -, -, hd⟩ := h.1 p hR
    exact hZmem p (by by_contra hq; exact hg (gA.zero φ hφT _ hq)) (interior_subset hy) hd
  have hT3 : Tendsto (fun k => ∫ p, R₁ p * (ψ k p.1 * S.L₂.app φ p.2)) atTop
      (𝓝 (∫ p, R₁ p * ((ζ p.1 : ℂ) * v p.1 * S.L₂.app φ p.2))) := by
    have := e3_lim_prod (R := R₁) (D := univ) hQ (W := Z) (fun p hp => ⟨mem_univ _, hp.1.2⟩)
      (h.2.2.1 Z hZT hZc) (gA.meas φ hφT) hCL hsupp1 (f := ψ)
      (f₀ := fun x => (ζ x : ℂ) * v x) (fun k => by rw [Measure.restrict_univ]; exact hψL2 k)
      (by rw [Measure.restrict_univ]; exact hζvL)
      ((e3_tendsto_sq hψlim).congr fun k => by
        rw [Measure.restrict_univ]
        exact (e3_lint_sq ((hψL2 k).aestronglyMeasurable.sub hζvL.aestronglyMeasurable)).symm)
    exact this
  -- `B` term
  obtain ⟨hB0, hBL⟩ := e3_Bphi S hB hφ hφc hQΩ
  have hT4eq : ∀ f : E n → ℂ, ∫ x, f x * S.B φ x = ∫ x in Q, S.B φ x * f x := fun f => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hB0 x hx])]
    congr 1; funext x; ring
  have hT4 : Tendsto (fun k => ∫ x, ψ k x * S.B φ x) atTop
      (𝓝 (∫ x, (ζ x : ℂ) * v x * S.B φ x)) := by
    have e := hT4eq (fun x => (ζ x : ℂ) * v x)
    beta_reduce at e
    rw [e]
    refine Tendsto.congr (fun k => (hT4eq (ψ k)).symm) ?_
    refine e3_tendsto_pair hBL (fun k => (hψL2 k).restrict Q) (hζvL.restrict Q) ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hψlim (fun _ => bot_le)
      fun k => eLpNorm_mono_measure _ Measure.restrict_le_self
  -- the identity and the limit
  have hid : ∀ k, (∫ p, R₂ p * (S.L₁.appT (ψ k) p.1 * φ p.2)) -
      (∫ p in {p : P n | p.2 ∈ interior S.C.Y},
        S.G p * (S.L₁.appT (ψ k) p.1 * e3β S θ₀ m s φ p)) -
      (∫ p, R₁ p * (ψ k p.1 * S.L₂.app φ p.2)) = -∫ x, ψ k x * S.B φ x := by
    intro k
    have := hI.1 (ψ k) φ (hψs k) (hψc k) (hψΩ k) hφ hφc hφY
    simp only [Setting.R2pair, hβeq k] at this
    exact this
  have heq := tendsto_nhds_unique (((hT1.sub hT2).sub hT3).congr hid) hT4.neg
  have hIJ : ∫ p, R₁ p * ((ζ p.1 : ℂ) * v p.1 * S.L₂.app φ p.2) =
      ∫ x, (ζ x : ℂ) * v x * S.B φ x := by
    linear_combination -heq
  have hI1 : ∫ p, R₁ p * ((ζ p.1 : ℂ) * v p.1 * S.L₂.app φ p.2) =
      ∫ p, R₁ p * (v p.1 * S.L₂.app φ p.2) := by
    congr 1; funext p
    by_cases hR : R₁ p = 0
    · simp [hR]
    by_cases hg : S.L₂.app φ p.2 = 0
    · simp [hg]
    rw [hζV p.1 (hKcV (hsupp1 p hR hg).1.1)]; simp
  have hJ1 : ∫ x, (ζ x : ℂ) * v x * S.B φ x = ∫ x, v x * S.B φ x := by
    congr 1; funext x
    by_cases hx : x ∈ Q
    · rw [hζV x (hQV hx)]; simp
    · simp [hB0 x hx]
  have hint : Integrable (fun p : P n => R₁ p * (v p.1 * S.L₂.app φ p.2)) :=
    e3_integrable_prod (D := Kc) hQ (W := Z) inter_subset_left (h.2.2.1 Z hZT hZc)
      (gA.meas φ hφT) hCL hsupp1 (e3_memLp_contOn hv hKc hKcΩ)
  have hF : ∫ p, R₁ p * (v p.1 * S.L₂.app φ p.2) = ∫ y, mom1 R₁ v y * S.L₂.app φ y := by
    refine (integral_prod_symm _ hint).trans ?_
    congr 1; funext y
    simp only [mom1, ← integral_mul_const]
    congr 1; funext w; ring
  rw [← hF, ← hI1, hIJ, hJ1]

end LocalCalderon.Thm21.Geom
