module
public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalG11K0Patch
import Proof.LocalCalderon.GlobalG11Inverse
import Proof.LocalCalderon.GlobalG10
import Proof.LocalCalderon.GreenJoint
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21
open scoped Topology ENNReal ContDiff Manifold
set_option linter.style.haveILetI false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

omit [NeZero n] in
private theorem testOn_precompact_rect {U W : Set (E n)} (hU : IsOpen U) (hW : IsOpen W)
    {φ : P n → ℂ} (hφ : TestOn (U ×ˢ W) φ) :
    ∃ V T, IsOpen V ∧ IsOpen T ∧ IsCompact (closure V) ∧ IsCompact (closure T) ∧
      closure V ⊆ U ∧ closure T ⊆ W ∧ TestOn (V ×ˢ T) φ := by
  have hc := hφ.2.1
  obtain ⟨V, hVo, hV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure
    (hc.image continuous_fst) hU (show Prod.fst '' tsupport φ ⊆ U from by
      rintro _ ⟨p, hp, rfl⟩; exact (hφ.2.2 hp).1)
  obtain ⟨T, hTo, hT, hTW, hTc⟩ := exists_open_between_and_isCompact_closure
    (hc.image continuous_snd) hW (show Prod.snd '' tsupport φ ⊆ W from by
      rintro _ ⟨p, hp, rfl⟩; exact (hφ.2.2 hp).2)
  exact ⟨V, T, hVo, hTo, hVc, hTc, hVU, hTW, hφ.1, hc,
    fun _ hp => ⟨hV (mem_image_of_mem _ hp), hT (mem_image_of_mem _ hp)⟩⟩

private theorem k0_localLp [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) {O : Set M}
    {K₀ : M × M → ℂ}
    (hK₀ : ∀ K ⊆ O, IsCompact K → MemLp K₀ 2 ((μ.restrict K).prod μ))
    (c d : CoordPatch n M) {X : Set (P n)}
    (hX : X ⊆ (((c.U : Set (E n)) ∩ c.φ ⁻¹' O) ×ˢ (d.U : Set (E n)))) :
    L2LocOn X (fun z => K₀ (c.φ z.1, d.φ z.2)) := by
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  intro K hKX hK
  have hKX := hKX.trans hX
  have h₁ : Prod.fst '' K ⊆ (c.U : Set (E n)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hKX hz).1.1
  have h₂ : Prod.snd '' K ⊆ (d.U : Set (E n)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hKX hz).2
  have hO : c.φ '' (Prod.fst '' K) ⊆ O := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hKX hz).1.2
  have hc := hK.image continuous_fst
  have hd := hK.image continuous_snd
  have h := hK₀ _ hO (hc.image_of_continuousOn (c.smooth.continuousOn.mono h₁))
  have hp := memLp_read_rect hμ c d hc hd h₁ h₂
    (h.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  rw [← Cross.volume_restrict_rect] at hp
  have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) :=
    fun z hz => ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  exact hp.mono_measure (Measure.restrict_mono hsub le_rfl)

/-- E4. The transposed Dirichlet inverse applied to the weighted rows of the Green kernel. -/
theorem K0_exists : K0_existsStmt n M := by
  intro _ _ _ _ _ _ _hn g μ hμ A₁ A₂ h₁ h₂ q₁ q₂ hq₁ hq₂ hi₁ hi₂ G hG f hf O hO _hOi hfO
  letI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have h₂neg : SmoothForm (-A₂) := fun p i => (h₂ p i).neg
  obtain ⟨hi₂neg, _, hsol₂neg⟩ := dirichlet_solvable (n := n) (M := M) hμ h₂ hq₂ hi₂
  obtain ⟨R, hR⟩ := exists_dirichletInverse hμ h₂neg hq₂ hi₂neg
  let S : M × M → ℂ := fun z => f z.2 * G z
  have hsrc : ∀ K ⊆ O, IsCompact K → MemLp S 2 ((μ.restrict K).prod μ) :=
    fun _ hKO hK => k0_source_memLp hμ h₁ hq₁ hi₁ hG hf hO hK hKO hfO
  obtain ⟨K₀, hK₀, hrow⟩ := exists_k0_rows hμ (R := R) hO hsrc
  have hpair : ∀ α ζ : M → ℂ, MemLp α 2 μ →
      (∃ K ⊆ O, IsCompact K ∧ ∀ x ∉ K, α x = 0) → MemLp ζ 2 μ →
      ∀ u Du v Dv, WeakDirichlet g μ (-A₁) q₁ u Du α → WeakDirichlet g μ A₂ q₂ v Dv ζ →
        ∫ z, K₀ z * (α z.1 * ζ z.2) ∂(μ.prod μ) = ∫ x, f x * u x * v x ∂μ := by
    rintro α ζ hα ⟨K, hKO, hK, hα₀⟩ hζ u Du v Dv hu hv
    exact k0_pairing hμ h₂ hq₂ hi₂ hG hK (hsrc K hKO hK) hR (hK₀ K hKO hK)
      (ae_restrict_of_ae_restrict_of_subset hKO hrow) hα hα₀ hζ hu hv
  refine ⟨K₀, hK₀, hpair, ?hm, ?hj⟩
  case hm =>
    intro c
    let U := (c.U : Set (E n)) ∩ c.φ ⁻¹' O
    have hU : IsOpen U := c.smooth.continuousOn.isOpen_inter_preimage c.U.isOpen hO
    refine ⟨k0_localLp hμ hK₀ c c inter_subset_left, ?_⟩
    intro φ hφ
    obtain ⟨V, W, _hV, hW, hVc, hWc, hVU, hWU, hp⟩ :=
      testOn_precompact_rect hU c.U.isOpen (GK.testOn_mono inter_subset_left hφ)
    have hVO : c.φ '' closure V ⊆ O := by
      rintro _ ⟨x, hx, rfl⟩
      exact (hVU hx).2
    refine ⟨k0_patch_x hμ h₁ hq₁ hfO hK₀ hpair h₂ hq₂ hi₂ c c hW hVc hWc
      (hVU.trans inter_subset_left) hWU hVO hp, ?_⟩
    have hy := k0_patch_y hμ h₂ hq₂ hsol₂neg hR hsrc hK₀ hrow c c hVc hWc
      (hVU.trans inter_subset_left) hWU hVO hp
    refine hy.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    change (Jg (pullMetric g c.φ) z.2 : ℂ) * (f (c.φ z.2) * G (c.φ z.1, c.φ z.2)) * φ z =
      G (c.φ z.1, c.φ z.2) * ((Jg (pullMetric g c.φ) z.2 : ℂ) * f (c.φ z.2) * φ z)
    ring
  case hj =>
    intro c d hc hd
    have hsub : ((c.U : Set (E n)) ×ˢ (d.U : Set (E n))) ⊆
        (((c.U : Set (E n)) ∩ c.φ ⁻¹' O) ×ˢ (d.U : Set (E n))) :=
      fun _ hz => ⟨⟨hz.1, hc (mem_image_of_mem _ hz.1)⟩, hz.2⟩
    refine ⟨k0_localLp hμ hK₀ c d hsub, ?_⟩
    intro φ hφ
    obtain ⟨V, W, _hV, hW, hVc, hWc, hVU, hWU, hp⟩ :=
      testOn_precompact_rect c.U.isOpen d.U.isOpen hφ
    have hVO := (image_mono hVU).trans hc
    refine ⟨k0_patch_x hμ h₁ hq₁ hfO hK₀ hpair h₂ hq₂ hi₂ c d hW hVc hWc
      hVU hWU hVO hp, ?_⟩
    have hy := k0_patch_y hμ h₂ hq₂ hsol₂neg hR hsrc hK₀ hrow c d hVc hWc hVU hWU hVO hp
    refine hy.trans (integral_eq_zero_of_ae ?_)
    have hfy := ae_read_compact hμ d hWc hWU
      (ae_restrict_of_ae_restrict_of_subset ((image_mono hWU).trans hd) hfO)
    have hfy := (ae_restrict_iff' hWc.measurableSet).1 hfy
    rw [Measure.volume_eq_prod]
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hfy] with z hz
    by_cases hzw : z.2 ∈ closure W
    · simp [S, hz hzw]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hzw (subset_closure (hp.2.2 ht).2))
      simp [h0]

end LocalCalderon.Global.G11
