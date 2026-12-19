module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalPatchVolume
public import Proof.LocalCalderon.GlobalPatchBasic
import Mathlib

/-! # G11, step 2b: transfer between `M` and a coordinate patch -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

theorem eLpNorm_two_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (ν' : Measure β) (h : α → ℂ) (k : β → ℂ) (B : ℝ≥0∞) (hh : AEStronglyMeasurable h ν)
    (hk : AEStronglyMeasurable k ν')
    (hB : ∫⁻ x, ‖h x‖ₑ ^ (2 : ℝ) ∂ν ≤ B * ∫⁻ x, ‖k x‖ₑ ^ (2 : ℝ) ∂ν') :
    eLpNorm h 2 ν ≤ B ^ (1 / 2 : ℝ) * eLpNorm k 2 ν' := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hk]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow hB (by norm_num)

section

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

theorem lintegral_patch {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {h : M → ℝ≥0∞} (hh : AEMeasurable h μ) :
    ∫⁻ x in c.φ '' (c.U : Set (E n)), h x ∂μ =
      ∫⁻ y in (c.U : Set (E n)), ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) * h (c.φ y) := by
  rw [GP.restrict_eq_map hμ c]
  have hh' : AEMeasurable h ((GP.patchMeasure g c).map c.φ) := by
    rw [← GP.restrict_eq_map hμ c]; exact hh.restrict
  rw [lintegral_map' hh' (GP.aemeasurable_phi g c)]
  unfold GP.patchMeasure
  rw [lintegral_withDensity_eq_lintegral_mul₀' (GP.aemeasurable_density g c)]
  · rfl
  · have := hh'.comp_aemeasurable (GP.aemeasurable_phi g c)
    exact this


/-- The source on `M` attached to a coordinate function `f`: `f/Jg` read through `ψ`. -/
def Fsrc (g : Metric n M) (c : CoordPatch n M) (f : E n → ℂ) : M → ℂ :=
  (c.φ '' (c.U : Set (E n))).indicator
    (fun x => f (c.ψ x) / (Thm21.Jg (pullMetric g c.φ) (c.ψ x) : ℂ))

/-- Extension by zero to `M` of a coordinate function. -/
def patchExt (c : CoordPatch n M) (w : E n → ℂ) : M → ℂ :=
  (c.φ '' (c.U : Set (E n))).indicator (fun x => w (c.ψ x))

theorem Fsrc_apply (g : Metric n M) (c : CoordPatch n M) (f : E n → ℂ) {y : E n}
    (hy : y ∈ (c.U : Set (E n))) :
    Fsrc g c f (c.φ y) = f y / (Thm21.Jg (pullMetric g c.φ) y : ℂ) := by
  unfold Fsrc
  rw [indicator_of_mem (Set.mem_image_of_mem c.φ hy), c.left_inv y hy]

theorem patchExt_apply (c : CoordPatch n M) (w : E n → ℂ) {y : E n}
    (hy : y ∈ (c.U : Set (E n))) : patchExt c w (c.φ y) = w y := by
  unfold patchExt
  rw [indicator_of_mem (Set.mem_image_of_mem c.φ hy), c.left_inv y hy]

theorem Fsrc_of_notMem (g : Metric n M) (c : CoordPatch n M) (f : E n → ℂ) {x : M}
    (hx : x ∉ c.φ '' (c.U : Set (E n))) : Fsrc g c f x = 0 := by
  unfold Fsrc; rw [indicator_of_notMem hx]

theorem Fsrc_lin (g : Metric n M) (c : CoordPatch n M) (f₁ f₂ : E n → ℂ) (c₁ c₂ : ℂ) :
    Fsrc g c (fun y => c₁ * f₁ y + c₂ * f₂ y) =
      fun x => c₁ * Fsrc g c f₁ x + c₂ * Fsrc g c f₂ x := by
  funext x
  by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
  · simp only [Fsrc, indicator_of_mem hx]; ring
  · simp [Fsrc, indicator_of_notMem hx]

theorem Fsrc_congr (g : Metric n M) (c : CoordPatch n M) {f₁ f₂ : E n → ℂ}
    (h : ∀ y ∈ (c.U : Set (E n)), f₁ y = f₂ y) : Fsrc g c f₁ = Fsrc g c f₂ := by
  funext x
  by_cases hx : x ∈ c.φ '' (c.U : Set (E n))
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [Fsrc_apply g c f₁ hy, Fsrc_apply g c f₂ hy, h y hy]
  · rw [Fsrc_of_notMem g c f₁ hx, Fsrc_of_notMem g c f₂ hx]

theorem pointwise_bound {J m : ℝ} (hJ : 0 < J) (hm : 0 < m) (hmJ : m ≤ J) (f : ℂ) :
    ENNReal.ofReal J * ‖f / (J : ℂ)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (1 / m) * ‖f‖ₑ ^ (2 : ℝ) := by
  have h1 : ‖f / (J : ℂ)‖ = ‖f‖ / J := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hJ.le]
  have e : ∀ z : ℂ, ‖z‖ₑ = ENNReal.ofReal ‖z‖ := fun z => (ofReal_norm z).symm
  rw [e, e, h1,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
    ← ENNReal.ofReal_mul hJ.le, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_two, Real.rpow_two, div_pow]
  have : J * (‖f‖ ^ 2 / J ^ 2) = ‖f‖ ^ 2 / J := by field_simp
  rw [this, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (by positivity) hm hmJ

theorem exists_min_jg (g : Metric n M) (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K)
    (hKU : K ⊆ (c.U : Set (E n))) :
    ∃ m : ℝ, 0 < m ∧ ∀ y ∈ K, m ≤ Thm21.Jg (pullMetric g c.φ) y := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne ((GP.jg_continuousOn g c).mono hKU)
    exact ⟨_, GP.jg_pos g c (hKU hy₀), fun y hy => hmin hy⟩

theorem aestronglyMeasurable_Fsrc {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {f : E n → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (Fsrc g c f) μ := by
  have hS : MeasurableSet (c.φ '' (c.U : Set (E n))) := c.isOpen_image.measurableSet
  have hUm : MeasurableSet (c.U : Set (E n)) := c.U.isOpen.measurableSet
  unfold Fsrc
  refine (aestronglyMeasurable_indicator_iff hS).2 ?_
  set G : E n → ℂ := fun y => f y / (Thm21.Jg (pullMetric g c.φ) y : ℂ) with hGdef
  have hJ : AEStronglyMeasurable (fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ))
      (volume.restrict (c.U : Set (E n))) :=
    (Complex.continuous_ofReal.comp_continuousOn (GP.jg_continuousOn g c)).aestronglyMeasurable hUm
  have hG : AEStronglyMeasurable G (volume.restrict (c.U : Set (E n))) :=
    by
      have hJi : AEStronglyMeasurable (fun y => ((Thm21.Jg (pullMetric g c.φ) y : ℂ))⁻¹)
          (volume.restrict (c.U : Set (E n))) :=
        (ContinuousOn.inv₀ (Complex.continuous_ofReal.comp_continuousOn (GP.jg_continuousOn g c))
          (fun y hy => Complex.ofReal_ne_zero.2 (GP.jg_pos g c hy).ne')).aestronglyMeasurable hUm
      have := hf.restrict.mul hJi
      exact this.congr (Filter.Eventually.of_forall fun y => by simp [hGdef, div_eq_mul_inv])
  have hψ : AEMeasurable c.ψ (μ.restrict (c.φ '' (c.U : Set (E n)))) :=
    c.inv_smooth.continuousOn.aemeasurable hS
  have h1 : AEStronglyMeasurable (fun x => hG.mk G (c.ψ x))
      (μ.restrict (c.φ '' (c.U : Set (E n)))) :=
    hG.stronglyMeasurable_mk.aestronglyMeasurable.comp_aemeasurable hψ
  refine h1.congr ?_
  have h2 : ∀ᵐ y ∂(volume.restrict (c.U : Set (E n))),
      (fun x => G (c.ψ x) = hG.mk G (c.ψ x)) (c.φ y) := by
    filter_upwards [hG.ae_eq_mk, ae_restrict_mem hUm] with y hy hyU
    simp only [c.left_inv y hyU]
    exact hy
  have := (ae_patch n M hμ c (fun x => G (c.ψ x) = hG.mk G (c.ψ x))).2 h2
  filter_upwards [this] with x hx
  exact hx.symm

theorem lintegral_Fsrc_le {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hKU : K ⊆ (c.U : Set (E n))) {m : ℝ} (hm : 0 < m)
    (hmK : ∀ y ∈ K, m ≤ Thm21.Jg (pullMetric g c.φ) y) {f : E n → ℂ}
    (hf0 : ∀ y ∉ K, f y = 0) (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ‖Fsrc g c f x‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (1 / m) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) := by
  have hUm : MeasurableSet (c.U : Set (E n)) := c.U.isOpen.measurableSet
  have hFm := aestronglyMeasurable_Fsrc hμ c hf
  have e1 : ∫⁻ x in c.φ '' (c.U : Set (E n)), ‖Fsrc g c f x‖ₑ ^ (2 : ℝ) ∂μ =
      ∫⁻ x, ‖Fsrc g c f x‖ₑ ^ (2 : ℝ) ∂μ := by
    refine setLIntegral_eq_of_support_subset fun x hx => ?_
    by_contra hxS
    apply hx
    simp [Fsrc_of_notMem g c f hxS]
  rw [← e1, lintegral_patch hμ c (hFm.eNorm.pow_const _)]
  calc ∫⁻ y in (c.U : Set (E n)), ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) *
        ‖Fsrc g c f (c.φ y)‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ y in (c.U : Set (E n)), ENNReal.ofReal (1 / m) * ‖f y‖ₑ ^ (2 : ℝ) := by
        refine setLIntegral_mono' hUm fun y hy => ?_
        rw [Fsrc_apply g c f hy]
        by_cases hyK : y ∈ K
        · exact pointwise_bound (GP.jg_pos g c hy) hm (hmK y hyK) (f y)
        · rw [hf0 y hyK]; simp
    _ ≤ ∫⁻ y, ENNReal.ofReal (1 / m) * ‖f y‖ₑ ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem lintegral_comp_le {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hKU : K ⊆ (c.U : Set (E n)))
    (hKm : MeasurableSet K) {m : ℝ} (hm : 0 < m)
    (hmK : ∀ y ∈ K, m ≤ Thm21.Jg (pullMetric g c.φ) y) {u : M → ℂ}
    (hu : AEStronglyMeasurable u μ) :
    ∫⁻ y in K, ‖u (c.φ y)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (1 / m) * ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hUm : MeasurableSet (c.U : Set (E n)) := c.U.isOpen.measurableSet
  have h1 : ∫⁻ y in K, ‖u (c.φ y)‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ y in K, ENNReal.ofReal (1 / m) *
        (ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) * ‖u (c.φ y)‖ₑ ^ (2 : ℝ)) := by
    refine setLIntegral_mono' hKm fun y hy => ?_
    have hJ := hmK y hy
    have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / m) * ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hm]; linarith
    calc ‖u (c.φ y)‖ₑ ^ (2 : ℝ) = 1 * ‖u (c.φ y)‖ₑ ^ (2 : ℝ) := (one_mul _).symm
      _ ≤ (ENNReal.ofReal (1 / m) * ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y)) *
          ‖u (c.φ y)‖ₑ ^ (2 : ℝ) := by gcongr
      _ = _ := by ring
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  calc ∫⁻ y in K, ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) * ‖u (c.φ y)‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ y in (c.U : Set (E n)), ENNReal.ofReal (Thm21.Jg (pullMetric g c.φ) y) *
        ‖u (c.φ y)‖ₑ ^ (2 : ℝ) := lintegral_mono_set hKU
    _ = ∫⁻ x in c.φ '' (c.U : Set (E n)), ‖u x‖ₑ ^ (2 : ℝ) ∂μ :=
        (lintegral_patch hμ c (hu.eNorm.pow_const _)).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

theorem aestronglyMeasurable_comp_phi {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {u : M → ℂ} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun y => u (c.φ y)) (volume.restrict (c.U : Set (E n))) := by
  have hUm : MeasurableSet (c.U : Set (E n)) := c.U.isOpen.measurableSet
  have h1 : AEStronglyMeasurable u ((GP.patchMeasure g c).map c.φ) := by
    rw [← GP.restrict_eq_map hμ c]; exact hu.restrict
  have h2 := h1.comp_aemeasurable (GP.aemeasurable_phi g c)
  have hac : volume.restrict (c.U : Set (E n)) ≪ GP.patchMeasure g c := by
    unfold GP.patchMeasure
    refine withDensity_absolutelyContinuous' (GP.aemeasurable_density g c) ?_
    filter_upwards [ae_restrict_mem hUm] with y hy
    exact (ENNReal.ofReal_pos.2 (GP.jg_pos g c hy)).ne'
  exact h2.mono_ac hac

theorem Fsrc_ae_congr {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {f₁ f₂ : E n → ℂ}
    (h : f₁ =ᵐ[volume.restrict (c.U : Set (E n))] f₂) : Fsrc g c f₁ =ᵐ[μ] Fsrc g c f₂ := by
  have hS : MeasurableSet (c.φ '' (c.U : Set (E n))) := c.isOpen_image.measurableSet
  have hUm : MeasurableSet (c.U : Set (E n)) := c.U.isOpen.measurableSet
  have h2 : ∀ᵐ y ∂(volume.restrict (c.U : Set (E n))),
      (fun x => Fsrc g c f₁ x = Fsrc g c f₂ x) (c.φ y) := by
    filter_upwards [h, ae_restrict_mem hUm] with y hy hyU
    simp only [Fsrc_apply g c _ hyU, hy]
  have := (ae_patch n M hμ c (fun x => Fsrc g c f₁ x = Fsrc g c f₂ x)).2 h2
  rw [ae_restrict_iff' hS] at this
  filter_upwards [this] with x hx
  by_cases hxS : x ∈ c.φ '' (c.U : Set (E n))
  · exact hx hxS
  · rw [Fsrc_of_notMem g c _ hxS, Fsrc_of_notMem g c _ hxS]

theorem Fsrc_bound {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n))) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ f : E n → ℂ, AEStronglyMeasurable f volume → (∀ y ∉ K, f y = 0) →
      eLpNorm (Fsrc g c f) 2 μ ≤ ENNReal.ofReal b * eLpNorm f 2 volume := by
  obtain ⟨m, hm, hmK⟩ := exists_min_jg g c hK hKU
  refine ⟨(1 / m) ^ (1 / 2 : ℝ), by positivity, fun f hf hf0 => ?_⟩
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num) |>.symm]
  exact eLpNorm_two_le μ volume _ _ _ (aestronglyMeasurable_Fsrc hμ c hf) hf
    (lintegral_Fsrc_le hμ c hKU hm hmK hf0 hf)

theorem Fsrc_memLp {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {f : E n → ℂ} (hf : MemLp f 2 volume) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (c.U : Set (E n))) : MemLp (Fsrc g c f) 2 μ := by
  obtain ⟨b, hb, hbd⟩ := Fsrc_bound hμ c hc hs
  refine (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ?_
  have := hbd f hf.aestronglyMeasurable (fun y hy => image_eq_zero_of_notMem_tsupport hy)
  exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

theorem comp_bound {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ (c.U : Set (E n))) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ u : M → ℂ, AEStronglyMeasurable u μ →
      eLpNorm (fun y => u (c.φ y)) 2 (volume.restrict K) ≤ ENNReal.ofReal b * eLpNorm u 2 μ := by
  obtain ⟨m, hm, hmK⟩ := exists_min_jg g c hK hKU
  refine ⟨(1 / m) ^ (1 / 2 : ℝ), by positivity, fun u hu => ?_⟩
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num) |>.symm]
  exact eLpNorm_two_le (volume.restrict K) μ _ _ _
    ((aestronglyMeasurable_comp_phi hμ c hu).mono_measure (Measure.restrict_mono hKU le_rfl)) hu
    (lintegral_comp_le hμ c hKU hK.isClosed.measurableSet hm hmK hu)

end

end LocalCalderon.Global.G11
