module

public import Proof.LocalCalderon.GreenB0Col
import Mathlib

/-! B0, step 8: the local claim.  For `f ∈ L²` vanishing off a compact `K ⊆ U`, the kernel
integral converges absolutely for a.e. `x ∈ K` and equals `R f` a.e. on `K`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open TauCeti TauCeti.MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {R : (E n → ℂ) → E n → ℂ}

theorem B0Hyp.localClaim_sm (hn : 2 ≤ n) (H : B0Hyp L U R) {K : Set (E n)} {ε : ℝ}
    (G : LocGeom U K ε) {f : E n → ℂ} (hfs : StronglyMeasurable f) (hf : MemLp f 2 volume)
    (hf0 : ∀ y, y ∉ K → f y = 0) :
    (∀ᵐ x ∂(volume.restrict K),
        Integrable (fun y => gK R (x, y) * f y) (volume.restrict (U : Set (E n)))) ∧
      kernelOp U (gK R) f =ᵐ[volume.restrict K] R f := by
  have := factN hn
  have hKm : MeasurableSet K := G.cpt.isClosed.measurableSet
  have hKfin := isFiniteMeasure_restrict_compact G.cpt
  have hAfin := isFiniteMeasure_restrict_compact G.A_cpt
  have hKU : K ⊆ U := G.K_sub_A.trans G.A_sub
  obtain ⟨Br, hP, hreg⟩ := H.rows hn G.A_cpt G.A_sub G.V_cl_cpt G.V_cl_sub
  obtain ⟨B', hB'⟩ := H.colBound hn G
  -- measurability of the kernel on `K × K`
  have hQ : K ×ˢ K ⊆ interior (closure (G.V : Set (E n))) ×ˢ interior G.A :=
    prod_mono (G.K_sub_V.trans G.V_sub_intclV) G.K_sub_intA
  have hGm : AEStronglyMeasurable (gK R) ((volume.restrict K).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact gK_aesm G.A_cpt U.isOpen hP G.V_cl_sub hQ (hKm.prod hKm)
  -- Tonelli with the column bound
  have hfK : Integrable f (volume.restrict K) := (hf.restrict K).integrable one_le_two
  have hF2m : AEMeasurable (fun p : P n => ‖gK R p‖ₑ * ‖f p.2‖ₑ)
      ((volume.restrict K).prod (volume.restrict K)) :=
    hGm.eNorm.mul (hfs.measurable.eNorm.comp measurable_snd).aemeasurable
  have hfin : ∫⁻ x in K, ∫⁻ y in K, ‖gK R (x, y)‖ₑ * ‖f y‖ₑ < ⊤ := by
    rw [lintegral_lintegral_swap (f := fun x y => ‖gK R (x, y)‖ₑ * ‖f y‖ₑ) hF2m]
    have hcolK : ∀ᵐ y ∂(volume.restrict K), ∫⁻ x in K, ‖gK R (x, y)‖ₑ ≤ ENNReal.ofReal B' := by
      filter_upwards [ae_restrict_of_ae hB', ae_restrict_mem hKm] with y hy hyK
      exact hy (G.K_sub_V hyK)
    calc ∫⁻ y in K, ∫⁻ x in K, ‖gK R (x, y)‖ₑ * ‖f y‖ₑ
        = ∫⁻ y in K, (∫⁻ x in K, ‖gK R (x, y)‖ₑ) * ‖f y‖ₑ :=
          lintegral_congr fun y => lintegral_mul_const' _ _ (by simp)
      _ ≤ ∫⁻ y in K, ENNReal.ofReal B' * ‖f y‖ₑ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hcolK] with y hy
          gcongr
      _ = ENNReal.ofReal B' * ∫⁻ y in K, ‖f y‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfK.2
  have hrow_fin : ∀ᵐ x ∂(volume.restrict K), ∫⁻ y in K, ‖gK R (x, y)‖ₑ * ‖f y‖ₑ < ⊤ :=
    ae_lt_top' hF2m.lintegral_prod_right' hfin.ne
  have hint : ∀ᵐ x ∂(volume.restrict K),
      Integrable (fun y => gK R (x, y) * f y) (volume.restrict (U : Set (E n))) := by
    filter_upwards [hrow_fin, hGm.prodMk_left] with x h1 h2
    have hiK : IntegrableOn (fun y => gK R (x, y) * f y) K := by
      refine ⟨h2.mul hfs.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      simpa [eNorm_mul] using h1
    exact hiK.of_forall_sdiff_eq_zero U.isOpen.measurableSet
      (fun y hy => by simp [hf0 y hy.2])
  -- truncations
  set fN : ℕ → E n → ℂ := fun N => {y | ‖f y‖ ≤ (N : ℝ)}.indicator f with hfN
  have hSN : ∀ N : ℕ, MeasurableSet {y | ‖f y‖ ≤ (N : ℝ)} := fun N =>
    measurableSet_le hfs.measurable.norm measurable_const
  have hfN0 : ∀ N y, y ∉ K → fN N y = 0 := fun N y hy => by
    simp only [hfN, indicator_apply_eq_zero]; exact fun _ => hf0 y hy
  have hfNs : ∀ N, StronglyMeasurable (fN N) := fun N => hfs.indicator (hSN N)
  have hfNb : ∀ N y, ‖fN N y‖ ≤ N := fun N y => by
    by_cases h : ‖f y‖ ≤ (N : ℝ)
    · simp [hfN, h]
    · simp [hfN, h]
  have hfN2 : ∀ N, MemLp (fN N) 2 volume := fun N => hf.indicator (hSN N).nullMeasurableSet
  have hfNn : ∀ N, MemLp (fN N) (n : ℝ≥0∞) (volume.restrict G.A) := fun N =>
    MemLp.of_bound (hfNs N).aestronglyMeasurable N (Eventually.of_forall (hfNb N))
  have hindN : ∀ N, G.A.indicator (fN N) = fN N := fun N => by
    funext y
    by_cases hy : y ∈ G.A
    · simp [hy]
    · rw [indicator_of_notMem hy, hfN0 N y (fun h => hy (G.K_sub_A h))]
  have hrowN : ∀ N, ∀ᵐ x ∂(volume.restrict K), kernelOp U (gK R) (fN N) x = R (fN N) x := by
    intro N
    have h1 := hreg _ (hfNn N)
    rw [hindN N] at h1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hKU h1, ae_restrict_mem hKm]
      with x hx hxK
    rw [(row_identity (U := (U : Set (E n))) G.A_cpt G.A_sub (by simp) hP G.V_cl_sub
      (subset_closure (G.K_sub_V hxK)) G.K_sub_intA (hfNn N) (hfN0 N)).2, hx]
  have hrowN' : ∀ᵐ x ∂(volume.restrict K), ∀ N, kernelOp U (gK R) (fN N) x = R (fN N) x :=
    ae_all_iff.2 hrowN
  -- `L²(K)` convergence of `R fN`
  obtain ⟨C, hC⟩ := H.bd K hKU G.cpt
  have hdiff : ∀ N, R (fN N) - R f = R (fN N + (-1 : ℂ) • f) := fun N => by
    rw [H.lin]; funext x; simp [sub_eq_add_neg]
  have htail : Tendsto (fun N : ℕ => eLpNorm (fN N + (-1 : ℂ) • f) 2 volume) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨M, hM⟩ := hf.eLpNorm_indicator_norm_ge_le hδ
    refine ⟨⌈M⌉₊, fun N hN => le_trans (eLpNorm_mono ((hfNs N).aestronglyMeasurable.add
      (hfs.aestronglyMeasurable.const_smul _)) fun y => ?_) hM⟩
    by_cases h : ‖f y‖ ≤ (N : ℝ)
    · simp [hfN, h]
    · have hMy : M ≤ ‖f y‖ := le_trans (Nat.le_ceil M)
        (le_trans (by exact_mod_cast hN) (le_of_lt (not_le.mp h)))
      simp [hfN, h, hMy]
  have hL2 : Tendsto (fun N : ℕ => eLpNorm (R (fN N) - R f) 2 (volume.restrict K)) atTop
      (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => ENNReal.ofReal C * eLpNorm (fN N + (-1 : ℂ) • f) 2 volume)
        atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htail (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ => bot_le) (fun N => ?_)
    have := hC _ ((hfN2 N).add (hf.const_smul (-1 : ℂ))) (fun y hy => by
      simp [hfN0 N y hy, hf0 y hy])
    rw [← hdiff N] at this
    exact this
  have hTM : TendstoInMeasure (volume.restrict K) (fun N => R (fN N)) atTop (R f) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL2
  obtain ⟨ns, hns, hae⟩ := hTM.exists_seq_tendsto_ae
  -- dominated convergence along the rows
  refine ⟨hint, ?_⟩
  filter_upwards [hint, hrowN', hae] with x hix hrx hax
  have hconv : Tendsto (fun N => kernelOp U (gK R) (fN N) x) atTop
      (𝓝 (kernelOp U (gK R) f x)) := by
    unfold kernelOp
    refine tendsto_integral_of_dominated_convergence (fun y => ‖gK R (x, y) * f y‖)
      (fun N => ?_) hix.norm (fun N => ?_) ?_
    · have : (fun y => gK R (x, y) * fN N y) =
          {y | ‖f y‖ ≤ (N : ℝ)}.indicator (fun y => gK R (x, y) * f y) := by
        funext y
        by_cases h : ‖f y‖ ≤ (N : ℝ) <;> simp [hfN, h]
      rw [this]
      exact hix.aestronglyMeasurable.indicator (hSN N)
    · exact Eventually.of_forall fun y => by
        by_cases h : ‖f y‖ ≤ (N : ℝ) <;> simp [hfN, h] <;> positivity
    · refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈‖f y‖⌉₊] with N hN
      have : ‖f y‖ ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
      simp [hfN, this]
  have h1 := hconv.comp hns.tendsto_atTop
  have h2 : Tendsto (fun i => kernelOp U (gK R) (fN (ns i)) x) atTop (𝓝 (R f x)) :=
    hax.congr fun i => (hrx (ns i)).symm
  exact tendsto_nhds_unique h1 h2

/-- **Local claim.** -/
theorem B0Hyp.localClaim (hn : 2 ≤ n) (H : B0Hyp L U R) {K : Set (E n)} {ε : ℝ}
    (G : LocGeom U K ε) {f : E n → ℂ} (hf : MemLp f 2 volume) (hf0 : ∀ y, y ∉ K → f y = 0) :
    (∀ᵐ x ∂(volume.restrict K),
        Integrable (fun y => gK R (x, y) * f y) (volume.restrict (U : Set (E n)))) ∧
      kernelOp U (gK R) f =ᵐ[volume.restrict K] R f := by
  have hKm : MeasurableSet K := G.cpt.isClosed.measurableSet
  have hKU : K ⊆ U := G.K_sub_A.trans G.A_sub
  set g := K.indicator (hf.aestronglyMeasurable.mk f) with hgdef
  have hgs : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.indicator hKm
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with y hy
    by_cases hyK : y ∈ K
    · simp [hgdef, hyK, hy]
    · simp [hgdef, hyK, hf0 y hyK]
  have hg : MemLp g 2 volume := hf.ae_eq hfg
  have hg0 : ∀ y, y ∉ K → g y = 0 := fun y hy => by simp [hgdef, hy]
  obtain ⟨h1, h2⟩ := H.localClaim_sm hn G hgs hg hg0
  have hR : R f =ᵐ[volume.restrict K] R g :=
    ae_restrict_of_ae_restrict_of_subset hKU (H.ae f g hfg)
  have hk : kernelOp U (gK R) f = kernelOp U (gK R) g := funext fun x =>
    integral_congr_ae (ae_restrict_of_ae (hfg.mono fun y hy => by simp only [hy]))
  refine ⟨?_, ?_⟩
  · filter_upwards [h1] with x hx
    exact hx.congr (ae_restrict_of_ae (hfg.mono fun y hy => by simp only [hy]))
  · rw [hk]; exact h2.trans hR.symm

end LocalCalderon.Thm21.GK0
