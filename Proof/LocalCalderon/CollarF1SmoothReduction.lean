module

public import Proof.LocalCalderon.CollarF1EnergyJets
public import Proof.LocalCalderon.CollarF1EnergyWeights
public import Proof.LocalCalderon.CollarF2EnergyInput
import Proof.LocalCalderon.CollarF1EnergyLimit
import Proof.LocalCalderon.CollarF1WeakLocalize
import Proof.LocalCalderon.CollarF2Density
import Proof.LocalCalderon.CollarF2Omega
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.UCPSetup
import Proof.LocalCalderon.ENodeE5Ops
import Proof.LocalCalderon.PropGermC4Bridge
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Energy

open LocalCalderon.Thm21 Set MeasureTheory TopologicalSpace Filter Trace
open scoped ContDiff ENNReal Topology
variable {n : ℕ}
set_option maxSynthPendingDepth 4
set_option synthInstance.maxHeartbeats 250000

def inputDensity (C : Collar n) (m : ℕ) (s : ℝ) (p : P n) (J : Jet n) : ℝ≥0∞ :=
  ENNReal.ofReal (C.W₀ m s p * C.β m s p.2 *
    (‖J.2.1‖ ^ 2 + (C.d p.1 p.2)⁻¹ ^ 2 * ‖J.1‖ ^ 2))

def outputDensity (C : Collar n) (m : ℕ) (s : ℝ) (L₁ L₂ : Op n) (p : P n) (J : Jet n) : ℝ≥0∞ :=
  ENNReal.ofReal (C.W₀ m s p *
    (‖factorJetLinear L₁ p.1 axisLeft J‖ ^ 2 + ‖factorJetLinear L₂ p.2 axisRight J‖ ^ 2))

/-- The smooth form of the collar estimate, with support allowed to meet the inner face. -/
def SmoothProductEnergy (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (K : ℕ → ℝ) (Kc C₀mb : ℝ),
    ∃ C₀ : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
    ∀ C : Collar n, C.Bounded K → C.MetricBound C₀mb m s →
    ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
    ∀ (u : P n → ℂ), ContDiff ℝ ∞ u → HasCompactSupport u → tsupport u ⊆ energyOuter C m s →
      let Ju := fun p => (u p, fderiv ℝ u p, fderiv ℝ (fderiv ℝ u) p)
      (∫⁻ p in C.Ωs m s, inputDensity C m s p (Ju p)) ≤
        ENNReal.ofReal C₀ * ∫⁻ p in C.Ωs m s, outputDensity C m s L₁ L₂ p (Ju p)

private theorem pair_sq_bounds {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (f : F) (g : G) :
    ‖(f, g)‖ ^ 2 ≤ ‖f‖ ^ 2 + ‖g‖ ^ 2 ∧
    ‖f‖ ^ 2 + ‖g‖ ^ 2 ≤ 2 * ‖(f, g)‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖f‖ ‖g‖ with h | h
  · rw [max_eq_right h]
    have h' := pow_le_pow_left₀ (norm_nonneg f) h 2
    constructor <;> linarith only [h', sq_nonneg ‖f‖]
  · rw [max_eq_left h]
    have h' := pow_le_pow_left₀ (norm_nonneg g) h 2
    constructor <;> linarith only [h', sq_nonneg ‖g‖]

private theorem weighted_pair_bounds {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ F] [NormedSpace ℝ G] {w : ℝ} (hw : 0 ≤ w) (f : F) (g : G) :
    ‖(√w • (f, g))‖ₑ ^ 2 ≤ ENNReal.ofReal (w * (‖f‖ ^ 2 + ‖g‖ ^ 2)) ∧
    ENNReal.ofReal (w * (‖f‖ ^ 2 + ‖g‖ ^ 2)) ≤ 2 * ‖(√w • (f, g))‖ₑ ^ 2 := by
  have hnorm : ‖(√w • (f, g))‖ ^ 2 = w * ‖(f, g)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw]
  have h₁ := mul_le_mul_of_nonneg_left (pair_sq_bounds f g).1 hw
  have h₂ := mul_le_mul_of_nonneg_left (pair_sq_bounds f g).2 hw
  rw [← hnorm] at h₁
  rw [mul_left_comm, ← hnorm] at h₂
  constructor
  · simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using ENNReal.ofReal_le_ofReal h₁
  · simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal h₂

private theorem input_bounds (C : Collar n) (m : ℕ) (s : ℝ) (p : P n) (J : Jet n)
    (hw : 0 ≤ C.W₀ m s p) (hβ : 0 ≤ C.β m s p.2) :
    let A := inputJetLinear (C.W₀ m s p * C.β m s p.2) (C.d p.1 p.2) J
    ‖A‖ₑ ^ 2 ≤ inputDensity C m s p J ∧ inputDensity C m s p J ≤ 2 * ‖A‖ₑ ^ 2 := by
  have hs : ‖(C.d p.1 p.2)⁻¹ • J.1‖ ^ 2 = (C.d p.1 p.2)⁻¹ ^ 2 * ‖J.1‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have he : inputJetLinear (C.W₀ m s p * C.β m s p.2) (C.d p.1 p.2) J =
      √(C.W₀ m s p * C.β m s p.2) • (J.2.1, (C.d p.1 p.2)⁻¹ • J.1) := rfl
  dsimp only
  rw [he]
  simpa only [hs, inputDensity] using
    weighted_pair_bounds (mul_nonneg hw hβ) J.2.1 ((C.d p.1 p.2)⁻¹ • J.1)

private theorem output_bounds (C : Collar n) (m : ℕ) (s : ℝ) (L₁ L₂ : Op n) (p : P n)
    (J : Jet n) (hw : 0 ≤ C.W₀ m s p) :
    let B := outputJetLinear C m s L₁ L₂ p J
    ‖B‖ₑ ^ 2 ≤ outputDensity C m s L₁ L₂ p J ∧
      outputDensity C m s L₁ L₂ p J ≤ 2 * ‖B‖ₑ ^ 2 := by
  have he : outputJetLinear C m s L₁ L₂ p J =
      √(C.W₀ m s p) • (factorJetLinear L₁ p.1 axisLeft J, factorJetLinear L₂ p.2 axisRight J) := rfl
  dsimp only
  rw [he]
  simpa only [outputDensity] using
    weighted_pair_bounds hw (factorJetLinear L₁ p.1 axisLeft J) (factorJetLinear L₂ p.2 axisRight J)

private theorem eLpNorm_pair_le {X F G : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure X} {f : X → F} {g : X → G}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun p => (f p, g p)) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
  calc
    _ ≤ eLpNorm ((fun p => ‖f p‖) + (fun p => ‖g p‖)) 2 μ := by
      apply eLpNorm_mono_ae (hf.prodMk hg)
      exact Eventually.of_forall fun p => by
        rw [Prod.norm_def, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    _ ≤ _ := by simpa only [eLpNorm_norm _ hf, eLpNorm_norm _ hg] using
      (eLpNorm_add_le (f := fun p => ‖f p‖) (g := fun p => ‖g p‖)
        (μ := μ) (p := 2) (by norm_num))

private theorem eLpNorm_pair_tendsto {X F G : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [NormedAddCommGroup G] {μ : Measure X} {f : ℕ → X → F} {g : ℕ → X → G}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) (hg : ∀ j, AEStronglyMeasurable (g j) μ)
    (tf : Tendsto (fun j => eLpNorm (f j) 2 μ) atTop (𝓝 0))
    (tg : Tendsto (fun j => eLpNorm (g j) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (fun p => (f j p, g j p)) 2 μ) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun j => eLpNorm (f j) 2 μ + eLpNorm (g j) 2 μ) atTop (𝓝 0) by
      simpa only [add_zero] using tf.add tg)
  · intro j
    exact bot_le
  · intro j
    exact eLpNorm_pair_le (hf j) (hg j)

private theorem outputJetLinear_bound (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    (m : ℕ) (s : ℝ) (L₁ L₂ : Op n) {Kc : ℝ} (h₁ : C.NormOp 0 Kc L₁)
    (h₂ : C.NormOp 1 Kc L₂) {p : P n} (hp : p ∈ C.Ωs m s) {W : ℝ}
    (hW : C.W₀ m s p ≤ W) :
    ‖outputJetLinear C m s L₁ L₂ p‖ ≤ √W * ((n : ℝ) ^ 2 * K 0 + (n + 1 : ℝ) * max 0 Kc) := by
  let k := (n : ℝ) ^ 2 * K 0 + (n + 1 : ℝ) * max 0 Kc
  have hK := (D4Local.K0_pos C hC).le
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hk₁ : 0 ≤ max 0 Kc := le_max_left _ _
  have hy : p.2 ∈ C.Ω := C.Ωc_sub (CutReg.Y_sub_Ωc C (interior_subset hp.1))
  have hx := hp.2.1
  obtain ⟨_, _, hA₁, hA₂, _, _⟩ := normalized_density_bounds C hC hx hy
  have hL₁ := h₁ p.1 hx
  have hL₂ := h₂ p.2 hy
  have hB₁ : ‖factorJetLinear L₁ p.1 axisLeft‖ ≤ k :=
    factorJetLinear_bound L₁ p.1 axisLeft hK hk₁
      (fun i => by simp [axisLeft, Prod.norm_def, E5.e5_norm_axis'])
      (fun i j => by rw [hL₁.1]; simpa [cplx, Real.norm_eq_abs] using hA₁ i j)
      (fun i => (hL₁.2.1 i).trans (le_max_right _ _)) (hL₁.2.2.trans (le_max_right _ _))
  have hB₂ : ‖factorJetLinear L₂ p.2 axisRight‖ ≤ k :=
    factorJetLinear_bound L₂ p.2 axisRight hK hk₁
      (fun i => by simp [axisRight, Prod.norm_def, E5.e5_norm_axis'])
      (fun i j => by rw [hL₂.1]; simpa [cplx, Real.norm_eq_abs] using hA₂ i j)
      (fun i => (hL₂.2.1 i).trans (le_max_right _ _)) (hL₂.2.2.trans (le_max_right _ _))
  change ‖outputJetLinear C m s L₁ L₂ p‖ ≤ √W * k
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) hk)
  intro J
  change ‖√(C.W₀ m s p) •
    (factorJetLinear L₁ p.1 axisLeft J, factorJetLinear L₂ p.2 axisRight J)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Prod.norm_def]
  rw [mul_assoc]
  apply mul_le_mul (Real.sqrt_le_sqrt hW) (max_le ?_ ?_) (by positivity) (Real.sqrt_nonneg _)
  · exact ((factorJetLinear L₁ p.1 axisLeft).le_opNorm J).trans
      (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _))
  · exact ((factorJetLinear L₂ p.2 axisRight).le_opNorm J).trans
      (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _))

/-- The smooth estimate implies the weak estimate used by the ordered annulus proof. -/
theorem weak_product_energy_of_smooth (hSmooth : SmoothProductEnergy n) : WeakProductEnergy n := by
  intro hn K Kc Cmb
  obtain ⟨C₀, m₀, hsmooth⟩ := hSmooth hn K Kc Cmb
  obtain ⟨m₁, hb⟩ := fixed_collar_weight_bounds (n := n) K hn
  obtain ⟨m₂, hopen⟩ := energy_domain_isOpen (n := n) K
  refine ⟨16 * max 0 C₀, m₀ + m₁ + m₂, ?_⟩
  intro m hm s hs C hC hMb L₁ L₂ h₁ h₂ V DV D2V hV
  obtain ⟨Q, O, hQ, hQout, hQO, hΩO, hVz, _, _, _, hloc, hweak, hweakD⟩ := hV
  let Ω : Opens (P n) := ⟨C.Ωs m s, hopen m (by omega) s hs C hC⟩
  let B : Opens (P n) := energyOuter C m s ⊓ O
  have hQB : Q ⊆ B := fun p hp => ⟨hQout hp, hQO hp⟩
  obtain ⟨v, Dv, D2v, hvc, hvB, hLv, hLDv, hLD2v, hwv, hwDv, hv, hDv, hD2v⟩ :=
    localize_weak_H2 (A := Ω) hQ hQB inf_le_right hΩO hweak hweakD hloc hVz
  obtain ⟨Q', hQ', hQ'B, u, hu, t₀, t₁, t₂⟩ := mollify_compact_H2 hvc hvB hLv hLDv hLD2v hwv hwDv
  let μ : Measure (P n) := volume.restrict (C.Ωs m s)
  let jv : P n → Jet n := fun p => (v p, Dv p, D2v p)
  let jV : P n → Jet n := fun p => (V p, DV p, D2V p)
  let ju : ℕ → P n → Jet n := fun i p => (u i p, fderiv ℝ (u i) p, fderiv ℝ (fderiv ℝ (u i)) p)
  have hVeq : jv =ᵐ[μ] jV := by
    filter_upwards [hv, hDv, hD2v] with p h0 h1 h2
    change (v p, Dv p, D2v p) = (V p, DV p, D2V p)
    rw [h0, h1, h2]
  have hdiff₀ (j : ℕ) : AEStronglyMeasurable (u j - v) volume :=
    (hu j).1.continuous.aestronglyMeasurable.sub hLv.aestronglyMeasurable
  have hdu (j : ℕ) : ContDiff ℝ ∞ (fderiv ℝ (u j)) := (hu j).1.fderiv_right (by simp)
  have hdiff₁ (j : ℕ) : AEStronglyMeasurable (fderiv ℝ (u j) - Dv) volume :=
    (hdu j).continuous.aestronglyMeasurable.sub hLDv.aestronglyMeasurable
  have hdiff₂ (j : ℕ) : AEStronglyMeasurable (fderiv ℝ (fderiv ℝ (u j)) - D2v) volume :=
    ((hdu j).fderiv_right (m := ∞) (by simp)).continuous.aestronglyMeasurable.sub
      hLD2v.aestronglyMeasurable
  have hdiff (j : ℕ) : AEStronglyMeasurable (ju j - jv) volume :=
    (hdiff₀ j).prodMk ((hdiff₁ j).prodMk (hdiff₂ j))
  have hLim : Tendsto (fun j => eLpNorm (ju j - jv) 2 volume) atTop (𝓝 0) :=
    eLpNorm_pair_tendsto hdiff₀ (fun j => (hdiff₁ j).prodMk (hdiff₂ j)) t₀
      (eLpNorm_pair_tendsto hdiff₁ hdiff₂ t₁ t₂)
  have hLim' : Tendsto (fun j => eLpNorm (ju j - jv) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun _ => bot_le)
      (fun j => eLpNorm_mono_measure (ju j - jv) Measure.restrict_le_self)
  obtain ⟨W, Bmax, D, hW, hBB, hD, hb⟩ := hb m (by omega) s hs C hC
  let A := fun p => inputJetLinear (n := n) (C.W₀ m s p * C.β m s p.2) (C.d p.1 p.2)
  let LR := outputJetLinear C m s L₁ L₂
  let Ma := √(W * Bmax) * max 1 D
  let Mb := √W * ((n : ℝ) ^ 2 * K 0 + (n + 1 : ℝ) * max 0 Kc)
  have hK := (D4Local.K0_pos C hC).le
  have hMa : 0 ≤ Ma := by dsimp [Ma]; positivity
  have hMb' : 0 ≤ Mb := by dsimp [Mb]; positivity
  have hmem : ∀ᵐ p ∂μ, p ∈ C.Ωs m s := ae_restrict_mem Ω.isOpen.measurableSet
  have hA : ∀ᵐ p ∂μ, ‖A p‖ ≤ Ma := hmem.mono fun p hp => by
    obtain ⟨hw, hw', hβ, hβ', hD'⟩ := hb p hp
    exact inputJetLinear_bound _ _ (mul_le_mul hw' hβ' hβ hW) hD hD'
  have hB : ∀ᵐ p ∂μ, ‖LR p‖ ≤ Mb := hmem.mono fun p hp =>
    outputJetLinear_bound C hC m s L₁ L₂ h₁ h₂ hp (hb p hp).2.1
  have hAi (J : P n → Jet n) :
      (∫⁻ p, ‖A p (J p)‖ₑ ^ 2 ∂μ) ≤ ∫⁻ p, inputDensity C m s p (J p) ∂μ :=
    lintegral_mono_ae (hmem.mono fun p hp => (input_bounds C m s p (J p)
      (hb p hp).1 (hb p hp).2.2.1).1)
  have hiA (J : P n → Jet n) :
      (∫⁻ p, inputDensity C m s p (J p) ∂μ) ≤ 2 * ∫⁻ p, ‖A p (J p)‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact lintegral_mono_ae (hmem.mono fun p hp => (input_bounds C m s p (J p)
      (hb p hp).1 (hb p hp).2.2.1).2)
  have hBo (J : P n → Jet n) :
      (∫⁻ p, ‖LR p (J p)‖ₑ ^ 2 ∂μ) ≤ ∫⁻ p, outputDensity C m s L₁ L₂ p (J p) ∂μ :=
    lintegral_mono_ae (hmem.mono fun p hp => (output_bounds C m s L₁ L₂ p (J p) (hb p hp).1).1)
  have hoB (J : P n → Jet n) :
      (∫⁻ p, outputDensity C m s L₁ L₂ p (J p) ∂μ) ≤ 2 * ∫⁻ p, ‖LR p (J p)‖ₑ ^ 2 ∂μ := by
    rw [← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact lintegral_mono_ae (hmem.mono fun p hp => (output_bounds C m s L₁ L₂ p (J p) (hb p hp).1).2)
  let c := ENNReal.ofReal (max 0 C₀)
  have hE (j : ℕ) :
      (∫⁻ p, ‖A p (ju j p)‖ₑ ^ 2 ∂μ) ≤ (2 * c) * (∫⁻ p, ‖LR p (ju j p)‖ₑ ^ 2 ∂μ) := by
    have hS := hsmooth m (by omega) s hs C hC hMb L₁ L₂ h₁ h₂ (u j) (hu j).1
      (hQ'.of_isClosed_subset (isClosed_tsupport _) (hu j).2)
      ((hu j).2.trans (hQ'B.trans inter_subset_left))
    calc
      _ ≤ _ := hAi (ju j)
      _ ≤ _ := hS
      _ ≤ c * (2 * (∫⁻ p, ‖LR p (ju j p)‖ₑ ^ 2 ∂μ)) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (hoB (ju j)) bot_le bot_le
      _ = _ := by ring
  have hc : 2 * c ≠ ⊤ := by dsimp [c]; finiteness
  have hL := bounded_operator_energy_limit hMa hMb' hc hA hB
    (fun j => (hdiff j).mono_measure Measure.restrict_le_self) hLim' hE
  have hfinal : (∫⁻ p, inputDensity C m s p (jv p) ∂μ) ≤
      (16 * c) * ∫⁻ p, outputDensity C m s L₁ L₂ p (jv p) ∂μ := by
    calc
      _ ≤ _ := hiA jv
      _ ≤ 2 * ((4 * (2 * c)) * ∫⁻ p, ‖LR p (jv p)‖ₑ ^ 2 ∂μ) := by gcongr
      _ ≤ 2 * ((4 * (2 * c)) * ∫⁻ p, outputDensity C m s L₁ L₂ p (jv p) ∂μ) := by
        exact mul_le_mul le_rfl (mul_le_mul le_rfl (hBo jv) bot_le bot_le) bot_le bot_le
      _ = _ := by ring
  have hIn : (∫⁻ p, inputDensity C m s p (jv p) ∂μ) =
      ∫⁻ p, inputDensity C m s p (jV p) ∂μ :=
    lintegral_congr_ae (hVeq.mono fun p hp => congrArg (inputDensity C m s p) hp)
  have hOut : (∫⁻ p, outputDensity C m s L₁ L₂ p (jv p) ∂μ) =
      ∫⁻ p, outputDensity C m s L₁ L₂ p (jV p) ∂μ :=
    lintegral_congr_ae (hVeq.mono fun p hp => congrArg (outputDensity C m s L₁ L₂ p) hp)
  rw [hIn, hOut] at hfinal
  simpa only [c, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
    μ, inputDensity, outputDensity, jV, factorJetLinear_apply L₁ Prod.fst,
    factorJetLinear_apply L₂ Prod.snd] using hfinal

end LocalCalderon.Thm21.Geom.Energy
