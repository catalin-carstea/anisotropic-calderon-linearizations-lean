module
public import Proof.LocalCalderon.CollarF2CaccioppoliCaller
public import Proof.LocalCalderon.CollarF2OuterEnergy
public import Proof.LocalCalderon.CollarF2OuterReduce
public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.CollarF2Domains
import Proof.LocalCalderon.ENodeGlue
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory ENNReal LocalCalderon.Thm21
variable {n : ℕ}

/-- The additional genuine operator data needed alongside the frozen
transposed-test hypothesis. -/
@[expose] def TraceKernelJets (C : Collar n) (m : ℕ) (s : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) : Prop :=
  (∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp F₀ 2 (volume.restrict Q)) ∧
  (∀ᵐ p ∂(volume.restrict (C.Tube m s)),
    factorJet L₁ Prod.fst axisLeft H DH D2H p = 0 ∧
    factorJet L₂ Prod.snd axisRight H DH D2H p = F₀ p)

/-- The manuscript's outer estimate. Both CF and Cprep may be chosen after m,
and only the additive constant depends on them. -/
theorem outer_of_weak_jets_ordered (hE : WeakProductEnergy n)
    (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc Cmb σ θ : ℝ) (hreg : Regime n σ θ) :
    ∃ m₀ : ℕ, ∃ D ≥ 0, ∀ m ≥ m₀, ∀ CF Cprep : ℝ, ∃ B ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → C.MetricBound Cmb m s →
      ∀ (L₁ L₂ : Op n), C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (CH : ℝ) (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (Adom : Set (E n)) (J a : E n → ℂ),
        MeasurableSet Adom → tsupport C.χ ⊆ Adom →
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        TraceKernelJets C m s L₁ L₂ H F₀ DH D2H →
        (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
          ENNReal.ofReal B * C.As2 m s θ Adom J a + ENNReal.ofReal D * transitionIntegral C m s H := by
  let Kc' := max 0 Kc
  have hKc' : 0 ≤ Kc' := le_max_left _ _
  obtain ⟨m₁, D₁, hD₁, hE₁⟩ := outer_energy_before_caccioppoli_ordered hE hn K Kc Cmb σ θ hreg
  obtain ⟨m₂, D₂, hD₂, hE₂⟩ := transition_caccioppoli_of_weak_jets_ordered hn K Kc' hKc' σ θ hreg
  obtain ⟨m₃, hdom⟩ := cutoff_domains (n := n) K
  let D := D₁ * D₂
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨max (max m₁ m₂) m₃, D, hD, fun m hm CF Cprep => ?_⟩
  have hm' := (le_max_left (max m₁ m₂) m₃).trans hm
  obtain ⟨B₁, hB₁, h₁⟩ := hE₁ m ((le_max_left _ _).trans hm') CF Cprep
  obtain ⟨B₂, hB₂, h₂⟩ := hE₂ m ((le_max_right _ _).trans hm') CF Cprep
  let B := B₁ + D₁ * B₂
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B, hB, fun s hs C hC hmb L₁ L₂ hL₁ hL₂ CH H F₀ DH D2H Adom J a hAd hχ hT hJets => ?_⟩
  have hΩT := (hdom m ((le_max_right _ _).trans hm) s hs C hC).2.1
  have hPDE : ∀ᵐ p ∂(volume.restrict (C.Ωs m s)),
      factorJet L₁ Prod.fst axisLeft H DH D2H p = 0 ∧
      factorJet L₂ Prod.snd axisRight H DH D2H p = F₀ p :=
    ae_mono (Measure.restrict_mono hΩT le_rfl) hJets.2
  have hNorm (j : Fin 2) (L : Op n) (h : C.NormOp j Kc L) : C.NormOp j Kc' L :=
    fun x hx => ⟨(h x hx).1, fun i => ((h x hx).2.1 i).trans (le_max_right _ _),
      (h x hx).2.2.trans (le_max_right _ _)⟩
  refine (h₁ s hs C hC hmb L₁ L₂ hL₁ hL₂ CH H F₀ DH D2H Adom J a hAd hχ hT hPDE).trans ?_
  refine (add_le_add_right (mul_le_mul_right
    (h₂ s hs C hC L₁ L₂ (hNorm 0 L₁ hL₁) (hNorm 1 L₂ hL₂) CH H F₀ DH D2H Adom J a
      hAd hχ hT hJets.1 hPDE) _) _).trans_eq ?_
  dsimp [B, D]
  rw [ENNReal.ofReal_add hB₁ (mul_nonneg hD₁ hB₂), ENNReal.ofReal_mul hD₁,
    ENNReal.ofReal_mul hD₁, mul_add, add_mul, mul_assoc, mul_assoc, add_assoc]

/-- Strengthened fixed node with the frozen quantifier order. The extra
hypotheses expose the weak operator data and measurability needed by F2. -/
@[expose] def PropTraceFixedWeakStmt (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (K : ℕ → ℝ) (Kc σ θ : ℝ) (_hreg : Regime n σ θ),
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ CF CH : ℝ, ∀ C : Collar n, C.Bounded K →
      (∀ x ∈ C.Ω, C.gm 1 x = C.gm 0 x) →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (Adom : Set (E n)), tsupport C.χ ⊆ Adom → Adom ⊆ C.Y → MeasurableSet Adom →
      ∀ (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
        (J a : E n → ℂ), AEMeasurable a (volume.restrict C.Y) →
        (∃ Cprep : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
          C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a ∧
            TraceKernelJets C m s L₁ L₂ H F₀ DH D2H) →
        ∃ Cm : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
          (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
            ENNReal.ofReal (Cm ^ 2) * C.As2 m s θ Adom J a

theorem prop_trace_fixed_of_weak_energy (hE : WeakProductEnergy n) : PropTraceFixedWeakStmt n := by
  intro hn K Kc σ θ hreg
  obtain ⟨mo, D, hD, ho⟩ := outer_of_weak_jets_ordered hE hn K Kc 0 σ θ hreg
  obtain ⟨ms, hs₀⟩ := inner_radius_small (n := n) K
  refine ⟨max mo ms, fun m hm _ CF CH C hC hg L₁ L₂ hL₁ hL₂ Adom hχ _ hAd
    H F₀ DH D2H J a ha hT => ?_⟩
  obtain ⟨Cprep, hT⟩ := hT
  obtain ⟨B, hB, hb⟩ := ho m ((le_max_left _ _).trans hm) CF Cprep
  obtain ⟨Dt, hDt, hfinal⟩ := outer_after_transition (n := n) (K := K) (CH := CH)
  have hθ : θ ≤ 1 / 4 := by rcases hreg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  apply fixed_trace_of_outer C m θ (B + D * Dt) (D * Dt) (mul_nonneg hD hDt)
    (fun s hs => hs₀ m ((le_max_right _ _).trans hm) s hs C hC) Adom J a
  · intro s hs Q hQT hQc
    obtain ⟨O, hTO, hLp, -, -⟩ := (hT s hs).1.1
    exact (hLp Q (hQT.trans hTO) hQc).1
  · intro s hs
    refine hfinal C hC m s θ B D hs hθ hB hD H Adom hχ J a ha (hT s hs).1.2.2.2.1 ?_
    exact hb s hs C hC (C.metricBound_of_eq hg m s) L₁ L₂ hL₁ hL₂ CH H F₀ DH D2H
      Adom J a hAd hχ (hT s hs).1 (hT s hs).2

/-- Strengthened uniform node with Cprep chosen after m. -/
@[expose] def PropTraceUniformWeakStmt (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (K : ℕ → ℝ) (Kc C₀mb CF CH σ θ : ℝ) (_hreg : Regime n σ θ),
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ Cprep : ℝ, ∃ Cm : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K → C.MetricBound C₀mb m s →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (Adom : Set (E n)), tsupport C.χ ⊆ Adom → Adom ⊆ C.Y → MeasurableSet Adom →
      ∀ (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
        (J a : E n → ℂ), AEMeasurable a (volume.restrict C.Y) →
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        TraceKernelJets C m s L₁ L₂ H F₀ DH D2H →
        (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
          ENNReal.ofReal (Cm ^ 2) * C.As2 m s θ Adom J a

theorem prop_trace_uniform_of_weak_energy (hE : WeakProductEnergy n) : PropTraceUniformWeakStmt n := by
  intro hn K Kc Cmb CF CH σ θ hreg
  obtain ⟨mo, D, hD, ho⟩ := outer_of_weak_jets_ordered hE hn K Kc Cmb σ θ hreg
  obtain ⟨ms, hs₀⟩ := inner_radius_small (n := n) K
  obtain ⟨Dt, hDt, hfinal⟩ := outer_after_transition (n := n) (K := K) (CH := CH)
  obtain ⟨ma, ha₀⟩ := absorption_radius_small (n := n) (D * Dt) (mul_nonneg hD hDt)
  have hθ : θ ≤ 1 / 4 := by rcases hreg with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  refine ⟨max mo (max ms ma), fun m hm _ Cprep => ?_⟩
  obtain ⟨B, hB, hb⟩ := ho m ((le_max_left _ _).trans hm) CF Cprep
  have hm' := (le_max_right mo (max ms ma)).trans hm
  refine ⟨Real.sqrt (2 * max (B + D * Dt) 0), fun s hs C hC hmb L₁ L₂ hL₁ hL₂ Adom hχ _ hAd
    H F₀ DH D2H J a ha hT hJets => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  apply uniform_trace_of_outer C m s θ (B + D * Dt) (D * Dt) hs.1
    (hs₀ m ((le_max_left _ _).trans hm') s hs C hC)
    (ha₀ m ((le_max_right _ _).trans hm') s hs C) Adom J a
  · intro Q hQT hQc
    obtain ⟨O, hTO, hLp, -, -⟩ := hT.1
    exact (hLp Q (hQT.trans hTO) hQc).1
  · refine hfinal C hC m s θ B D hs hθ hB hD H Adom hχ J a ha hT.2.2.2.1 ?_
    exact hb s hs C hC hmb L₁ L₂ hL₁ hL₂ CH H F₀ DH D2H Adom J a hAd hχ hT hJets

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.outer_of_weak_jets_ordered
#print axioms LocalCalderon.Thm21.Geom.Trace.prop_trace_fixed_of_weak_energy
#print axioms LocalCalderon.Thm21.Geom.Trace.prop_trace_uniform_of_weak_energy
