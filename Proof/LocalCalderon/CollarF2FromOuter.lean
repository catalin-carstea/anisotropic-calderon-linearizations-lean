module

public import Proof.LocalCalderon.CollarF2Closing
public import Proof.LocalCalderon.CollarF2TraceMass
import Proof.LocalCalderon.CollarF2Radius
import Proof.LocalCalderon.ENodeE1Cut
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarD4Jets
import Mathlib.Tactic

public section

namespace LocalCalderon.Thm21.Geom.Trace

open Set MeasureTheory ENNReal
open LocalCalderon.Thm21

variable {n : ℕ}

/-- The outer estimate after the intermediate-annulus kernel estimate is inserted.
The error coefficient is uniform in the sweep parameter. -/
@[expose] def OuterAfterTransition (C : Collar n) (m : ℕ) (s θ B D : ℝ)
    (H : P n → ℂ) (Adom : Set (E n)) (J a : E n → ℂ) : Prop :=
  let f := fun y => ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y
  (∫⁻ y in C.Y, f y) ≤ ENNReal.ofReal B * C.As2 m s θ Adom J a +
    ∫⁻ y in C.Y, ENNReal.ofReal (D * C.r m s y ^ (1 / 4 : ℝ)) * f y

private theorem as2_one_le (C : Collar n) (m : ℕ) (s θ : ℝ)
    (Adom : Set (E n)) (J a : E n → ℂ) : 1 ≤ C.As2 m s θ Adom J a := self_le_add_right _ _

private theorem abs_le_sqrt_coefficient (D : ℝ) (hD : 0 ≤ D) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r < ρ →
      ENNReal.ofReal (D * r ^ (1 / 4 : ℝ)) ≤ (2 : ℝ≥0∞)⁻¹ := by
  let b := (2 * (1 + D))⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b ^ 4, by positivity, fun r hr hrb => ?_⟩
  have hpow := Real.rpow_le_rpow hr hrb.le (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have heq : (b ^ 4) ^ (1 / 4 : ℝ) = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    norm_num
  rw [heq] at hpow
  have hp : D * b ≤ (2 : ℝ)⁻¹ := by
    rw [show D * b = D / (2 * (1 + D)) from rfl, div_le_iff₀ (by positivity)]
    linarith
  have h := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hpow hD).trans hp)
  rwa [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat] at h

/-- The fixed-dilation closing argument with its exact collar trace and source weights. -/
theorem fixed_trace_of_outer (C : Collar n) (m : ℕ) (θ B D : ℝ) (hD : 0 ≤ D)
    (hsmall : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {H : P n → ℂ} (Adom : Set (E n)) (J a : E n → ℂ)
    (hH : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ Q ⊆ C.Tube m s,
      IsCompact Q → MemLp H 2 (volume.restrict Q))
    (houter : ∀ s ∈ Ioc (0 : ℝ) 1, OuterAfterTransition C m s θ B D H Adom J a) :
    ∃ Cm : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
      (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
        ENNReal.ofReal (Cm ^ 2) * C.As2 m s θ Adom J a := by
  obtain ⟨ρ, hρ, habs⟩ := abs_le_sqrt_coefficient D hD
  obtain ⟨T, hT, hlarge⟩ := large_radius_trace_bound C m hρ hsmall hH
  let U := 2 * (ENNReal.ofReal B + ENNReal.ofReal D * T)
  have hU : U ≠ ∞ := by
    exact mul_ne_top (by norm_num) (add_ne_top.2 ⟨ofReal_ne_top, mul_ne_top ofReal_ne_top hT⟩)
  refine ⟨Real.sqrt U.toReal, fun s hs => ?_⟩
  rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hU]
  let μ := volume.restrict C.Y
  let f := fun y => ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y
  let q := fun y => ENNReal.ofReal (D * C.r m s y ^ (1 / 4 : ℝ))
  let A := C.As2 m s θ Adom J a
  let big := {y ∈ C.Y | ρ ≤ C.r m s y}
  have hbig : MeasurableSet big :=
    ((C.enode_r_continuousOn m s).preimage_isClosed_of_isClosed C.Y_compact.isClosed
      isClosed_Ici).measurableSet
  have hfin : (∫⁻ y, f y ∂μ) ≠ ∞ := (trace_mass_lt_top C hs.1 (hsmall s hs) (hH s hs)).ne
  have hr : ∀ᵐ y ∂(μ.restrict bigᶜ), q y ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hμ' : μ.restrict bigᶜ ≤ μ := Measure.restrict_le_self
    filter_upwards [ae_mono hμ' (ae_restrict_mem C.Y_compact.measurableSet),
      ae_restrict_mem hbig.compl] with y hy hy'
    exact habs _ (BG.Collar_r_pos C hs.1 y).le (lt_of_not_ge fun h => hy' ⟨hy, h⟩)
  have hcomp : μ.restrict big = volume.restrict big := by
    rw [Measure.restrict_restrict hbig, inter_eq_left.mpr (show big ⊆ C.Y from fun _ h => h.1)]
  have hlarge' : (∫⁻ y in big, q y * f y ∂μ) ≤ ENNReal.ofReal D * T := by
    rw [hcomp]
    calc
      _ ≤ ∫⁻ y in big, ENNReal.ofReal D * f y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hbig] with y hy
        have hW := BG.wS_le_W0 hs.1 hs.2 (D4Local.t_le_of_mem_Y C hy.1)
        have hr1 : C.r m s y ≤ 1 := by
          rw [BG.Collar_r_eq C hs.1]
          exact pow_le_one₀ (RadiusAux.wS_pos s _ hs.1).le (hW.trans BG.W0_lt_one.le)
        have hpow : C.r m s y ^ (1 / 4 : ℝ) ≤ 1 :=
          Real.rpow_le_one (BG.Collar_r_pos C hs.1 y).le hr1 (by norm_num)
        have hq : q y ≤ ENNReal.ofReal D := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hD hpow)
        exact mul_le_mul hq le_rfl bot_le bot_le
      _ = ENNReal.ofReal D * ∫⁻ y in big, f y := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul le_rfl (hlarge s hs) bot_le bot_le
  have hresult :=
    absorb_on_small_radius hbig.compl (B := ENNReal.ofReal B * A) (T := ENNReal.ofReal D * T)
      hfin (houter s hs) hr (by simpa only [compl_compl] using hlarge')
  refine hresult.trans ?_
  have hA : 1 ≤ A := as2_one_le C m s θ Adom J a
  calc
    2 * (ENNReal.ofReal B * A + ENNReal.ofReal D * T) ≤
        2 * (ENNReal.ofReal B * A + (ENNReal.ofReal D * T) * A) := by
      exact mul_le_mul le_rfl (add_le_add le_rfl (le_mul_of_one_le_right bot_le hA)) bot_le bot_le
    _ = U * A := by dsimp [U]; rw [← add_mul, ← mul_assoc]


/-- Uniform closing argument at a parameter where the coefficient is at most one half. -/
theorem uniform_trace_of_outer (C : Collar n) (m : ℕ) (s θ B D : ℝ) (hs : 0 < s)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    (hcoef : ∀ y ∈ C.Y, D * C.r m s y ^ (1 / 4 : ℝ) ≤ (2 : ℝ)⁻¹)
    {H : P n → ℂ} (Adom : Set (E n)) (J a : E n → ℂ)
    (hH : ∀ Q ⊆ C.Tube m s, IsCompact Q → MemLp H 2 (volume.restrict Q))
    (houter : OuterAfterTransition C m s θ B D H Adom J a) :
    (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
      ENNReal.ofReal (2 * max B 0) * C.As2 m s θ Adom J a := by
  have hfin := (trace_mass_lt_top C hs hsmall hH).ne
  have hcoef' : ∀ᵐ y ∂(volume.restrict C.Y),
      ENNReal.ofReal (D * C.r m s y ^ (1 / 4 : ℝ)) ≤ (2 : ℝ≥0∞)⁻¹ := by
    filter_upwards [ae_restrict_mem C.Y_compact.measurableSet] with y hy
    have h := ENNReal.ofReal_le_ofReal (hcoef y hy)
    rwa [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat] at h
  have hresult := absorb_uniformly hfin houter hcoef'
  refine hresult.trans ?_
  have hB : (2 : ℝ≥0∞) * ENNReal.ofReal B ≤ ENNReal.ofReal (2 * max B 0) := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  rw [← mul_assoc]
  exact mul_le_mul hB le_rfl bot_le bot_le

/-- The part of the fixed-dilation trace proof that precedes absorption. -/
def FixedOuterStmt (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (K : ℕ → ℝ) (Kc σ θ : ℝ) (_hreg : Regime n σ θ),
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ CF CH : ℝ, ∀ C : Collar n, C.Bounded K →
      (∀ x ∈ C.Ω, C.gm 1 x = C.gm 0 x) →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (Adom : Set (E n)), tsupport C.χ ⊆ Adom → Adom ⊆ C.Y →
      ∀ (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J a : E n → ℂ),
        (∃ Cprep : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
          C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a) →
        ∃ B D : ℝ, 0 ≤ D ∧ ∀ s ∈ Ioc (0 : ℝ) 1,
          OuterAfterTransition C m s θ B D H Adom J a

/-- The fixed trace node follows from the outer inequality via the compact
large-radius argument and absorption. -/
theorem prop_trace_fixed_of_outer (houter : FixedOuterStmt n) : PropTraceFixedStmt n := by
  intro hn K Kc σ θ hreg
  obtain ⟨mo, hmo⟩ := houter hn K Kc σ θ hreg
  obtain ⟨ms, hms⟩ := inner_radius_small (n := n) K
  refine ⟨max mo ms, fun m hm hev CF CH C hC heq L₁ L₂ hL₁ hL₂
    Adom hA₁ hA₂ H F₀ DH D2H J a hHyp => ?_⟩
  obtain ⟨B, D, hD, hbound⟩ := hmo m ((le_max_left _ _).trans hm) hev CF CH C hC heq
    L₁ L₂ hL₁ hL₂ Adom hA₁ hA₂ H F₀ DH D2H J a hHyp
  obtain ⟨Cprep, hHyp⟩ := hHyp
  apply fixed_trace_of_outer C m θ B D hD
    (fun s hs => hms m ((le_max_right _ _).trans hm) s hs C hC) Adom J a _ hbound
  intro s hs Q hQ hQc
  obtain ⟨O, hO, hL, -, -⟩ := (hHyp s hs).1
  exact (hL Q (hQ.trans hO) hQc).1


/-- The part of the uniform trace proof preceding absorption, with the transition
coefficient chosen before the collar power. -/
def UniformOuterStmt (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (K : ℕ → ℝ) (Kc C₀mb CF CH σ θ : ℝ) (_hreg : Regime n σ θ),
    ∃ D ≥ 0, ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ Cprep : ℝ, ∃ B : ℝ,
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K → C.MetricBound C₀mb m s →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (Adom : Set (E n)), tsupport C.χ ⊆ Adom → Adom ⊆ C.Y →
      ∀ (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
        (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J a : E n → ℂ),
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        OuterAfterTransition C m s θ B D H Adom J a

/-- The actual uniform trace node follows from the outer estimate with its
coefficient uniform in the collar power. -/
theorem prop_trace_uniform_of_outer (houter : UniformOuterStmt n) : PropTraceUniformStmt n := by
  intro hn K Kc C₀mb CF CH σ θ hreg
  obtain ⟨D, hD, mo, hmo⟩ := houter hn K Kc C₀mb CF CH σ θ hreg
  obtain ⟨ms, hms⟩ := inner_radius_small (n := n) K
  obtain ⟨ma, hma⟩ := absorption_radius_small (n := n) D hD
  refine ⟨max mo (max ms ma), fun m hm hev Cprep => ?_⟩
  obtain ⟨B, hB⟩ := hmo m ((le_max_left _ _).trans hm) hev Cprep
  have hs' := (le_max_left ms ma).trans ((le_max_right mo _).trans hm)
  have ha' := (le_max_right ms ma).trans ((le_max_right mo _).trans hm)
  refine ⟨Real.sqrt (2 * max B 0), fun s hs C hC hMetric L₁ L₂ hL₁ hL₂
    Adom hA₁ hA₂ H F₀ DH D2H J a hHyp => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  apply uniform_trace_of_outer C m s θ B D hs.1 (hms m hs' s hs C hC) (hma m ha' s hs C) Adom J a
  · intro Q hQ hQc
    obtain ⟨O, hO, hL, -, -⟩ := hHyp.1
    exact (hL Q (hQ.trans hO) hQc).1
  · exact hB s hs C hC hMetric L₁ L₂ hL₁ hL₂ Adom hA₁ hA₂ H F₀ DH D2H J a hHyp

end LocalCalderon.Thm21.Geom.Trace

#print axioms LocalCalderon.Thm21.Geom.Trace.fixed_trace_of_outer

#print axioms LocalCalderon.Thm21.Geom.Trace.uniform_trace_of_outer
#print axioms LocalCalderon.Thm21.Geom.Trace.prop_trace_fixed_of_outer

#print axioms LocalCalderon.Thm21.Geom.Trace.prop_trace_uniform_of_outer
