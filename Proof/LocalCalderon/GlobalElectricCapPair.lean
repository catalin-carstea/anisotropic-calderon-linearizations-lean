module

public import Proof.LocalCalderon.GlobalPatchCapExt
import Proof.LocalCalderon.GlobalPatchBasic
import Proof.LocalCalderon.GlobalElectricCapRestrict
import Proof.LocalCalderon.GlobalElectricCapApprox
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.ElectricCap
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

private theorem tendsto_weighted_integral {M : Type*} [MeasurableSpace M]
    {μ : Measure M} {a u : M → ℂ} {w : ℕ → M → ℂ}
    (ha : MemLp a 2 μ) (hu : MemLp u 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (hl : Tendsto (fun k => eLpNorm (w k - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, a x * w k x ∂μ) atTop (𝓝 (∫ x, a x * u x ∂μ)) := by
  refine tendsto_integral_of_L1 _ (ha.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (Eventually.of_forall fun k => memLp_one_iff_integrable.mp (ha.mul (hw k))) ?_
  have hbound (k : ℕ) :
      (∫⁻ x, ‖a x * w k x - a x * u x‖ₑ ∂μ) ≤ eLpNorm a 2 μ * eLpNorm (w k - u) 2 μ := by
    simp only [← mul_sub]
    change (∫⁻ x, ‖(a * (w k - u)) x‖ₑ ∂μ) ≤ _
    rw [← eLpNorm_one_eq_lintegral_eNorm
      (ha.aestronglyMeasurable.mul ((hw k).sub hu).aestronglyMeasurable)]
    exact eLpNorm_smul_le_mul_eLpNorm ha.aestronglyMeasurable
      ((hw k).sub hu).aestronglyMeasurable
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ => bot_le) hbound
  simpa using ENNReal.Tendsto.const_mul hl (a := eLpNorm a 2 μ) (Or.inr ha.eLpNorm_lt_top.ne)

private theorem pairing_of_limits {M : Type*} [MeasurableSpace M] [TopologicalSpace M]
    {n : ℕ} [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] {μ : Measure M} [IsFiniteMeasure μ]
    {g : Metric n M} {Γ : Set M} {A₁ A₂ : Form n M} {q₁ q₂ f u v : M → ℂ}
    {w z : ℕ → M → ℂ} {Dw Dz : ℕ → Form n M} {h l : ℕ → M → ℂ}
    (hf : MemLp f 2 μ) (hP : ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f)
    (hu : MemLp u ⊤ μ) (hv : MemLp v ⊤ μ)
    (hw : ∀ k, MemLp (w k) ⊤ μ) (hz : ∀ k, MemLp (z k) ⊤ μ)
    (hws : ∀ k, SolutionWithTrace g μ Γ (-A₁) q₁ (w k) (Dw k) (h k))
    (hzs : ∀ k, SolutionWithTrace g μ Γ A₂ q₂ (z k) (Dz k) (l k))
    (hwl : Tendsto (fun k => eLpNorm (w k - u) 2 μ) atTop (𝓝 0))
    (hzl : Tendsto (fun k => eLpNorm (z k - v) 2 μ) atTop (𝓝 0)) :
    ∫ x, f x * u x * v x ∂μ = 0 := by
  have hfirst (k : ℕ) : (∫ x, f x * w k x * v x ∂μ) = 0 := by
    apply tendsto_nhds_unique
      (tendsto_weighted_integral (hf.mul (hw k)) (hv.mono_exponent le_top)
        (fun j => (hz j).mono_exponent le_top) hzl)
    simpa only [Pi.mul_apply, hP _ _ _ _ _ _ (hws k) (hzs _)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  have hcomm (a b c : ℂ) : a * b * c = a * c * b := mul_right_comm a b c
  rw [show (fun x => f x * u x * v x) = (fun x => (f * v) x * u x) from
    funext fun x => hcomm _ _ _]
  apply tendsto_nhds_unique
    (tendsto_weighted_integral (hf.mul hv) (hu.mono_exponent le_top)
      (fun j => (hw j).mono_exponent le_top) hwl)
  simpa only [Pi.mul_apply, mul_right_comm _ (v _) _, hfirst] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
local notation "J" => 𝓡∂ n
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- Cap pairing once restriction, admissible approximation and boundedness are supplied. -/
theorem capPair_of_analytic
    (hC6 : capRestrictStmt n M) (hE2 : admissibleApproxStmt n M)
    (hG8a : memLp_top_of_weakDirichletStmt n M) (hG8b : memLp_top_of_solutionStmt n M) :
    capPairStmt n M := by
  intro _ _ _ _ _ _ hn Γ hΓ c g g' μ μ' hμ hμ' hg A₁ A₂ A₁' A₂' h₁ h₂ h₁' h₂'
    hc₁ hc₂ q₁ q₂ hq₁ hq₂ f hf hP η hη hηE α ζ hα hαE hζ hζE u v Du Dv hu hv
  have := hμ.isFiniteMeasure
  have := hμ'.isFiniteMeasure
  have hinj := c.left_inv.injective
  have hme := (c.smooth.continuous.isClosedEmbedding hinj).measurableEmbedding
  have hdisj := Cap.disjoint_range n M c
  have hηm : MemLp (fun x => (η x : ℂ)) ⊤ μ' :=
    (Complex.continuous_ofReal.comp hη.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hαm : MemLp α ⊤ μ' := hα.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hζm : MemLp ζ ⊤ μ' := hζ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq₁' := (memLp_capExt n M c hμ hμ' hg hq₁).add hηm
  have hq₂' := (memLp_capExt n M c hμ hμ' hg hq₂).add hηm
  have h₁n : SmoothForm (-A₁) := fun p i => (h₁ p i).neg
  have h₁'n : SmoothForm (-A₁') := fun p i => (h₁' p i).neg
  have hc₁n : CapForm c (-A₁) (-A₁') := fun x w => congrArg Neg.neg (hc₁ x w)
  have hqeq (q : M → ℂ) (x : M) : capExt c q (c.emb x) + (η (c.emb x) : ℂ) = q x := by
    rw [show capExt c q (c.emb x) = q x from hinj.extend_apply q 0 x]
    have : η (c.emb x) = 0 := image_eq_zero_of_notMem_tsupport
      (fun hx => disjoint_left.mp hdisj (mem_range_self x) (hηE hx))
    simp [this]
  obtain ⟨Du₀, hu₀⟩ := hC6 c hμ hμ' hg h₁n h₁'n hc₁n hq₁ hq₁' (hqeq q₁)
    (hαm.mono_exponent le_top) (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hαE ht))) hu
  obtain ⟨Dv₀, hv₀⟩ := hC6 c hμ hμ' hg h₂ h₂' hc₂ hq₂ hq₂' (hqeq q₂)
    (hζm.mono_exponent le_top) (fun x hx => image_eq_zero_of_notMem_tsupport (fun ht => hx (hζE ht))) hv
  obtain ⟨w, Dw, h, hws, hwl⟩ := hE2 hμ h₁n hq₁ hΓ c.isCompact_Γ₀ c.Γ₀_sub hu₀
  obtain ⟨z, Dz, l, hzs, hzl⟩ := hE2 hμ h₂ hq₂ hΓ c.isCompact_Γ₀ c.Γ₀_sub hv₀
  have hmap := capVolume n M c hμ hμ' hg
  have hpull {a : M → ℂ} (ha : MemLp a ⊤ μ') : MemLp (a ∘ c.emb) ⊤ μ := by
    apply hme.memLp_map_measure_iff.mp
    rw [← hmap]
    exact ha.restrict _
  have hup := hpull (hG8a hμ' h₁'n hq₁' hαm hu)
  have hvp := hpull (hG8a hμ' h₂' hq₂' hζm hv)
  have hzero := pairing_of_limits hf hP hup hvp (fun k => hG8b hμ h₁n hq₁ (hws k))
    (fun k => hG8b hμ h₂ hq₂ (hzs k)) hws hzs hwl hzl
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := range c.emb)
    (ae_of_all _ (fun x hx => show capExt c f x * u x * v x = 0 by
      rw [show capExt c f x = 0 from Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hx ⟨a, ha⟩)]
      simp))]
  rw [hmap, hme.integral_map]
  simpa only [Function.comp_apply, show ∀ x, capExt c f (c.emb x) = f x from
    hinj.extend_apply f 0] using hzero

/-- E3. The original boundary annihilator kills the enlarged cap pairing. -/
theorem capPair : capPairStmt n M :=
  capPair_of_analytic n M (capRestrict n M) (admissibleApprox n M)
    (memLp_top_of_weakDirichlet n M) (memLp_top_of_solution n M)

#print axioms capPair

end LocalCalderon.Global.ElectricCap
