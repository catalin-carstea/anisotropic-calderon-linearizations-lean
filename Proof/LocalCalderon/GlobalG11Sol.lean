module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalG11Abstract
import Mathlib
import Proof.LocalCalderon.H10Inject
import Proof.LocalCalderon.H10Compact
import Proof.LocalCalderon.DirichletFredholm

/-! # G11, step 1: the Dirichlet solution operator is bounded `L² → L²`

From injectivity and solvability (G10) and the closed graph theorem on `H = H¹₀(M)`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter LocalCalderon LocalCalderon.FinAtlas
open scoped ContDiff Manifold Topology ENNReal ComplexConjugate InnerProductSpace

section succ

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem sol_main_succ {g : Metric (m + 1) M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form (m + 1) M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q)
    (hsolv : ∀ F : M → ℂ, MemLp F 2 μ → ∃ u Du, WeakDirichlet g μ A q u Du F) :
    (∃ C : ℝ, ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ A q u Du F →
      eLpNorm u 2 μ ≤ ENNReal.ofReal C * eLpNorm F 2 μ) ∧
    (∀ (F₁ F₂ F : M → ℂ) (h₁ : MemLp F₁ 2 μ) (h₂ : MemLp F₂ 2 μ) (hF : MemLp F 2 μ)
      (c₁ c₂ : ℂ), F =ᵐ[μ] (fun x => c₁ * F₁ x + c₂ * F₂ x) →
      ∀ u₁ Du₁ u₂ Du₂ u Du, WeakDirichlet g μ A q u₁ Du₁ F₁ → WeakDirichlet g μ A q u₂ Du₂ F₂ →
        WeakDirichlet g μ A q u Du F → u =ᵐ[μ] fun x => c₁ * u₁ x + c₂ * u₂ x) := by
  haveI : IsFiniteMeasure μ := hμ.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := M)
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g hA hq
  have hG : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ := fun x i j => (hc.hΛ x i j).2.1
  have hD : ∀ u Du, H1Zero u Du →
      ∃ a ∈ 𝒜.H μ, (a : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet u Du := fun u Du h =>
    𝒜.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1)
      (SmoothDens.smoothDensity g hμ) h
  -- the functional `b ↦ ∫ F u_b` as a continuous linear functional in `F`
  let w : 𝒜.H μ → Lp ℂ 2 μ := fun b =>
    ((Lp.memLp (KH 𝒜 μ b)).star : MemLp (fun x => star ((KH 𝒜 μ b : M → ℂ) x)) 2 μ).toLp _
  let Lf : 𝒜.H μ → Lp ℂ 2 μ →L[ℂ] ℂ := fun b => innerSL ℂ (w b)
  have hLf : ∀ b (F : Lp ℂ 2 μ), Lf b F = ellF 𝒜 μ (Lp.memLp F) b := by
    intro b F
    rw [ellF_apply]
    show inner ℂ (w b) F = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (((Lp.memLp (KH 𝒜 μ b)).star : MemLp
      (fun x => star ((KH 𝒜 μ b : M → ℂ) x)) 2 μ)), coeFn_KH (𝒜 := 𝒜) (μ := μ) b] with x h1 h2
    rw [h1, Pi.star_apply, h2]
    simp [RCLike.inner_apply, mul_comm]
  have hext : ∀ (F : Lp ℂ 2 μ) (a : 𝒜.H μ),
      (∀ b, hc.BH a b = Lf b F) ↔
        ∀ v : testSub m M, hc.BH a ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩ = ∫ x, F x * (v : M → ℂ) x ∂μ := by
    intro F a
    constructor
    · intro h v
      rw [h, hLf, ellF_ι]
    · intro h b
      have := H_ext 𝒜 μ (hc.BH a).continuous (ellF 𝒜 μ (Lp.memLp F)).continuous
        (fun v => by rw [h v, ellF_ι])
      rw [hLf]; exact congrFun this b
  have hinj' : ∀ a : 𝒜.H μ, (∀ b, hc.BH a b = 0) → a = 0 := by
    intro a h0
    have hW : WeakDirichlet g μ A q (uOf (a : Lp (Jet (m + 1)) 2 μ))
        (𝒜.DuOf (a : Lp (Jet (m + 1)) 2 μ)) 0 := by
      refine ⟨𝒜.h1Zero_of_mem_H hμ hG a.2, fun v hv hb => ?_⟩
      rw [← hc.BH_ι a ⟨v, hv, hb⟩, h0]
      simp
    have := hinj _ _ hW
    exact Subtype.ext (𝒜.eq_zero_of_mem_H hμ hG a.2 this)
  have hsol : ∀ (F : M → ℂ) (hF : MemLp F 2 μ) u Du, WeakDirichlet g μ A q u Du F →
      ∃ a : 𝒜.H μ, (a : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet u Du ∧
        ∀ b, hc.BH a b = Lf b (hF.toLp F) := by
    intro F hF u Du hW
    obtain ⟨a, haH, hae⟩ := hD u Du hW.1
    refine ⟨⟨a, haH⟩, hae, (hext _ _).2 fun v => ?_⟩
    rw [hc.BH_apply, ← greenPair_of_ae ⟨a, haH⟩ hae v, hW.2 v v.2.1 v.2.2]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  have hsurj : ∀ F : Lp ℂ 2 μ, ∃ a : 𝒜.H μ, ∀ b, hc.BH a b = Lf b F := by
    intro F
    obtain ⟨u, Du, hW⟩ := hsolv F (Lp.memLp F)
    obtain ⟨a, -, ha⟩ := hsol F (Lp.memLp F) u Du hW
    exact ⟨a, by simpa using ha⟩
  obtain ⟨C₀, hC₀⟩ := abstract_bound hc.BH Lf hinj' hsurj
  refine ⟨⟨‖KH 𝒜 μ‖ * |C₀|, fun F hF u Du hW => ?_⟩, ?_⟩
  swap
  · intro F₁ F₂ F h₁ h₂ hF c₁ c₂ hFae u₁ Du₁ u₂ Du₂ u Du hW₁ hW₂ hW
    obtain ⟨a₁, hae₁, ha₁⟩ := hsol F₁ h₁ u₁ Du₁ hW₁
    obtain ⟨a₂, hae₂, ha₂⟩ := hsol F₂ h₂ u₂ Du₂ hW₂
    obtain ⟨a, hae, ha⟩ := hsol F hF u Du hW
    have hFl : hF.toLp F = c₁ • h₁.toLp F₁ + c₂ • h₂.toLp F₂ := by
      refine Lp.ext ?_
      filter_upwards [hF.coeFn_toLp, h₁.coeFn_toLp, h₂.coeFn_toLp,
        Lp.coeFn_add (c₁ • h₁.toLp F₁) (c₂ • h₂.toLp F₂), Lp.coeFn_smul c₁ (h₁.toLp F₁),
        Lp.coeFn_smul c₂ (h₂.toLp F₂), hFae] with x e0 e1 e2 e3 e4 e5 e6
      rw [e3, Pi.add_apply, e4, e5, Pi.smul_apply, Pi.smul_apply, e0, e1, e2, e6]
      simp
    have heq : c₁ • a₁ + c₂ • a₂ = a := by
      have : c₁ • a₁ + c₂ • a₂ - a = 0 := by
        refine hinj' _ fun b => ?_
        simp [ha, ha₁, ha₂, hFl]
      exact sub_eq_zero.1 this
    have hLp : ((a : Lp (Jet (m + 1)) 2 μ) : M → Jet (m + 1)) =ᵐ[μ]
        fun x => c₁ • (a₁ : Lp (Jet (m + 1)) 2 μ) x + c₂ • (a₂ : Lp (Jet (m + 1)) 2 μ) x := by
      rw [← heq]
      filter_upwards [Lp.coeFn_add (c₁ • (a₁ : Lp (Jet (m + 1)) 2 μ)) (c₂ • (a₂ : Lp (Jet (m + 1)) 2 μ)),
        Lp.coeFn_smul c₁ (a₁ : Lp (Jet (m + 1)) 2 μ), Lp.coeFn_smul c₂ (a₂ : Lp (Jet (m + 1)) 2 μ)]
        with x e1 e2 e3
      simp only [Submodule.coe_add, Submodule.coe_smul]
      rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply]
    filter_upwards [hae, hae₁, hae₂, hLp] with x e e1 e2 e3
    have ku : ((a : Lp (Jet (m + 1)) 2 μ) x) none = u x := by rw [e]; rfl
    have ku1 : ((a₁ : Lp (Jet (m + 1)) 2 μ) x) none = u₁ x := by rw [e1]; rfl
    have ku2 : ((a₂ : Lp (Jet (m + 1)) 2 μ) x) none = u₂ x := by rw [e2]; rfl
    rw [← ku, ← ku1, ← ku2]
    have := congrArg (fun j : Jet (m + 1) => j none) e3
    simpa using this
  obtain ⟨a, hae, ha⟩ := hsol F hF u Du hW
  have h1 : ‖a‖ ≤ |C₀| * ‖hF.toLp F‖ :=
    (hC₀ _ a ha).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have h2 : ‖KH 𝒜 μ a‖ ≤ ‖KH 𝒜 μ‖ * |C₀| * ‖hF.toLp F‖ := by
    calc ‖KH 𝒜 μ a‖ ≤ ‖KH 𝒜 μ‖ * ‖a‖ := (KH 𝒜 μ).le_opNorm a
      _ ≤ ‖KH 𝒜 μ‖ * (|C₀| * ‖hF.toLp F‖) := mul_le_mul_of_nonneg_left h1 (ContinuousLinearMap.opNorm_nonneg _)
      _ = _ := by ring
  have hu : u =ᵐ[μ] (KH 𝒜 μ a : M → ℂ) := by
    filter_upwards [hae, coeFn_KH (𝒜 := 𝒜) (μ := μ) a] with x hx hx2
    rw [hx2]
    simp only [uOf, hx, FinAtlas.jet, jetAt_none]
  have e1 : eLpNorm u 2 μ = ENNReal.ofReal ‖KH 𝒜 μ a‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hu]
  have e2 : eLpNorm F 2 μ = ENNReal.ofReal ‖hF.toLp F‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hF.coeFn_toLp]
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h2

end succ

section general

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

theorem sol_main {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q)
    (hsolv : ∀ F : M → ℂ, MemLp F 2 μ → ∃ u Du, WeakDirichlet g μ A q u Du F) :
    (∃ C : ℝ, ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ A q u Du F →
      eLpNorm u 2 μ ≤ ENNReal.ofReal C * eLpNorm F 2 μ) ∧
    (∀ (F₁ F₂ F : M → ℂ) (h₁ : MemLp F₁ 2 μ) (h₂ : MemLp F₂ 2 μ) (hF : MemLp F 2 μ)
      (c₁ c₂ : ℂ), F =ᵐ[μ] (fun x => c₁ * F₁ x + c₂ * F₂ x) →
      ∀ u₁ Du₁ u₂ Du₂ u Du, WeakDirichlet g μ A q u₁ Du₁ F₁ → WeakDirichlet g μ A q u₂ Du₂ F₂ →
        WeakDirichlet g μ A q u Du F → u =ᵐ[μ] fun x => c₁ * u₁ x + c₂ * u₂ x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  exact sol_main_succ hμ hA hq hinj hsolv

end general

end LocalCalderon.Global.G11
