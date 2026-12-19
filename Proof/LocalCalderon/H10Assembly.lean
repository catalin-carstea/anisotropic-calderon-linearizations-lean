module

public import Proof.LocalCalderon.H10Form
public import Proof.LocalCalderon.DirichletAbstract
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib

/-! # Assembly of the Fredholm alternative from the abstract theorem

Given the analytic facts about the jet space `H` (stated as hypotheses here and proved
elsewhere), the abstract bilinear Fredholm alternative yields `DirichletFredholm`. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter Complex
open scoped ContDiff Manifold Topology ENNReal ComplexConjugate InnerProductSpace

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

theorem coeFn_lp_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {μ : Measure M}
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → Lp F 2 μ) :
    ((∑ i ∈ s, c i • f i : Lp F 2 μ) : M → F) =ᵐ[μ] fun x => ∑ i ∈ s, c i • f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero F 2 μ] with x hx
    simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • f a) (∑ i ∈ s, c i • f i), Lp.coeFn_smul (c a) (f a), ih]
      with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Finset.sum_insert ha]

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M) (μ : Measure M) [IsFiniteMeasure μ]

theorem isClosed_H : IsClosed (𝒜.H μ : Set (Lp (Jet (m + 1)) 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

instance : CompleteSpace (𝒜.H μ) := (isClosed_H 𝒜 μ).completeSpace_coe

/-- Two continuous maps on `H` agreeing on the smooth jets agree. -/
theorem H_ext {F : Type*} [TopologicalSpace F] [T2Space F] {f g : 𝒜.H μ → F}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ v : testSub m M, f ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩ = g ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩) :
    f = g := by
  funext ⟨x, hx⟩
  have hx' : x ∈ closure (LinearMap.range (𝒜.ι μ) : Set (Lp (Jet (m + 1)) 2 μ)) := by
    have : x ∈ ((LinearMap.range (𝒜.ι μ)).topologicalClosure : Set _) := hx
    rwa [Submodule.topologicalClosure_coe] at this
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hx'
  choose v hv using fun k => (hy k : y k ∈ LinearMap.range (𝒜.ι μ))
  have hlim' : Tendsto (fun k => (⟨𝒜.ι μ (v k), 𝒜.ι_mem_H μ (v k)⟩ : 𝒜.H μ)) atTop
      (𝓝 ⟨x, hx⟩) := by
    rw [tendsto_subtype_rng]
    simpa [hv] using hlim
  have h2 := (hg.tendsto _).comp hlim'
  have h3 : (g ∘ fun k => (⟨𝒜.ι μ (v k), 𝒜.ι_mem_H μ (v k)⟩ : 𝒜.H μ)) =
      (f ∘ fun k => (⟨𝒜.ι μ (v k), 𝒜.ι_mem_H μ (v k)⟩ : 𝒜.H μ)) := by
    funext k; exact (h (v k)).symm
  rw [h3] at h2
  exact tendsto_nhds_unique ((hf.tendsto _).comp hlim') h2

variable {𝒜 μ}
variable {g : Metric (m + 1) M} {A : Form (m + 1) M} {q : M → ℂ} {Λ Q : ℝ}

/-- The magnetic form restricted to `H`. -/
def Coeffs.BH (h : 𝒜.Coeffs g μ A q Λ Q) : 𝒜.H μ →L[ℂ] 𝒜.H μ →L[ℂ] ℂ :=
  h.Bt.bilinearComp (𝒜.H μ).subtypeL (𝒜.H μ).subtypeL

theorem Coeffs.BH_apply (h : 𝒜.Coeffs g μ A q Λ Q) (a b : 𝒜.H μ) :
    h.BH a b = ∫ x, 𝒜.Epw g A q x ((a : Lp (Jet (m + 1)) 2 μ) x)
      ((b : Lp (Jet (m + 1)) 2 μ) x) ∂μ := rfl

/-- The value map on `H`. -/
def KH (𝒜 : FinAtlas (m + 1) M) (μ : Measure M) [IsFiniteMeasure μ] : 𝒜.H μ →L[ℂ] Lp ℂ 2 μ :=
  (valLp μ).comp (𝒜.H μ).subtypeL

theorem coeFn_KH (a : 𝒜.H μ) :
    (KH 𝒜 μ a : M → ℂ) =ᵐ[μ] fun x => uOf (a : Lp (Jet (m + 1)) 2 μ) x :=
  coeFn_valLp (μ := μ) (a : Lp (Jet (m + 1)) 2 μ)

/-- The Green pairing of an `H` element against a smooth test function. -/
theorem greenPair_H (a : 𝒜.H μ) (v : testSub m M) :
    greenPair g μ A q (uOf (a : Lp (Jet (m + 1)) 2 μ)) (𝒜.DuOf (a : Lp (Jet (m + 1)) 2 μ)) v =
      ∫ x, 𝒜.Epw g A q x ((a : Lp (Jet (m + 1)) 2 μ) x) (𝒜.ι μ v x) ∂μ := by
  rw [greenPair_eq 𝒜 g]
  refine integral_congr_ae ?_
  filter_upwards [𝒜.coeFn_ι μ v] with x hx
  rw [jet_of, hx]

theorem greenPair_of_ae {u : M → ℂ} {Du : Form (m + 1) M} (a : 𝒜.H μ)
    (ha : ((a : Lp (Jet (m + 1)) 2 μ) : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet u Du) (v : testSub m M) :
    greenPair g μ A q u Du v =
      ∫ x, 𝒜.Epw g A q x ((a : Lp (Jet (m + 1)) 2 μ) x) (𝒜.ι μ v x) ∂μ := by
  rw [greenPair_eq 𝒜 g]
  refine integral_congr_ae ?_
  filter_upwards [𝒜.coeFn_ι μ v, ha] with x hx hx'
  rw [hx, hx']

theorem greenPair_neg_H (a : 𝒜.H μ) (v : testSub m M) :
    greenPair g μ (-A) q (uOf (a : Lp (Jet (m + 1)) 2 μ)) (𝒜.DuOf (a : Lp (Jet (m + 1)) 2 μ)) v =
      ∫ x, 𝒜.Epw g A q x (𝒜.ι μ v x) ((a : Lp (Jet (m + 1)) 2 μ) x) ∂μ := by
  rw [greenPair_H]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Epw_neg_swap 𝒜 g A q x _ _

theorem greenPair_neg_of_ae {u : M → ℂ} {Du : Form (m + 1) M} (a : 𝒜.H μ)
    (ha : ((a : Lp (Jet (m + 1)) 2 μ) : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet u Du) (v : testSub m M) :
    greenPair g μ (-A) q u Du v =
      ∫ x, 𝒜.Epw g A q x (𝒜.ι μ v x) ((a : Lp (Jet (m + 1)) 2 μ) x) ∂μ := by
  rw [greenPair_of_ae a ha]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact Epw_neg_swap 𝒜 g A q x _ _

/-- The linear functional `h ↦ ∫ F · u_h`. -/
def ellF (𝒜 : FinAtlas (m + 1) M) (μ : Measure M) [IsFiniteMeasure μ] {F : M → ℂ}
    (hF : MemLp F 2 μ) : 𝒜.H μ →L[ℂ] ℂ :=
  (innerSL ℂ ((hF.star : MemLp (fun x => star (F x)) 2 μ).toLp _)).comp (KH 𝒜 μ)

theorem ellF_apply {F : M → ℂ} (hF : MemLp F 2 μ) (a : 𝒜.H μ) :
    ellF 𝒜 μ hF a = ∫ x, F x * uOf (a : Lp (Jet (m + 1)) 2 μ) x ∂μ := by
  unfold ellF
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (hF.star : MemLp (fun x => star (F x)) 2 μ),
    coeFn_KH (𝒜 := 𝒜) (μ := μ) a] with x h1 h2
  rw [h1, h2]
  simp [RCLike.inner_apply, mul_comm]

theorem ellF_ι {F : M → ℂ} (hF : MemLp F 2 μ) (v : testSub m M) :
    ellF 𝒜 μ hF ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩ = ∫ x, F x * (v : M → ℂ) x ∂μ := by
  rw [ellF_apply]
  refine integral_congr_ae ?_
  filter_upwards [𝒜.coeFn_ι μ v] with x hx
  simp only [uOf, hx, jet, jetAt_none]

theorem Coeffs.BH_ι (hc : 𝒜.Coeffs g μ A q Λ Q) (a : 𝒜.H μ) (v : testSub m M) :
    hc.BH a ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩ =
      greenPair g μ A q (uOf (a : Lp (Jet (m + 1)) 2 μ)) (𝒜.DuOf (a : Lp (Jet (m + 1)) 2 μ)) v :=
  (greenPair_H a v).symm

theorem uOf_sum {k : ℕ} (c : Fin k → ℂ) (z : Fin k → 𝒜.H μ) :
    uOf ((∑ i, c i • z i : 𝒜.H μ) : Lp (Jet (m + 1)) 2 μ) =ᵐ[μ]
      fun x => ∑ i, c i * uOf (z i : Lp (Jet (m + 1)) 2 μ) x := by
  have e : ((∑ i, c i • z i : 𝒜.H μ) : Lp (Jet (m + 1)) 2 μ) =
      ∑ i, c i • (z i : Lp (Jet (m + 1)) 2 μ) := by
    simp [Submodule.coe_sum]
  filter_upwards [coeFn_lp_sum Finset.univ c (fun i => (z i : Lp (Jet (m + 1)) 2 μ))] with x hx
  simp only [uOf]
  rw [e, hx]
  simp [smul_eq_mul]

/-- **Assembly.** The Fredholm alternative from the analytic properties of `H`. -/
theorem dirichletFredholm_of_premises (hc : 𝒜.Coeffs g μ A q Λ Q)
    (hF : ∀ a ∈ 𝒜.H μ, H1Zero (uOf a) (𝒜.DuOf a))
    (hI : ∀ a ∈ 𝒜.H μ, uOf a =ᵐ[μ] 0 → a = 0)
    (hD : ∀ u Du, H1Zero u Du →
      ∃ a ∈ 𝒜.H μ, (a : M → Jet (m + 1)) =ᵐ[μ] 𝒜.jet u Du)
    (hK : IsCompactOperator (KH 𝒜 μ)) :
    DirichletFredholm g μ A q := by
  have hG : ∀ z : 𝒜.H μ, cG (m := m) Λ * ‖z‖ ^ 2 ≤
      (hc.BH z (𝒜.σ μ z)).re + CG (m := m) Λ Q * ‖KH 𝒜 μ z‖ ^ 2 := fun z =>
    hc.garding (z : Lp (Jet (m + 1)) 2 μ)
  obtain ⟨k, z, w, hz0, hzli, hzsp, hw0, hwli, hwsp, hsolv⟩ :=
    bilinear_fredholm_alternative (𝒜.σ μ) (𝒜.σ_σ μ) hc.BH (KH 𝒜 μ) hK hc.cG_pos
      hc.CG_nonneg hG
  -- vanishing on smooth jets extends to `H`
  have ext0 : ∀ f : 𝒜.H μ →L[ℂ] ℂ, (∀ v : testSub m M, f ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩ = 0) →
      ∀ y, f y = 0 := by
    intro f hf y
    have := H_ext 𝒜 μ f.continuous continuous_const hf
    exact congrFun this y
  have extF : ∀ f f' : 𝒜.H μ →L[ℂ] ℂ,
      (∀ v : testSub m M, f ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩ = f' ⟨𝒜.ι μ v, 𝒜.ι_mem_H μ v⟩) →
      ∀ y, f y = f' y := by
    intro f f' hf y
    exact congrFun (H_ext 𝒜 μ f.continuous f'.continuous hf) y
  have linIndep : ∀ zz : Fin k → 𝒜.H μ, LinearIndependent ℂ zz → ∀ c : Fin k → ℂ,
      (fun x => ∑ i, c i * uOf (zz i : Lp (Jet (m + 1)) 2 μ) x) =ᵐ[μ] 0 → c = 0 := by
    intro zz hli c h0
    have ha := hI _ (∑ i, c i • zz i).2 ((uOf_sum c zz).trans h0)
    have ha' : ∑ i, c i • zz i = 0 := Subtype.ext ha
    funext i
    exact Fintype.linearIndependent_iff.1 hli c ha' i
  refine ⟨k, fun i => uOf (z i : Lp (Jet (m + 1)) 2 μ), fun i => uOf (w i : Lp (Jet (m + 1)) 2 μ),
    fun i => 𝒜.DuOf (z i : Lp (Jet (m + 1)) 2 μ), fun i => 𝒜.DuOf (w i : Lp (Jet (m + 1)) 2 μ),
    ?_, linIndep z hzli, ?_, ?_, linIndep w hwli, ?_, ?_⟩
  · -- forward kernel
    intro i
    refine ⟨hF _ (z i).2, fun v hv hb => ?_⟩
    rw [← hc.BH_ι (z i) ⟨v, hv, hb⟩, hz0 i]
    simp
  · -- forward spanning
    rintro u Du ⟨hH1, htest⟩
    obtain ⟨a, haH, hae⟩ := hD u Du hH1
    have hB : ∀ y, hc.BH ⟨a, haH⟩ y = 0 := ext0 _ fun v => by
      rw [hc.BH_apply, ← greenPair_of_ae ⟨a, haH⟩ hae v, htest v v.2.1 v.2.2]
      simp
    obtain ⟨c, hcz⟩ := hzsp ⟨a, haH⟩ hB
    refine ⟨c, ?_⟩
    have e : a = ((∑ i, c i • z i : 𝒜.H μ) : Lp (Jet (m + 1)) 2 μ) := congrArg Subtype.val hcz
    have h2 := uOf_sum c z
    rw [← e] at h2
    filter_upwards [hae, h2] with x hx hx2
    rw [← hx2]
    simp only [uOf, hx, jet, jetAt_none]
  · -- transpose kernel
    intro i
    refine ⟨hF _ (w i).2, fun v hv hb => ?_⟩
    rw [greenPair_neg_H (w i) ⟨v, hv, hb⟩]
    have := hw0 i ⟨𝒜.ι μ ⟨v, hv, hb⟩, 𝒜.ι_mem_H μ _⟩
    rw [hc.BH_apply] at this
    rw [this]; simp
  · -- transpose spanning
    rintro u Du ⟨hH1, htest⟩
    obtain ⟨a, haH, hae⟩ := hD u Du hH1
    have hB : ∀ y, hc.BH y ⟨a, haH⟩ = 0 := ext0 (hc.BH.flip ⟨a, haH⟩) fun v => by
      rw [ContinuousLinearMap.flip_apply, hc.BH_apply, ← greenPair_neg_of_ae ⟨a, haH⟩ hae v,
        htest v v.2.1 v.2.2]
      simp
    obtain ⟨c, hcz⟩ := hwsp ⟨a, haH⟩ hB
    refine ⟨c, ?_⟩
    have e : a = ((∑ i, c i • w i : 𝒜.H μ) : Lp (Jet (m + 1)) 2 μ) := congrArg Subtype.val hcz
    have h2 := uOf_sum c w
    rw [← e] at h2
    filter_upwards [hae, h2] with x hx hx2
    rw [← hx2]
    simp only [uOf, hx, jet, jetAt_none]
  · -- solvability
    intro F hF2
    have hiff := hsolv (ellF 𝒜 μ hF2)
    simp only [ellF_apply] at hiff
    rw [← hiff]
    constructor
    · rintro ⟨u, Du, hH1, htest⟩
      obtain ⟨a, haH, hae⟩ := hD u Du hH1
      refine ⟨⟨a, haH⟩, fun y => ?_⟩
      have := extF (hc.BH ⟨a, haH⟩) (ellF 𝒜 μ hF2) (fun v => by
        rw [hc.BH_apply, ← greenPair_of_ae ⟨a, haH⟩ hae v, htest v v.2.1 v.2.2, ellF_ι]) y
      rw [this, ellF_apply]
    · rintro ⟨a, ha⟩
      refine ⟨uOf (a : Lp (Jet (m + 1)) 2 μ), 𝒜.DuOf (a : Lp (Jet (m + 1)) 2 μ), hF _ a.2,
        fun v hv hb => ?_⟩
      rw [← hc.BH_ι a ⟨v, hv, hb⟩, ha]
      rw [← ellF_apply hF2]
      exact ellF_ι (𝒜 := 𝒜) hF2 ⟨v, hv, hb⟩

end FinAtlas

end LocalCalderon
