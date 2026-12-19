module

public import Proof.LocalCalderon.GlobalN1Model
public import Proof.LocalCalderon.GlobalT1Orth
public import Proof.LocalCalderon.WeakGreen
import Mathlib

/-! # N1.E1 `pair_boundary`

The Cauchy relation between the two sides.  `DataInclusion` supplies an auxiliary solution `vt`
on `N` for the data `(A', q')`; the pairing of `vt` with the transpose solution `v` is computed
in two ways.  Both solutions are `H²`, so their difference from smooth lifts of their traces is
in `H¹₀` (density of smooth zero-trace functions), and each solution annihilates `H¹₀`.  The
symmetry `Epw_neg_swap` of the pointwise form identifies the two pairings. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.GlobalN1.E1
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal
open LocalCalderon

section Aux

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

local notation "J" => 𝓡∂ (m + 1)

/-- `u - k` is an `H¹` function with zero trace when `u` is `H²` with trace `k`. -/
theorem h1Zero_sub {u : M → ℂ} {Du : Form (m + 1) M} {k : M → ℂ}
    (hk : ContMDiff J 𝓘(ℝ, ℂ) ∞ k) (hu : H2Trace u Du k) :
    H1Zero (fun x => u x - k x) (Du - dform k) := by
  intro p
  obtain ⟨h1, h2, h3⟩ := H2Trace.zeroTrace_data hk hu p
  refine ⟨h1, fun i => ⟨h2 i, ?_⟩, h3 0⟩
  exact ((hu p).2.1 i).1.2.sub (hasWeakLineDerivOn_dhk hk p i)

variable (𝒜 : FinAtlas (m + 1) M)

theorem jet_sub_pw (u : M → ℂ) (Du : Form (m + 1) M) (k : M → ℂ) (x : M) :
    𝒜.jet (fun x => u x - k x) (Du - dform k) x = 𝒜.jet u Du x - 𝒜.jet k (dform k) x := by
  ext o
  cases o with
  | none => rfl
  | some j => rfl

theorem jet_sub_smooth {k₁ k₂ : M → ℂ} (h₁ : ContMDiff J 𝓘(ℝ, ℂ) ∞ k₁)
    (h₂ : ContMDiff J 𝓘(ℝ, ℂ) ∞ k₂) (x : M) :
    𝒜.jet (k₁ - k₂) (dform (k₁ - k₂)) x = 𝒜.jet k₁ (dform k₁) x - 𝒜.jet k₂ (dform k₂) x := by
  have e : k₁ - k₂ = k₁ + (-1 : ℂ) • k₂ := by
    funext y; simp [sub_eq_add_neg]
  have h2' : ContMDiff J 𝓘(ℝ, ℂ) ∞ ((-1 : ℂ) • k₂) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (-1 : ℂ) * z) :=
      (contDiff_const.mul contDiff_id).contMDiff
    exact h1.comp h₂
  rw [e, 𝒜.jet_add h₁ h2', 𝒜.jet_smul h₂]
  simp [sub_eq_add_neg]

variable {g : Metric (m + 1) M} {μ : Measure M} [IsFiniteMeasure μ]
  {A : Form (m + 1) M} {q : M → ℂ} {Λ Q : ℝ}

theorem exists_H (hμ : MetricVolume g μ) (hc : 𝒜.Coeffs g μ A q Λ Q)
    {z : M → ℂ} {Dz : Form (m + 1) M} {k : M → ℂ} (hk : ContMDiff J 𝓘(ℝ, ℂ) ∞ k)
    (hz : H2Trace z Dz k) :
    ∃ a ∈ 𝒜.H μ, (a : M → Jet (m + 1)) =ᵐ[μ]
      fun x => 𝒜.jet z Dz x - 𝒜.jet k (dform k) x := by
  obtain ⟨a, haH, hae⟩ := 𝒜.exists_mem_H_of_density hμ (fun x i j => (hc.hΛ x i j).1)
    (SmoothDens.smoothDensity g hμ) (h1Zero_sub hk hz)
  exact ⟨a, haH, hae.trans (Eventually.of_forall fun x => jet_sub_pw 𝒜 z Dz k x)⟩

theorem memLp_jet2 (hμ : MetricVolume g μ) (hc : 𝒜.Coeffs g μ A q Λ Q)
    {z : M → ℂ} {Dz : Form (m + 1) M} {k : M → ℂ} (hk : ContMDiff J 𝓘(ℝ, ℂ) ∞ k)
    (hz : H2Trace z Dz k) : MemLp (𝒜.jet z Dz) 2 μ := by
  obtain ⟨a, haH, hae⟩ := exists_H 𝒜 hμ hc hk hz
  have h1 : MemLp (fun x => (a : M → Jet (m + 1)) x + 𝒜.jet k (dform k) x) 2 μ :=
    (Lp.memLp a).add (𝒜.memLp_jet hk)
  refine h1.ae_eq ?_
  filter_upwards [hae] with x hx
  rw [hx]; simp

theorem greenPair_eq_Bt (hμ : MetricVolume g μ) (hc : 𝒜.Coeffs g μ A q Λ Q)
    {u : M → ℂ} {Du : Form (m + 1) M} {k₀ : M → ℂ} (hk₀ : ContMDiff J 𝓘(ℝ, ℂ) ∞ k₀)
    (hu : H2Trace u Du k₀) {k : M → ℂ} (hk : ContMDiff J 𝓘(ℝ, ℂ) ∞ k) :
    greenPair g μ A q u Du k =
      hc.Bt ((memLp_jet2 𝒜 hμ hc hk₀ hu).toLp _) ((𝒜.memLp_jet (μ := μ) hk).toLp _) := by
  rw [𝒜.greenPair_eq g, hc.Bt_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_jet2 𝒜 hμ hc hk₀ hu),
    MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) hk)] with x h1 h2
  rw [h1, h2]

theorem Bt_vanish (hμ : MetricVolume g μ) (hc : 𝒜.Coeffs g μ A q Λ Q)
    {u : M → ℂ} {Du : Form (m + 1) M} {k₀ : M → ℂ} (hk₀ : ContMDiff J 𝓘(ℝ, ℂ) ∞ k₀)
    (hu : H2Trace u Du k₀)
    (hsol : ∀ w : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ w → EqOn w 0 ((J).boundary M) →
      greenPair g μ A q u Du w = 0)
    (a : Lp (Jet (m + 1)) 2 μ) (ha : a ∈ 𝒜.H μ) :
    hc.Bt ((memLp_jet2 𝒜 hμ hc hk₀ hu).toLp _) a = 0 := by
  let ℓ : 𝒜.H μ →L[ℂ] ℂ := (hc.Bt ((memLp_jet2 𝒜 hμ hc hk₀ hu).toLp _)).comp (𝒜.H μ).subtypeL
  have := FinAtlas.H_ext 𝒜 μ (f := ℓ) (g := fun _ => 0) ℓ.continuous continuous_const
    (fun v => by
      show hc.Bt ((memLp_jet2 𝒜 hμ hc hk₀ hu).toLp _)
        ((𝒜.memLp_jet (μ := μ) v.2.1).toLp _) = 0
      rw [← greenPair_eq_Bt 𝒜 hμ hc hk₀ hu v.2.1]
      exact hsol v v.2.1 v.2.2)
  exact congrFun this ⟨a, ha⟩

/-- Pairing of an `H²` solution with an `H²` function equals the pairing against the smooth
lift of the latter's trace. -/
theorem pairing_eq_green (hμ : MetricVolume g μ) (hc : 𝒜.Coeffs g μ A q Λ Q)
    {u : M → ℂ} {Du : Form (m + 1) M} {k₀ : M → ℂ} (hk₀ : ContMDiff J 𝓘(ℝ, ℂ) ∞ k₀)
    (hu : H2Trace u Du k₀)
    (hsol : ∀ w : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ w → EqOn w 0 ((J).boundary M) →
      greenPair g μ A q u Du w = 0)
    {z : M → ℂ} {Dz : Form (m + 1) M} {k : M → ℂ} (hk : ContMDiff J 𝓘(ℝ, ℂ) ∞ k)
    (hz : H2Trace z Dz k) :
    ∫ x, 𝒜.Epw g A q x (𝒜.jet u Du x) (𝒜.jet z Dz x) ∂μ = greenPair g μ A q u Du k := by
  have hmem : (memLp_jet2 𝒜 hμ hc hk hz).toLp _ - (𝒜.memLp_jet (μ := μ) hk).toLp _ ∈ 𝒜.H μ := by
    obtain ⟨a, haH, hae⟩ := exists_H 𝒜 hμ hc hk hz
    have : (memLp_jet2 𝒜 hμ hc hk hz).toLp _ - (𝒜.memLp_jet (μ := μ) hk).toLp _ = a := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((memLp_jet2 𝒜 hμ hc hk hz).toLp _)
        ((𝒜.memLp_jet (μ := μ) hk).toLp _),
        MemLp.coeFn_toLp (memLp_jet2 𝒜 hμ hc hk hz),
        MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) hk), hae] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
    rw [this]; exact haH
  have h0 := Bt_vanish 𝒜 hμ hc hk₀ hu hsol _ hmem
  rw [map_sub, sub_eq_zero] at h0
  rw [greenPair_eq_Bt 𝒜 hμ hc hk₀ hu hk, ← h0, hc.Bt_apply]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_jet2 𝒜 hμ hc hk₀ hu),
    MemLp.coeFn_toLp (memLp_jet2 𝒜 hμ hc hk hz)] with x h1 h2
  rw [h1, h2]

/-- Smooth lifts of a trace may be exchanged when they agree on the boundary. -/
theorem greenPair_congr_boundary (hμ : MetricVolume g μ) (hc : 𝒜.Coeffs g μ A q Λ Q)
    {u : M → ℂ} {Du : Form (m + 1) M} {k₀ : M → ℂ} (hk₀ : ContMDiff J 𝓘(ℝ, ℂ) ∞ k₀)
    (hu : H2Trace u Du k₀)
    (hsol : ∀ w : M → ℂ, ContMDiff J 𝓘(ℝ, ℂ) ∞ w → EqOn w 0 ((J).boundary M) →
      greenPair g μ A q u Du w = 0)
    {k₁ k₂ : M → ℂ} (h₁ : ContMDiff J 𝓘(ℝ, ℂ) ∞ k₁) (h₂ : ContMDiff J 𝓘(ℝ, ℂ) ∞ k₂)
    (hb : EqOn k₁ k₂ ((J).boundary M)) :
    greenPair g μ A q u Du k₁ = greenPair g μ A q u Du k₂ := by
  have hd : ContMDiff J 𝓘(ℝ, ℂ) ∞ (k₁ - k₂) := h₁.sub h₂
  have hmem : (𝒜.memLp_jet (μ := μ) h₁).toLp _ - (𝒜.memLp_jet (μ := μ) h₂).toLp _ ∈ 𝒜.H μ := by
    have : (𝒜.memLp_jet (μ := μ) h₁).toLp _ - (𝒜.memLp_jet (μ := μ) h₂).toLp _ =
        𝒜.ι μ ⟨k₁ - k₂, hd, fun x hx => by simp [hb hx]⟩ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub ((𝒜.memLp_jet (μ := μ) h₁).toLp _)
        ((𝒜.memLp_jet (μ := μ) h₂).toLp _),
        MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) h₁),
        MemLp.coeFn_toLp (𝒜.memLp_jet (μ := μ) h₂),
        𝒜.coeFn_ι μ ⟨k₁ - k₂, hd, fun x hx => by simp [hb hx]⟩] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
      exact (jet_sub_smooth 𝒜 h₁ h₂ x).symm
    rw [this]; exact 𝒜.ι_mem_H μ _
  have h0 := Bt_vanish 𝒜 hμ hc hk₀ hu hsol _ hmem
  rw [map_sub, sub_eq_zero] at h0
  rw [greenPair_eq_Bt 𝒜 hμ hc hk₀ hu h₁, greenPair_eq_Bt 𝒜 hμ hc hk₀ hu h₂, h0]

end Aux


open LocalCalderon.Global in
/-- **N1.E1 `pair_boundary`** (TeX 1750), weak form. -/
theorem pair_boundary (n : ℕ) [NeZero n] (M N : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] : PairBoundaryStmt n M N := by
  unfold PairBoundaryStmt
  intro _ _ _ _ _ _ _ _ _ _ _ _ hn g g' μ ν hμ hν Γ Δ hΓ hΔ ι hι A A' hA hA' q q' hq hq'
    hD u Du h hu v Dv l hv a b ha hb hal hhb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  haveI : IsFiniteMeasure ν := hν.isFiniteMeasure
  obtain ⟨𝒜⟩ := exists_finAtlas (n := m + 1) (M := N)
  have hq'm : MemLp q' ⊤ ν := by
    have hcont : Continuous q' := hq'.continuous
    obtain ⟨C, hC⟩ := (isCompact_univ).exists_bound_of_continuousOn hcont.continuousOn
    exact MemLp.of_bound hcont.aestronglyMeasurable C
      (Eventually.of_forall fun x => hC x (mem_univ x))
  obtain ⟨Λ, hc⟩ := 𝒜.exists_coeffs g' hA' hq'm
  have hcn := hc.neg
  obtain ⟨hl, hv2, hvsol⟩ := hv
  obtain ⟨vt, Dvt, lt, ⟨hlt, hvt2, hvtsol⟩, hhl, hDI⟩ := hD u Du h hu
  -- step 1: data inclusion
  have step1 := hDI a l ha hl hal
  -- step 2: the two pairings
  have X1 : ∫ x, 𝒜.Epw g' (A') q' x (𝒜.jet vt Dvt x) (𝒜.jet v Dv x) ∂ν =
      greenPair g' ν A' q' vt Dvt l :=
    E1.pairing_eq_green 𝒜 hν hc hlt.1 hvt2 hvtsol hl.1 hv2
  have X2 : ∫ x, 𝒜.Epw g' (-A') q' x (𝒜.jet v Dv x) (𝒜.jet vt Dvt x) ∂ν =
      greenPair g' ν (-A') q' v Dv lt :=
    E1.pairing_eq_green 𝒜 hν hcn hl.1 hv2 hvsol hlt.1 hvt2
  have X12 : ∫ x, 𝒜.Epw g' (-A') q' x (𝒜.jet v Dv x) (𝒜.jet vt Dvt x) ∂ν =
      ∫ x, 𝒜.Epw g' (A') q' x (𝒜.jet vt Dvt x) (𝒜.jet v Dv x) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x => FinAtlas.Epw_neg_swap 𝒜 g' A' q' x _ _)
  -- step 3: the two lifts agree on the boundary
  have hbd : EqOn lt b ((𝓡∂ (m + 1)).boundary N) := by
    intro y hy
    by_cases hyΔ : y ∈ Δ
    · obtain ⟨x, hxΓ, rfl⟩ := hι.1.surjOn hyΔ
      have e1 := hhl hxΓ
      have e2 := hhb hxΓ
      simp only [Function.comp] at e1 e2
      rw [← e1, e2]
    · have h1 : lt y = 0 := by
        have := hlt.2
        have hn : (⟨y, hy⟩ : (𝓡∂ (m + 1)).boundary N) ∉
            tsupport (fun x : (𝓡∂ (m + 1)).boundary N => lt x) := fun hh => hyΔ (this hh)
        exact image_eq_zero_of_notMem_tsupport (f := fun x : (𝓡∂ (m + 1)).boundary N => lt x) hn
      have h2 : b y = 0 := by
        have := hb.2
        have hn : (⟨y, hy⟩ : (𝓡∂ (m + 1)).boundary N) ∉
            tsupport (fun x : (𝓡∂ (m + 1)).boundary N => b x) := fun hh => hyΔ (this hh)
        exact image_eq_zero_of_notMem_tsupport (f := fun x : (𝓡∂ (m + 1)).boundary N => b x) hn
      rw [h1, h2]
  have step3 : greenPair g' ν (-A') q' v Dv lt = greenPair g' ν (-A') q' v Dv b :=
    E1.greenPair_congr_boundary 𝒜 hν hcn hl.1 hv2 hvsol hlt.1 hb.1 hbd
  rw [step1, ← X1, ← X12, X2, step3]

end LocalCalderon.GlobalN1.E1
