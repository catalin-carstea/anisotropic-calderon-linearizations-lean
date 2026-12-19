module

-- Adapted from writers/global-g8-2/Proof/LocalCalderon/GlobalG8BdryIter.lean (anisotropic-calderon-linearizations)
public import Proof.LocalCalderon.GlobalG8Interior
public import Proof.LocalCalderon.GlobalG11G8Boundary
public import TauCeti.Analysis.Sobolev.Wkp.SobolevEmbedding
import Mathlib
@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G8
open TauCeti _root_.MeasureTheory Set TopologicalSpace Metric Filter Module
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff

section Bdry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

local notation "V" => WithLp 2 (ℝ × E)

/-- The zero-trace hypothesis, in the form of Tau Ceti's boundary estimate. -/
def Zero (Ω U : Opens V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Wkp (volume : Measure V) Ω p 2) : Prop :=
  ∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∃ v : W1p0 (volume : Measure V) Ω p,
      W1p.value (v : W1p volume Ω p) =ᵐ[volume.restrict (Ω : Set V)]
        fun x => ψ x * Wkp.value 2 u x

/-- Zero boundary values restrict to a smaller piece of the flat boundary. -/
theorem zero_restrict {Ω U U' B : Opens V} (hU' : (U' : Set V) ⊆ U) (hB : B = Ω ⊓ U')
    (hBΩ : B ≤ Ω) {u : Wkp (volume : Measure V) Ω p 2} (hu : Zero Ω U p u) :
    Zero B U' p (Wkp.restrictL hBΩ 2 u) := by
  subst hB
  intro ψ hψ hψc hψs
  have hu' : ∀ χ : V → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∃ v : W1p0 (volume : Measure V) Ω p, W1p.value (v : W1p volume Ω p)
        =ᵐ[volume.restrict (Ω : Set V)] fun x => χ x * W1p.value (Wkp.firstOrder 1 u) x := by
    intro χ h1 h2 h3
    obtain ⟨v, hv⟩ := hu χ h1 h2 h3
    refine ⟨v, ?_⟩
    simpa only [Wkp.value_firstOrder] using hv
  obtain ⟨v, hv⟩ := W1p.exists_w1p0_value_ae_eq_mul_restrictL hU' hu' hψ hψc hψs
  refine ⟨v, ?_⟩
  filter_upwards [hv, W1p.value_restrictL_ae (inf_le_left : Ω ⊓ U' ≤ Ω) (Wkp.firstOrder 1 u),
    Wkp.value_restrictL_ae hBΩ 2 u] with x h1 h2 h3
  rw [h1, h3, h2, Wkp.value_firstOrder]


/-- **The boundary Sobolev step.** -/
theorem sob_step_bdry {a : ℝ} {Ω U : Opens V}
    (hΩU : (Ω : Set V) ∩ U = (normalHalfSpace (E := E) a : Set V) ∩ U)
    (hpn : p < (finrank ℝ V : ℝ≥0∞)) {x₀ : V} (hx₀ : x₀ ∈ U)
    (u : Wkp (volume : Measure V) Ω p 2) (hu0 : Zero Ω U p u) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ (_ : Fact (1 ≤ (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹)),
      MemLp (Wkp.value 2 u : V → ℝ) (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹
        (volume.restrict ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)) ∧
      MemLp (grad u : V → V) (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹
        (volume.restrict ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)) := by
  obtain ⟨r0, hr0, hr0U⟩ := Metric.isOpen_iff.1 U.isOpen x₀ hx₀
  set r := r0 / 3 with hrdef
  have hr : 0 < r := by positivity
  set K := closedBall x₀ (2 * r) with hKdef
  have hKU : K ⊆ U := (closedBall_subset_ball (by linarith : 2 * r < r0)).trans hr0U
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨zeta, hzeta, -, hone, hcpt, hts⟩ := (isCompact_closedBall x₀ r).exists_contDiff_cutoff
    isOpen_ball (closedBall_subset_ball (by linarith : r < 2 * r))
  have htsK : tsupport zeta ⊆ K := hts.trans ball_subset_closedBall
  obtain ⟨W, hW0, hWv, -, -⟩ :=
    exists_wkp_normalHalfSpace_value_ae_eq_indicator_mul hΩU hKc hKU hzeta hcpt htsK u hu0
  obtain ⟨w, hwv, -⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection W hW0
  have hinv : (finrank ℝ V : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.2 hpn
  have hexp : (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹⁻¹ + (finrank ℝ V : ℝ≥0∞)⁻¹ = p⁻¹ := by
    rw [inv_inv, tsub_add_cancel_of_le hinv.le]
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_top (μ := (volume : Measure V))
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hinv).ne') hexp 1
  set B : Opens V := Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ with hBdef
  have hBΩ : B ≤ Ω := inf_le_left
  have hBH : B ≤ normalHalfSpace (E := E) a := fun x hx =>
    ((hΩU ▸ ⟨hx.1, hKU (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith : r ≤ 2 * r)) hx.2)⟩ :
      x ∈ (normalHalfSpace (E := E) a : Set V) ∩ U)).1
  have hwu : (Wkp.value 2 w : V → ℝ) =ᵐ[volume.restrict (B : Set V)] Wkp.value 2 u := by
    filter_upwards [ae_restrict_of_ae hwv, ae_mono (Measure.restrict_mono hBH le_rfl) hWv,
      ae_restrict_mem B.isOpen.measurableSet] with x h1 h2 hx
    rw [h1, indicator_of_mem (hBH hx),
      indicator_of_notMem (normalReflection_notMem_normalHalfSpace (hBH hx)), sub_zero, h2,
      indicator_of_mem hx.1, interior_subset (hone (ball_subset_closedBall hx.2)), one_mul]
  refine ⟨r, hr, (ball_subset_ball (by linarith : r ≤ r0)).trans hr0U, inferInstance, ?_, ?_⟩
  · have h1 : MemLp (Wkp.value 1 (T w) : V → ℝ) (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹ volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (Wkp.value 1 (T w))
    have h2 : (Wkp.value 1 (T w) : V → ℝ) =ᵐ[volume.restrict (B : Set V)] Wkp.value 2 u :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae (hT w)) hwu
    exact (h1.mono_measure Measure.restrict_le_self).ae_eq h2
  · have h1 : (Wkp.value (0 + 1) (T w) : V → ℝ) =ᵐ[volume]
        Wkp.value (0 + 1) (Wkp.lowerOrder 1 w) :=
      Filter.EventuallyEq.trans (hT w) (by rw [Wkp.value_succ 1 w])
    have h2 : (Wkp.iteratedGradient 0 (T w) : V → IteratedGradient V 0) =ᵐ[volume]
        Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 w) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Wkp.iteratedGradient_ae_eq_of_value_ae_eq (mu := (volume : Measure V))
          (Omega := ⊤) 0 (z₁ := T w) (z₂ := Wkp.lowerOrder 1 w)
          (by simpa only [Opens.coe_top, Measure.restrict_univ] using h1)
    have h3 : (grad w : V → V) =ᵐ[volume.restrict (B : Set V)] grad u :=
      grad_agree (U := B) le_top hBΩ hwu
    have h4 : MemLp (Wkp.iteratedGradient 0 (T w) : V → IteratedGradient V 0)
        (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹ volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.memLp (Wkp.iteratedGradient 0 (T w))
    exact (h4.mono_measure Measure.restrict_le_self).ae_eq
      (Filter.EventuallyEq.trans (ae_restrict_of_ae h2) h3)


theorem step_bdry {ι : Type*} [Fintype ι] {a : ℝ} {Ω U : Opens V}
    (hΩU : (Ω : Set V) ∩ U = (normalHalfSpace (E := E) a : Set V) ∩ U)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hpn : p < (finrank ℝ V : ℝ≥0∞))
    {A : V → V →L[ℝ] V} (hA : AEStronglyMeasurable A (volume.restrict (Ω : Set V)))
    (hcont : ∀ x ∈ U, ContinuousWithinAt A Ω x)
    (hell : ∀ x ∈ U, x ∈ closure (Ω : Set V) → ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (u : ι → Wkp (volume : Measure V) Ω p 2) (hu0 : ∀ l, Zero Ω U p (u l)) (f : ι → V → ℝ)
    (hfm : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω : Set V)))
    (htr : ∀ l, ∀ᵐ x ∂(volume.restrict (Ω : Set V)),
      traceCLM ℝ V (A x ∘L Wkp.iteratedGradient 1 (u l) x) = f l x)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : Dom C (Ω : Set V) (fun k => Wkp.value 2 (u k)) (fun k => grad (u k)) f)
    {x₀ : V} (hx₀ : x₀ ∈ U) :
    ∃ ρ > 0, ball x₀ ρ ⊆ U ∧ ∃ (_ : Fact (1 ≤ (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹)),
      ∃ v : ι → Wkp (volume : Measure V) (Ω ⊓ ⟨ball x₀ ρ, isOpen_ball⟩)
          (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹ 2,
        (∀ l, Zero (Ω ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) ⟨ball x₀ ρ, isOpen_ball⟩ _ (v l)) ∧
        ∀ l, (Wkp.value 2 (v l) : V → ℝ) =ᵐ[volume.restrict
            ((Ω ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) : Set V)] Wkp.value 2 (u l) ∧
          (Wkp.iteratedGradient 1 (v l) : V → IteratedGradient V 1) =ᵐ[volume.restrict
            ((Ω ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) : Set V)] Wkp.iteratedGradient 1 (u l) := by
  obtain ⟨hq1, hqt⟩ := exponent_gain hp hpn
  have hFq : Fact (1 ≤ (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹) := ⟨hq1.le⟩
  obtain ⟨r0, hr0, hr0U⟩ := Metric.isOpen_iff.1 U.isOpen x₀ hx₀
  have hsob : ∀ l, ∃ r > 0, ball x₀ r ⊆ U ∧
      MemLp (Wkp.value 2 (u l) : V → ℝ) (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹
        (volume.restrict ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)) ∧
      MemLp (grad (u l) : V → V) (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹
        (volume.restrict ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)) := fun l => by
    obtain ⟨r, hr, hrU, -, h1, h2⟩ := sob_step_bdry hΩU hpn hx₀ (u l) (hu0 l)
    exact ⟨r, hr, hrU, h1, h2⟩
  choose r hr hrU hs1 hs2 using hsob
  obtain ⟨r1, hr1, hr1l⟩ := exists_pos_forall_le r hr
  set ρ1 := min r1 r0 with hρ1
  have hρ1pos : 0 < ρ1 := lt_min hr1 hr0
  have hρ1U : ball x₀ ρ1 ⊆ U := (ball_subset_ball (min_le_right _ _)).trans hr0U
  set U1 : Opens V := ⟨ball x₀ ρ1, isOpen_ball⟩ with hU1
  set Ω1 : Opens V := Ω ⊓ U1 with hΩ1
  have hΩ1Ω : Ω1 ≤ Ω := inf_le_left
  have hΩ1U1 : (Ω1 : Set V) ∩ U1 = (normalHalfSpace (E := E) a : Set V) ∩ U1 := by
    ext x
    have hx := Set.ext_iff.1 hΩU x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨(hx.1 ⟨h1, hρ1U h2⟩).1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨(hx.2 ⟨h1, hρ1U h2⟩).1, h2⟩, h2⟩
  have : IsFiniteMeasure (volume.restrict (Ω1 : Set V)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (inter_subset_right : (Ω1 : Set V) ⊆ ball x₀ ρ1))
        measure_ball_lt_top⟩
  have hΩ1sub : (Ω1 : Set V) ⊆ Ω := SetLike.coe_subset_coe.2 hΩ1Ω
  set u1 : ι → Wkp (volume : Measure V) Ω1 p 2 := fun l => Wkp.restrictL hΩ1Ω 2 (u l) with hu1
  have hu01 : ∀ l, Zero Ω1 U1 p (u1 l) := fun l =>
    zero_restrict (U := U) hρ1U rfl hΩ1Ω (hu0 l)
  have hvalV : ∀ l, (Wkp.value 2 (u1 l) : V → ℝ) =ᵐ[volume.restrict (Ω1 : Set V)]
      Wkp.value 2 (u l) := fun l => Wkp.value_restrictL_ae hΩ1Ω 2 (u l)
  have hD2V : ∀ l, (Wkp.iteratedGradient 1 (u1 l) : V → IteratedGradient V 1) =ᵐ[volume.restrict
      (Ω1 : Set V)] Wkp.iteratedGradient 1 (u l) := fun l =>
    Wkp.iteratedGradient_restrictL_ae hΩ1Ω 1 (u l)
  have hgradV : ∀ l, (grad (u1 l) : V → V) =ᵐ[volume.restrict (Ω1 : Set V)] grad (u l) :=
    fun l => by
      have := Wkp.iteratedGradient_restrictL_ae hΩ1Ω 0 (Wkp.lowerOrder 1 (u l))
      simpa only [hu1, grad, Wkp.lowerOrder_restrictL hΩ1Ω 1 (u l)] using this
  have hmono : ∀ l, (Ω1 : Set V) ⊆ (Ω ⊓ ⟨ball x₀ (r l), isOpen_ball⟩ : Opens V) := fun l x hx =>
    ⟨hx.1, ball_subset_ball ((min_le_left _ _).trans (hr1l l)) hx.2⟩
  have hsv : ∀ l, MemLp (Wkp.value 2 (u1 l) : V → ℝ) (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹
      (volume.restrict (Ω1 : Set V)) := fun l =>
    ((hs1 l).mono_measure (Measure.restrict_mono (hmono l) le_rfl)).ae_eq (hvalV l).symm
  have hsg : ∀ l, MemLp (grad (u1 l) : V → V) (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹
      (volume.restrict (Ω1 : Set V)) := fun l =>
    ((hs2 l).mono_measure (Measure.restrict_mono (hmono l) le_rfl)).ae_eq (hgradV l).symm
  have hfm1 : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω1 : Set V)) := fun l =>
    (hfm l).mono_measure (Measure.restrict_mono hΩ1sub le_rfl)
  have hdom1 : Dom C (Ω1 : Set V) (fun k => Wkp.value 2 (u1 k)) (fun k => grad (u1 k)) f :=
    (hdom.mono hΩ1sub).congr (fun k => (hvalV k).symm) (fun k => (hgradV k).symm)
  have hfq : ∀ l, MemLp (f l) (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹ (volume.restrict (Ω1 : Set V)) :=
    fun l => memLp_of_dom hC hdom1 hfm1 hsv hsg l
  have hx₀1 : x₀ ∈ U1 := Metric.mem_ball_self hρ1pos
  have hreg : ∀ l, ∃ ρ > 0, ball x₀ ρ ⊆ U1 ∧
      ∃ v : Wkp (volume : Measure V) (Ω1 ⊓ ⟨ball x₀ ρ, isOpen_ball⟩)
          (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹ 2,
        (Wkp.value 2 v : V → ℝ) =ᵐ[volume.restrict
            ((Ω1 ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) : Set V)] Wkp.value 2 (u1 l) ∧
        (Wkp.iteratedGradient 1 v : V → IteratedGradient V 1) =ᵐ[volume.restrict
            ((Ω1 ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) : Set V)] Wkp.iteratedGradient 1 (u1 l) ∧
        ∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball x₀ ρ →
          ∃ w : W1p0 (volume : Measure V) (Ω1 ⊓ ⟨ball x₀ ρ, isOpen_ball⟩)
              (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹,
            W1p.value (w : W1p volume (Ω1 ⊓ ⟨ball x₀ ρ, isOpen_ball⟩)
                (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹)
              =ᵐ[volume.restrict ((Ω1 ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) : Set V)]
              fun x => ψ x * Wkp.value 2 v x := fun l => by
    obtain ⟨ρ, hρ, hρU, v, h1, h2, h3⟩ := regularity_boundary hp hpt hq1 hqt a hΩ1U1
      (hA.mono_measure (Measure.restrict_mono hΩ1sub le_rfl)) hx₀1
      ((hcont x₀ hx₀).mono hΩ1sub)
      (fun h => hell x₀ hx₀ (closure_mono hΩ1sub h)) (u1 l) (f := f l) (hu01 l) (hfq l) (hsv l)
      (hsg l) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ1sub (htr l), hD2V l] with x h1 h2
        rw [h2]; exact h1)
    exact ⟨ρ, hρ, hρU, v, h1, h2, h3⟩
  choose ρ hρ hρU v hv1 hv2 hv3 using hreg
  obtain ⟨ρ', hρ', hρ'l⟩ := exists_pos_forall_le ρ hρ
  set ρ'' := min ρ' ρ1 with hρ''
  have hρ''pos : 0 < ρ'' := lt_min hρ' hρ1pos
  set B : Opens V := Ω ⊓ ⟨ball x₀ ρ'', isOpen_ball⟩ with hB
  have hρ''l : ∀ l, ρ'' ≤ ρ l := fun l => (min_le_left _ _).trans (hρ'l l)
  have hBΩ1 : (B : Set V) ⊆ (Ω1 : Set V) := fun x hx =>
    ⟨hx.1, ball_subset_ball (min_le_right _ _) hx.2⟩
  have hBle : ∀ l, B ≤ Ω1 ⊓ ⟨ball x₀ (ρ l), isOpen_ball⟩ := fun l x hx =>
    ⟨⟨hx.1, ball_subset_ball (min_le_right _ _) hx.2⟩, ball_subset_ball (hρ''l l) hx.2⟩
  have hBeq : ∀ l, B = (Ω1 ⊓ ⟨ball x₀ (ρ l), isOpen_ball⟩) ⊓ ⟨ball x₀ ρ'', isOpen_ball⟩ :=
    fun l => SetLike.ext fun x => by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨⟨h1, ball_subset_ball (min_le_right _ _) h2⟩, ball_subset_ball (hρ''l l) h2⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, _⟩, h2⟩
        exact ⟨h1, h2⟩
  refine ⟨ρ'', hρ''pos, (ball_subset_ball (min_le_right _ _)).trans hρ1U, hFq,
    fun l => Wkp.restrictL (hBle l) 2 (v l), fun l => ?_, fun l => ⟨?_, ?_⟩⟩
  · refine zero_restrict (U := ⟨ball x₀ (ρ l), isOpen_ball⟩) (ball_subset_ball (hρ''l l))
      (hBeq l) (hBle l) ?_
    intro ψ hψ hψc hψs
    exact hv3 l ψ hψ hψc hψs
  · refine Filter.EventuallyEq.trans (Wkp.value_restrictL_ae (hBle l) 2 (v l)) ?_
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 (hBle l)) (hv1 l)) ?_
    exact ae_restrict_of_ae_restrict_of_subset hBΩ1
      (hvalV l)
  · refine Filter.EventuallyEq.trans (Wkp.iteratedGradient_restrictL_ae (hBle l) 1 (v l)) ?_
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.2 (hBle l)) (hv2 l)) ?_
    exact ae_restrict_of_ae_restrict_of_subset hBΩ1
      (hD2V l)


/-- Odd reflection of the cutoff of `u`: a whole-space `W^{2,p}` function agreeing with `u` near a
boundary point. -/
theorem reflect_step {a : ℝ} {Ω U : Opens V}
    (hΩU : (Ω : Set V) ∩ U = (normalHalfSpace (E := E) a : Set V) ∩ U)
    {x₀ : V} (hx₀ : x₀ ∈ U)
    (u : Wkp (volume : Measure V) Ω p 2) (hu0 : Zero Ω U p u) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ w : Wkp (volume : Measure V) ⊤ p 2,
      (Wkp.value 2 w : V → ℝ) =ᵐ[volume.restrict
        ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)] Wkp.value 2 u := by
  obtain ⟨r0, hr0, hr0U⟩ := Metric.isOpen_iff.1 U.isOpen x₀ hx₀
  set r := r0 / 3 with hrdef
  have hr : 0 < r := by positivity
  set K := closedBall x₀ (2 * r) with hKdef
  have hKU : K ⊆ U := (closedBall_subset_ball (by linarith : 2 * r < r0)).trans hr0U
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨zeta, hzeta, -, hone, hcpt, hts⟩ := (isCompact_closedBall x₀ r).exists_contDiff_cutoff
    isOpen_ball (closedBall_subset_ball (by linarith : r < 2 * r))
  have htsK : tsupport zeta ⊆ K := hts.trans ball_subset_closedBall
  obtain ⟨W, hW0, hWv, -, -⟩ :=
    exists_wkp_normalHalfSpace_value_ae_eq_indicator_mul hΩU hKc hKU hzeta hcpt htsK u hu0
  obtain ⟨w, hwv, -⟩ := Wkp.exists_value_ae_eq_sub_comp_normalReflection W hW0
  set B : Opens V := Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ with hBdef
  have hBH : B ≤ normalHalfSpace (E := E) a := fun x hx =>
    ((hΩU ▸ ⟨hx.1, hKU (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith : r ≤ 2 * r)) hx.2)⟩ :
      x ∈ (normalHalfSpace (E := E) a : Set V) ∩ U)).1
  refine ⟨r, hr, (ball_subset_ball (by linarith : r ≤ r0)).trans hr0U, w, ?_⟩
  filter_upwards [ae_restrict_of_ae hwv, ae_mono (Measure.restrict_mono hBH le_rfl) hWv,
    ae_restrict_mem B.isOpen.measurableSet] with x h1 h2 hx
  rw [h1, indicator_of_mem (hBH hx),
    indicator_of_notMem (normalReflection_notMem_normalHalfSpace (hBH hx)), sub_zero, h2,
    indicator_of_mem hx.1, interior_subset (hone (ball_subset_closedBall hx.2)), one_mul]

/-- **Terminal boundary step** (`n < 2 p`): `u` is essentially bounded near a boundary point. -/
theorem terminal_bdry {ι : Type*} [Fintype ι] {a : ℝ} {Ω U : Opens V}
    (hΩU : (Ω : Set V) ∩ U = (normalHalfSpace (E := E) a : Set V) ∩ U)
    (hpn : (finrank ℝ V : ℝ≥0∞) < 2 * p) {x₀ : V} (hx₀ : x₀ ∈ U)
    (u : ι → Wkp (volume : Measure V) Ω p 2) (hu0 : ∀ l, Zero Ω U p (u l)) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ M : ℝ, ∀ l, ∀ᵐ x ∂(volume.restrict
        ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)), |Wkp.value 2 (u l) x| ≤ M := by
  have hone : ∀ l, ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ M : ℝ, ∀ᵐ x ∂(volume.restrict
      ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)), |Wkp.value 2 (u l) x| ≤ M := by
    intro l
    obtain ⟨r, hr, hrU, w, hw⟩ := reflect_step hΩU hx₀ (u l) (hu0 l)
    have hcont : ContinuousOn (MeasureTheory.preciseRepresentative volume (Wkp.value 2 w)) (⊤ : Opens V) :=
      Wkp.continuousOn_preciseRepresentative hpn w
    have hK : IsCompact (closedBall x₀ (r / 2)) := isCompact_closedBall _ _
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hcont.mono (fun _ _ => trivial))
    refine ⟨r / 2, by positivity, (ball_subset_ball (by linarith)).trans hrU, M, ?_⟩
    have hsub : ((Ω ⊓ ⟨ball x₀ (r / 2), isOpen_ball⟩ : Opens V) : Set V) ⊆
        ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V) := fun x hx =>
      ⟨hx.1, ball_subset_ball (by linarith) hx.2⟩
    have h1 : (Wkp.value 2 w : V → ℝ) =ᵐ[volume] MeasureTheory.preciseRepresentative volume (Wkp.value 2 w) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Wkp.ae_eq_preciseRepresentative (mu := (volume : Measure V)) 2 w
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae_restrict_of_subset hsub hw,
      ae_restrict_mem (Ω ⊓ ⟨ball x₀ (r / 2), isOpen_ball⟩ : Opens V).isOpen.measurableSet]
      with x hx1 hx2 hx3
    rw [← hx2, hx1]
    have := hM x (ball_subset_closedBall hx3.2)
    rwa [Real.norm_eq_abs] at this
  choose r hr hrU M hM using hone
  obtain ⟨r1, hr1, hr1l⟩ := exists_pos_forall_le r hr
  obtain ⟨r0, hr0, hr0U⟩ := Metric.isOpen_iff.1 U.isOpen x₀ hx₀
  refine ⟨min r1 r0, lt_min hr1 hr0, (ball_subset_ball (min_le_right _ _)).trans hr0U,
    ∑ l, |M l|, fun l => ?_⟩
  have hsub : ((Ω ⊓ ⟨ball x₀ (min r1 r0), isOpen_ball⟩ : Opens V) : Set V) ⊆
      ((Ω ⊓ ⟨ball x₀ (r l), isOpen_ball⟩ : Opens V) : Set V) := fun x hx =>
    ⟨hx.1, ball_subset_ball ((min_le_left _ _).trans (hr1l l)) hx.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hM l)] with x hx
  exact hx.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun l => |M l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)))


theorem bdry_iter {ι : Type*} [Fintype ι] (hn : 0 < finrank ℝ V) (m : ℕ) :
    ∀ {a : ℝ} {Ω U : Opens V}, (Ω : Set V) ∩ U = (normalHalfSpace (E := E) a : Set V) ∩ U →
    ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
    p⁻¹ < ((m : ℝ≥0∞) + 2) * (finrank ℝ V : ℝ≥0∞)⁻¹ →
    ∀ {A : V → V →L[ℝ] V}, AEStronglyMeasurable A (volume.restrict (Ω : Set V)) →
    (∀ x ∈ U, ContinuousWithinAt A Ω x) →
    (∀ x ∈ U, x ∈ closure (Ω : Set V) → ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ) →
    ∀ (u : ι → Wkp (volume : Measure V) Ω p 2), (∀ l, Zero Ω U p (u l)) → ∀ (f : ι → V → ℝ),
    (∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω : Set V))) →
    (∀ l, ∀ᵐ x ∂(volume.restrict (Ω : Set V)),
      traceCLM ℝ V (A x ∘L Wkp.iteratedGradient 1 (u l) x) = f l x) →
    ∀ {C : ℝ}, 0 ≤ C →
    Dom C (Ω : Set V) (fun k => Wkp.value 2 (u k)) (fun k => grad (u k)) f →
    ∀ {x₀ : V}, x₀ ∈ U →
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ M : ℝ, ∀ l, ∀ᵐ x ∂(volume.restrict
        ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)), |Wkp.value 2 (u l) x| ≤ M := by
  induction m with
  | zero =>
    intro a Ω U hΩU p _ hp hpt hs A hA hcont hell u hu0 f hfm htr C hC hdom x₀ hx₀
    simp only [Nat.cast_zero, zero_add] at hs
    exact terminal_bdry hΩU (lt_two_mul_of_inv_lt hs) hx₀ u hu0
  | succ m ih =>
    intro a Ω U hΩU p _ hp hpt hs A hA hcont hell u hu0 f hfm htr C hC hdom x₀ hx₀
    rcases lt_or_ge (p⁻¹) (2 * (finrank ℝ V : ℝ≥0∞)⁻¹) with h2 | h2
    · exact terminal_bdry hΩU (lt_two_mul_of_inv_lt h2) hx₀ u hu0
    · have hpn := lt_of_two_mul_inv_le hn h2
      obtain ⟨ρ, hρ, hρU, hFq, v, hv0, hv⟩ :=
        step_bdry hΩU hp hpt hpn hA hcont hell u hu0 f hfm htr hC hdom hx₀
      obtain ⟨hq1, hqt⟩ := exponent_gain hp hpn
      generalize hΩ' : (Ω ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) = Ω' at v hv0 hv
      have hΩ'Ω : Ω' ≤ Ω := by rw [← hΩ']; exact inf_le_left
      have hΩ'sub : (Ω' : Set V) ⊆ Ω := SetLike.coe_subset_coe.2 hΩ'Ω
      have hΩ'U' : (Ω' : Set V) ∩ (⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) =
          (normalHalfSpace (E := E) a : Set V) ∩ (⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) := by
        rw [← hΩ']
        ext x
        have hx := Set.ext_iff.1 hΩU x
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨(hx.1 ⟨h1, hρU h2⟩).1, h3⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨(hx.2 ⟨h1, hρU h2⟩).1, h2⟩, h2⟩
      have hvalv : ∀ k, (Wkp.value 2 (v k) : V → ℝ) =ᵐ[volume.restrict (Ω' : Set V)]
          Wkp.value 2 (u k) := fun k => (hv k).1
      have hgv : ∀ k, (grad (v k) : V → V) =ᵐ[volume.restrict (Ω' : Set V)] grad (u k) :=
        fun k => grad_agree (U := Ω') le_rfl hΩ'Ω (hv k).1
      have hdomv : Dom C (Ω' : Set V) (fun k => Wkp.value 2 (v k)) (fun k => grad (v k)) f :=
        (hdom.mono hΩ'sub).congr (fun k => (hvalv k).symm) (fun k => (hgv k).symm)
      have hfmv : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω' : Set V)) := fun l =>
        (hfm l).mono_measure (Measure.restrict_mono hΩ'sub le_rfl)
      have htrv : ∀ l, ∀ᵐ x ∂(volume.restrict (Ω' : Set V)),
          traceCLM ℝ V (A x ∘L Wkp.iteratedGradient 1 (v l) x) = f l x := by
        intro l
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ'sub (htr l), (hv l).2] with x h1 h2
        rw [h2]; exact h1
      have hs' : ((p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹)⁻¹ <
          ((m : ℝ≥0∞) + 2) * (finrank ℝ V : ℝ≥0∞)⁻¹ := by
        rw [inv_inv]
        refine ENNReal.sub_lt_of_lt_add ?_ ?_
        · exact (ENNReal.inv_lt_inv.2 hpn).le
        · calc p⁻¹ < (((m + 1 : ℕ) : ℝ≥0∞) + 2) * (finrank ℝ V : ℝ≥0∞)⁻¹ := hs
            _ = ((m : ℝ≥0∞) + 2) * (finrank ℝ V : ℝ≥0∞)⁻¹ + (finrank ℝ V : ℝ≥0∞)⁻¹ := by
              push_cast; ring
      have hx₀' : x₀ ∈ (⟨ball x₀ ρ, isOpen_ball⟩ : Opens V) := Metric.mem_ball_self hρ
      obtain ⟨ρ2, hρ2, hρ2U, M, hM⟩ :=
        ih (a := a) (Ω := Ω') (U := ⟨ball x₀ ρ, isOpen_ball⟩) hΩ'U' (p := (p⁻¹ - (finrank ℝ V : ℝ≥0∞)⁻¹)⁻¹) hq1 hqt hs'
          (A := A) (hA.mono_measure (Measure.restrict_mono hΩ'sub le_rfl))
          (fun x hx => (hcont x (hρU hx)).mono hΩ'sub)
          (fun x hx hcl => hell x (hρU hx) (closure_mono hΩ'sub hcl)) v hv0 f hfmv htrv hC hdomv
          (x₀ := x₀) hx₀'
      refine ⟨ρ2, hρ2, hρ2U.trans hρU, M, fun l => ?_⟩
      have hsub : ((Ω ⊓ ⟨ball x₀ ρ2, isOpen_ball⟩ : Opens V) : Set V) ⊆
          ((Ω' ⊓ ⟨ball x₀ ρ2, isOpen_ball⟩ : Opens V) : Set V) := by
        rw [← hΩ']
        exact fun x hx => ⟨⟨hx.1, hρ2U hx.2⟩, hx.2⟩
      have hsub' : ((Ω ⊓ ⟨ball x₀ ρ2, isOpen_ball⟩ : Opens V) : Set V) ⊆ (Ω' : Set V) := by
        rw [← hΩ']
        exact fun x hx => ⟨hx.1, hρ2U hx.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hM l),
        ae_restrict_of_ae_restrict_of_subset hsub' (hv l).1] with x h1 h2
      rw [← h2]; exact h1

/-- The boundary bootstrap: near every point of the flat boundary portion `U`, the solution is
essentially bounded. -/
theorem bdry_bdd {ι : Type*} [Fintype ι] (hn : 0 < finrank ℝ V) {a : ℝ} {Ω U : Opens V}
    (hΩU : (Ω : Set V) ∩ U = (normalHalfSpace (E := E) a : Set V) ∩ U)
    (hp : 1 < p) (hpt : p ≠ ⊤)
    {A : V → V →L[ℝ] V} (hA : AEStronglyMeasurable A (volume.restrict (Ω : Set V)))
    (hcont : ∀ x ∈ U, ContinuousWithinAt A Ω x)
    (hell : ∀ x ∈ U, x ∈ closure (Ω : Set V) → ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    (u : ι → Wkp (volume : Measure V) Ω p 2) (hu0 : ∀ l, Zero Ω U p (u l)) (f : ι → V → ℝ)
    (hfm : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω : Set V)))
    (htr : ∀ l, ∀ᵐ x ∂(volume.restrict (Ω : Set V)),
      traceCLM ℝ V (A x ∘L Wkp.iteratedGradient 1 (u l) x) = f l x)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : Dom C (Ω : Set V) (fun k => Wkp.value 2 (u k)) (fun k => grad (u k)) f)
    {x₀ : V} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ M : ℝ, ∀ l, ∀ᵐ x ∂(volume.restrict
        ((Ω ⊓ ⟨ball x₀ r, isOpen_ball⟩ : Opens V) : Set V)), |Wkp.value 2 (u l) x| ≤ M := by
  have hs : p⁻¹ < (((finrank ℝ V : ℕ) : ℝ≥0∞) + 2) * (finrank ℝ V : ℝ≥0∞)⁻¹ := by
    refine lt_trans ?_ (one_le_mul_inv hn)
    rw [← inv_one]; exact ENNReal.inv_lt_inv.2 hp
  exact bdry_iter hn (finrank ℝ V) hΩU hp hpt hs hA hcont hell u hu0 f hfm htr hC hdom hx₀

end Bdry
end LocalCalderon.G8
