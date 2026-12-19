module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Regularity
public import TauCeti.Analysis.Sobolev.Wkp.InteriorMorrey
public import TauCeti.Analysis.Sobolev.Wkp.Embedding
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Chain
import Mathlib

/-! **G8, interior Sobolev bootstrap.** -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G8
open TauCeti MeasureTheory Set TopologicalSpace Metric Module Filter
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The weak gradient of a `W^{2,p}` function. -/
abbrev grad {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp (volume : Measure E) Ω p 2) : E → E :=
  Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)

theorem grad_agree {Ω V U : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hUV : U ≤ V) (hUΩ : U ≤ Ω) {u : Wkp (volume : Measure E) Ω p 2}
    {v : Wkp (volume : Measure E) V q 2}
    (h : (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict (U : Set E)] Wkp.value 2 u) :
    (grad v : E → E) =ᵐ[volume.restrict (U : Set E)] grad u := by
  have h1 := Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq (mu := volume) hUV hUΩ 0
    (u := Wkp.lowerOrder 1 u) (v := Wkp.lowerOrder 1 v)
    (by rw [← Wkp.value_succ 1 v, ← Wkp.value_succ 1 u]; exact h)
  exact (Wkp.iteratedGradient_restrictL_ae hUV 0 (Wkp.lowerOrder 1 v)).symm.trans h1


/-- One Sobolev step on a ball with compact closure: `u` and `∇u` gain integrability `p ↦ p⋆`. -/
theorem sob_step {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpn : p < (finrank ℝ E : ℝ≥0∞))
    (u : Wkp (volume : Measure E) Ω p 2) {V : Opens E}
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω) :
    ∃ (_ : Fact (1 ≤ (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹)),
      MemLp (Wkp.value 2 u : E → ℝ) (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ (volume.restrict (V : Set E)) ∧
      MemLp (grad u : E → E) (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ (volume.restrict (V : Set E)) := by
  have hinv : (finrank ℝ E : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.2 hpn
  have hexp : (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹ := by
    rw [inv_inv, tsub_add_cancel_of_le hinv.le]
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T, hT⟩ := Wkp.exists_sobolevEmbeddingL_of_isCompact_closure (mu := volume)
    (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hinv).ne') hexp hVc hVΩ 1
  have hV : V ≤ Ω := SetLike.coe_subset_coe.1 (subset_closure.trans hVΩ)
  refine ⟨inferInstance, ?_, ?_⟩
  · have := Lp.memLp (Wkp.value 1 (T u))
    exact this.ae_eq ((hT u).trans (by exact Filter.EventuallyEq.rfl))
  · have h1 : (Wkp.value (0 + 1) (T u) : E → ℝ) =ᵐ[volume.restrict (V : Set E)]
        Wkp.value (0 + 1) (Wkp.restrictL hV 1 (Wkp.lowerOrder 1 u)) := by
      refine (hT u).trans ?_
      rw [Wkp.value_succ 1 u]
      exact (Wkp.value_restrictL_ae hV 1 (Wkp.lowerOrder 1 u)).symm
    have h2 := Wkp.iteratedGradient_ae_eq_of_value_ae_eq 0 h1
    have h3 := h2.trans (Wkp.iteratedGradient_restrictL_ae hV 0 (Wkp.lowerOrder 1 u))
    exact (Lp.memLp (Wkp.iteratedGradient 0 (T u))).ae_eq h3


theorem exponent_gain {p : ℝ≥0∞} (hp : 1 < p) (hpn : p < (finrank ℝ E : ℝ≥0∞)) :
    1 < (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ ∧ (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ ≠ ⊤ := by
  have hinv : (finrank ℝ E : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.2 hpn
  have hpos : 0 < p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹ := tsub_pos_of_lt hinv
  refine ⟨?_, ENNReal.inv_ne_top.2 hpos.ne'⟩
  rw [← ENNReal.inv_lt_inv, inv_inv, inv_one]
  calc p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹ ≤ p⁻¹ := tsub_le_self
    _ < 1 := by rw [← inv_one]; exact ENNReal.inv_lt_inv.2 hp

theorem exists_pos_forall_le {ι : Type*} [Finite ι] (ρ : ι → ℝ) (h : ∀ l, 0 < ρ l) :
    ∃ r > 0, ∀ l, r ≤ ρ l := by
  by_cases hι : Nonempty ι
  · obtain ⟨l₀, hl₀⟩ := Finite.exists_min ρ
    exact ⟨ρ l₀, h l₀, hl₀⟩
  · exact ⟨1, one_pos, fun l => (hι ⟨l⟩).elim⟩


/-- Domination of the right-hand sides by the unknowns. -/
def Dom {ι : Type*} [Fintype ι] (C : ℝ) (Ω : Set E) (val : ι → E → ℝ) (gr : ι → E → E)
    (f : ι → E → ℝ) : Prop :=
  ∀ l, ∀ᵐ x ∂(volume.restrict Ω), |f l x| ≤ C * (1 + ∑ k, (|val k x| + ‖gr k x‖))

theorem Dom.mono {ι : Type*} [Fintype ι] {C : ℝ} {Ω Ω' : Set E} (h : Ω' ⊆ Ω)
    {val : ι → E → ℝ} {gr : ι → E → E} {f : ι → E → ℝ} (hd : Dom C Ω val gr f) :
    Dom C Ω' val gr f := fun l => ae_restrict_of_ae_restrict_of_subset h (hd l)

theorem Dom.congr {ι : Type*} [Fintype ι] {C : ℝ} {Ω : Set E} {val val' : ι → E → ℝ}
    {gr gr' : ι → E → E} {f : ι → E → ℝ} (hd : Dom C Ω val gr f)
    (hv : ∀ k, val k =ᵐ[volume.restrict Ω] val' k) (hg : ∀ k, gr k =ᵐ[volume.restrict Ω] gr' k) :
    Dom C Ω val' gr' f := by
  intro l
  have h1 : ∀ᵐ x ∂(volume.restrict Ω), ∀ k, val k x = val' k x := ae_all_iff.2 hv
  have h2 : ∀ᵐ x ∂(volume.restrict Ω), ∀ k, gr k x = gr' k x := ae_all_iff.2 hg
  filter_upwards [hd l, h1, h2] with x hx hx1 hx2
  simpa only [hx1, hx2] using hx

theorem memLp_of_dom {ι : Type*} [Fintype ι] {C : ℝ} (hC : 0 ≤ C) {Ω : Set E} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] [IsFiniteMeasure (volume.restrict Ω)] {val : ι → E → ℝ} {gr : ι → E → E}
    {f : ι → E → ℝ} (hd : Dom C Ω val gr f) (hf : ∀ l, AEStronglyMeasurable (f l) (volume.restrict Ω))
    (hv : ∀ k, MemLp (val k) q (volume.restrict Ω)) (hg : ∀ k, MemLp (gr k) q (volume.restrict Ω))
    (l : ι) : MemLp (f l) q (volume.restrict Ω) := by
  have h1 : MemLp (fun x => C * (1 + ∑ k, (|val k x| + ‖gr k x‖))) q (volume.restrict Ω) := by
    refine MemLp.const_mul ?_ C
    refine (memLp_const (1 : ℝ)).add ?_
    refine memLp_finsetSum _ fun k _ => ?_
    exact (hv k).norm.add (hg k).norm
  refine h1.mono (hf l) ?_
  filter_upwards [hd l] with x hx
  have hnn : 0 ≤ C * (1 + ∑ k, (|val k x| + ‖gr k x‖)) := by
    refine mul_nonneg hC (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => by positivity))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hx


theorem step_interior {ι : Type*} [Fintype ι] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpt : p ≠ ⊤) (hpn : p < (finrank ℝ E : ℝ≥0∞))
    {a : E → E →L[ℝ] E} (ha : ContinuousOn a Ω)
    (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (u : ι → Wkp (volume : Measure E) Ω p 2) (f : ι → E → ℝ)
    (hfm : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω : Set E)))
    (htr : ∀ l, ∀ᵐ x ∂(volume.restrict (Ω : Set E)),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 (u l) x)) = f l x)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : Dom C (Ω : Set E) (fun k => Wkp.value 2 (u k)) (fun k => grad (u k)) f)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ ρ > 0, ball x₀ ρ ⊆ Ω ∧ ∃ (_ : Fact (1 ≤ (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹)),
      ∃ v : ι → Wkp (volume : Measure E) ⟨ball x₀ ρ, isOpen_ball⟩
          (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ 2,
        ∀ l, (Wkp.value 2 (v l) : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)] Wkp.value 2 (u l) ∧
          (Wkp.iteratedGradient 1 (v l) : E → IteratedGradient E 1) =ᵐ[volume.restrict (ball x₀ ρ)]
            Wkp.iteratedGradient 1 (u l) := by
  obtain ⟨⟨hq1, hqt⟩⟩ : Nonempty (1 < (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ ∧
      (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ ≠ ⊤) := ⟨exponent_gain hp hpn⟩
  obtain ⟨r0, hr0, hr0Ω⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  set r := r0 / 2 with hr
  have hr' : 0 < r := by positivity
  set V : Opens E := ⟨ball x₀ r, isOpen_ball⟩ with hVdef
  have hcl : closure (V : Set E) ⊆ closedBall x₀ r := closure_ball_subset_closedBall
  have hVΩ : closure (V : Set E) ⊆ Ω :=
    hcl.trans ((closedBall_subset_ball (by linarith)).trans hr0Ω)
  have hVc : IsCompact (closure (V : Set E)) :=
    (isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure hcl
  have hV : V ≤ Ω := SetLike.coe_subset_coe.1 (subset_closure.trans hVΩ)
  have : IsFiniteMeasure (volume.restrict (V : Set E)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hFq : Fact (1 ≤ (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹) := ⟨hq1.le⟩
  have hsob : ∀ l, MemLp (Wkp.value 2 (u l) : E → ℝ) (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹
        (volume.restrict (V : Set E)) ∧
      MemLp (grad (u l) : E → E) (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ (volume.restrict (V : Set E)) :=
    fun l => by
      obtain ⟨_, h1, h2⟩ := sob_step hpn (u l) hVc hVΩ
      exact ⟨h1, h2⟩
  -- restrictions to `V`
  set uV : ι → Wkp (volume : Measure E) V p 2 := fun l => Wkp.restrictL hV 2 (u l) with huV
  have hvalV : ∀ l, (Wkp.value 2 (uV l) : E → ℝ) =ᵐ[volume.restrict (V : Set E)] Wkp.value 2 (u l) :=
    fun l => Wkp.value_restrictL_ae hV 2 (u l)
  have hD2V : ∀ l, (Wkp.iteratedGradient 1 (uV l) : E → IteratedGradient E 1) =ᵐ[volume.restrict
      (V : Set E)] Wkp.iteratedGradient 1 (u l) := fun l =>
    Wkp.iteratedGradient_restrictL_ae hV 1 (u l)
  have hgradV : ∀ l, (grad (uV l) : E → E) =ᵐ[volume.restrict (V : Set E)] grad (u l) := fun l => by
    have := Wkp.iteratedGradient_restrictL_ae hV 0 (Wkp.lowerOrder 1 (u l))
    simpa only [huV, grad, Wkp.lowerOrder_restrictL hV 1 (u l)] using this
  have hVmeas : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (V : Set E)) := fun l =>
    (hfm l).mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.2 hV) le_rfl)
  have hdomV : Dom C (V : Set E) (fun k => Wkp.value 2 (uV k)) (fun k => grad (uV k)) f := by
    refine ((hdom.mono (SetLike.coe_subset_coe.2 hV)).congr
      (fun k => ?_) (fun k => ?_)) 
    · exact (hvalV k).symm
    · exact (hgradV k).symm
  have hfV : ∀ l, MemLp (f l) (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ (volume.restrict (V : Set E)) := by
    intro l
    refine memLp_of_dom hC (hdom.mono (SetLike.coe_subset_coe.2 hV)) hVmeas
      (fun k => (hsob k).1) (fun k => (hsob k).2) l
  -- the gain on each component
  have hgain : ∀ l, ∃ ρ > 0, ball x₀ ρ ⊆ (V : Set E) ∧
      ∃ v : Wkp (volume : Measure E) ⟨ball x₀ ρ, isOpen_ball⟩
          (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹ 2,
        (Wkp.value 2 v : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)] Wkp.value 2 (uV l) ∧
        (Wkp.iteratedGradient 1 v : E → IteratedGradient E 1) =ᵐ[volume.restrict (ball x₀ ρ)]
          Wkp.iteratedGradient 1 (uV l) := by
    intro l
    refine exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn hp hpt hq1 hqt
      (Omega := V) (ha.mono (SetLike.coe_subset_coe.2 hV)) (fun x hx => hell x (hV hx))
      (uV l) (hfV l) ?_ ?_ ?_ (x₀ := x₀) (Metric.mem_ball_self hr')
    · exact (hsob l).1.ae_eq (hvalV l).symm
    · exact (hsob l).2.ae_eq (hgradV l).symm
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hV) (htr l),
        hD2V l] with x h1 h2
      rw [h2]; exact h1
  choose ρ hρ hρV v hv1 hv2 using hgain
  obtain ⟨ρ', hρ', hρ'l⟩ := exists_pos_forall_le ρ hρ
  set ρ'' := min ρ' r with hρ''
  have hρ'' : 0 < ρ'' := lt_min hρ' hr'
  have hρ''V : ball x₀ ρ'' ⊆ (V : Set E) := ball_subset_ball (min_le_right _ _)
  have hle : ∀ l, (⟨ball x₀ ρ'', isOpen_ball⟩ : Opens E) ≤ ⟨ball x₀ (ρ l), isOpen_ball⟩ :=
    fun l => ball_subset_ball ((min_le_left _ _).trans (hρ'l l))
  have hleV : (⟨ball x₀ ρ'', isOpen_ball⟩ : Opens E) ≤ V := hρ''V
  have hleΩ : (⟨ball x₀ ρ'', isOpen_ball⟩ : Opens E) ≤ Ω := hleV.trans hV
  refine ⟨ρ'', hρ'', (hρ''V.trans (SetLike.coe_subset_coe.2 hV)), hFq, fun l => Wkp.restrictL (hle l) 2 (v l), fun l => ⟨?_, ?_⟩⟩
  · refine Filter.EventuallyEq.trans (Wkp.value_restrictL_ae (hle l) 2 (v l)) ?_
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball ((min_le_left ρ' r).trans (hρ'l l))) (hv1 l)) ?_
    exact ae_restrict_of_ae_restrict_of_subset hρ''V (hvalV l)
  · refine Filter.EventuallyEq.trans (Wkp.iteratedGradient_restrictL_ae (hle l) 1 (v l)) ?_
    refine Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball ((min_le_left ρ' r).trans (hρ'l l))) (hv2 l)) ?_
    exact ae_restrict_of_ae_restrict_of_subset hρ''V (hD2V l)


theorem lt_two_mul_of_inv_lt {p : ℝ≥0∞} {n : ℕ} (h : p⁻¹ < 2 * (n : ℝ≥0∞)⁻¹) :
    (n : ℝ≥0∞) < 2 * p := by
  rw [← ENNReal.inv_lt_inv, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  have h2 : (2 : ℝ≥0∞)⁻¹ * (2 * (n : ℝ≥0∞)⁻¹) = (n : ℝ≥0∞)⁻¹ := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [← h2]
  exact (ENNReal.mul_lt_mul_iff_right (by simp) (by simp)).2 h

theorem lt_of_two_mul_inv_le {p : ℝ≥0∞} {n : ℕ} (hn : 0 < n) (h : 2 * (n : ℝ≥0∞)⁻¹ ≤ p⁻¹) :
    p < (n : ℝ≥0∞) := by
  rw [← ENNReal.inv_lt_inv]
  have h0 : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
  have h1 : (n : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hn.ne')
  calc (n : ℝ≥0∞)⁻¹ < (n : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞)⁻¹ := ENNReal.lt_add_right h1 h0
    _ = 2 * (n : ℝ≥0∞)⁻¹ := (two_mul _).symm
    _ ≤ p⁻¹ := h


theorem terminal_interior {ι : Type*} [Fintype ι] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpn : (finrank ℝ E : ℝ≥0∞) < 2 * p) (u : ι → Wkp (volume : Measure E) Ω p 2) {x₀ : E}
    (hx₀ : x₀ ∈ Ω) :
    ∃ ρ > 0, ball x₀ ρ ⊆ Ω ∧ ∃ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)), (finrank ℝ E : ℝ≥0∞) < 2 * q ∧
      ∃ v : ι → Wkp (volume : Measure E) ⟨ball x₀ ρ, isOpen_ball⟩ q 2,
        ∀ l, (Wkp.value 2 (v l) : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)] Wkp.value 2 (u l) ∧
          (Wkp.iteratedGradient 1 (v l) : E → IteratedGradient E 1) =ᵐ[volume.restrict (ball x₀ ρ)]
            Wkp.iteratedGradient 1 (u l) := by
  obtain ⟨r0, hr0, hr0Ω⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  have hle : (⟨ball x₀ r0, isOpen_ball⟩ : Opens E) ≤ Ω := hr0Ω
  refine ⟨r0, hr0, hr0Ω, p, inferInstance, hpn, fun l => Wkp.restrictL hle 2 (u l), fun l => ⟨?_, ?_⟩⟩
  · exact Wkp.value_restrictL_ae hle 2 (u l)
  · exact Wkp.iteratedGradient_restrictL_ae hle 1 (u l)

theorem interior_iter {ι : Type*} [Fintype ι] (hn : 0 < finrank ℝ E) (m : ℕ) :
    ∀ {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ →
    p⁻¹ < ((m : ℝ≥0∞) + 2) * (finrank ℝ E : ℝ≥0∞)⁻¹ →
    ∀ {a : E → E →L[ℝ] E}, ContinuousOn a Ω →
    (∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) →
    ∀ (u : ι → Wkp (volume : Measure E) Ω p 2) (f : ι → E → ℝ),
    (∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω : Set E))) →
    (∀ l, ∀ᵐ x ∂(volume.restrict (Ω : Set E)),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 (u l) x)) = f l x) →
    ∀ {C : ℝ}, 0 ≤ C →
    Dom C (Ω : Set E) (fun k => Wkp.value 2 (u k)) (fun k => grad (u k)) f →
    ∀ {x₀ : E}, x₀ ∈ Ω →
    ∃ ρ > 0, ball x₀ ρ ⊆ Ω ∧ ∃ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)), (finrank ℝ E : ℝ≥0∞) < 2 * q ∧
      ∃ v : ι → Wkp (volume : Measure E) ⟨ball x₀ ρ, isOpen_ball⟩ q 2,
        ∀ l, (Wkp.value 2 (v l) : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)] Wkp.value 2 (u l) ∧
          (Wkp.iteratedGradient 1 (v l) : E → IteratedGradient E 1) =ᵐ[volume.restrict (ball x₀ ρ)]
            Wkp.iteratedGradient 1 (u l) := by
  induction m with
  | zero =>
    intro Ω p _ hp hpt hs a ha hell u f hfm htr C hC hdom x₀ hx₀
    simp only [Nat.cast_zero, zero_add] at hs
    exact terminal_interior (lt_two_mul_of_inv_lt hs) u hx₀
  | succ m ih =>
    intro Ω p _ hp hpt hs a ha hell u f hfm htr C hC hdom x₀ hx₀
    rcases lt_or_ge (p⁻¹) (2 * (finrank ℝ E : ℝ≥0∞)⁻¹) with h2 | h2
    · exact terminal_interior (lt_two_mul_of_inv_lt h2) u hx₀
    · have hpn := lt_of_two_mul_inv_le hn h2
      obtain ⟨ρ, hρ, hρΩ, hFq, v, hv⟩ := step_interior hp hpt hpn ha hell u f hfm htr hC hdom hx₀
      obtain ⟨hq1, hqt⟩ := exponent_gain hp hpn
      have hle : (⟨ball x₀ ρ, isOpen_ball⟩ : Opens E) ≤ Ω := hρΩ
      have hvalv : ∀ k, (Wkp.value 2 (v k) : E → ℝ) =ᵐ[volume.restrict (ball x₀ ρ)]
          Wkp.value 2 (u k) := fun k => (hv k).1
      have hgv : ∀ k, (grad (v k) : E → E) =ᵐ[volume.restrict (ball x₀ ρ)] grad (u k) := fun k =>
        grad_agree (U := ⟨ball x₀ ρ, isOpen_ball⟩) le_rfl hle (hv k).1
      have hdomv : Dom C (ball x₀ ρ) (fun k => Wkp.value 2 (v k)) (fun k => grad (v k)) f :=
        (hdom.mono hρΩ).congr (fun k => (hvalv k).symm) (fun k => (hgv k).symm)
      have hfmv : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (ball x₀ ρ)) := fun l =>
        (hfm l).mono_measure (Measure.restrict_mono hρΩ le_rfl)
      have htrv : ∀ l, ∀ᵐ x ∂(volume.restrict (ball x₀ ρ)),
          LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 (v l) x)) = f l x := by
        intro l
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hρΩ (htr l), (hv l).2] with x h1 h2
        rw [h2]; exact h1
      have hs' : ((p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹)⁻¹ <
          ((m : ℝ≥0∞) + 2) * (finrank ℝ E : ℝ≥0∞)⁻¹ := by
        rw [inv_inv]
        have hnin : (finrank ℝ E : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hn.ne')
        refine ENNReal.sub_lt_of_lt_add ?_ ?_
        · exact (ENNReal.inv_lt_inv.2 hpn).le
        · calc p⁻¹ < (((m + 1 : ℕ) : ℝ≥0∞) + 2) * (finrank ℝ E : ℝ≥0∞)⁻¹ := hs
            _ = ((m : ℝ≥0∞) + 2) * (finrank ℝ E : ℝ≥0∞)⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ := by
              push_cast; ring
      obtain ⟨ρ2, hρ2, hρ2s, q, hq, hqn, v2, hv2⟩ :=
        ih (Ω := ⟨ball x₀ ρ, isOpen_ball⟩) (p := (p⁻¹ - (finrank ℝ E : ℝ≥0∞)⁻¹)⁻¹) hq1 hqt hs'
          (ha.mono hρΩ) (fun x hx => hell x (hρΩ hx)) v f hfmv htrv hC hdomv
          (x₀ := x₀) (Metric.mem_ball_self hρ)
      refine ⟨ρ2, hρ2, hρ2s.trans hρΩ, q, hq, hqn, v2, fun l => ⟨?_, ?_⟩⟩
      · exact Filter.EventuallyEq.trans (hv2 l).1
          (ae_restrict_of_ae_restrict_of_subset hρ2s (hv l).1)
      · exact Filter.EventuallyEq.trans (hv2 l).2
          (ae_restrict_of_ae_restrict_of_subset hρ2s (hv l).2)


theorem one_le_mul_inv (hn : 0 < finrank ℝ E) :
    1 < (((finrank ℝ E : ℕ) : ℝ≥0∞) + 2) * (finrank ℝ E : ℝ≥0∞)⁻¹ := by
  have h0 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : (finrank ℝ E : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  rw [add_mul, ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _)]
  exact ENNReal.lt_add_right ENNReal.one_ne_top (mul_ne_zero two_ne_zero h1)

theorem interior_bdd {ι : Type*} [Fintype ι] (hn : 0 < finrank ℝ E)
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    {a : E → E →L[ℝ] E} (ha : ContinuousOn a Ω)
    (hell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ)
    (u : ι → Wkp (volume : Measure E) Ω p 2) (f : ι → E → ℝ)
    (hfm : ∀ l, AEStronglyMeasurable (f l) (volume.restrict (Ω : Set E)))
    (htr : ∀ l, ∀ᵐ x ∂(volume.restrict (Ω : Set E)),
      LinearMap.trace ℝ E ((a x).comp (Wkp.iteratedGradient 1 (u l) x)) = f l x)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : Dom C (Ω : Set E) (fun k => Wkp.value 2 (u k)) (fun k => grad (u k)) f)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ ρ > 0, ∃ M : ℝ, ∀ l, ∀ᵐ x ∂(volume.restrict (ball x₀ ρ)), |Wkp.value 2 (u l) x| ≤ M := by
  have hs : p⁻¹ < (((finrank ℝ E : ℕ) : ℝ≥0∞) + 2) * (finrank ℝ E : ℝ≥0∞)⁻¹ := by
    refine lt_trans ?_ (one_le_mul_inv hn)
    rw [← inv_one]; exact ENNReal.inv_lt_inv.2 hp
  obtain ⟨ρ, hρ, hρΩ, q, hq, hqn, v, hv⟩ :=
    interior_iter hn (finrank ℝ E) hp hpt hs ha hell u f hfm htr hC hdom hx₀
  have hcont : ∀ l, ContinuousOn (preciseRepresentative volume (Wkp.value 2 (v l)))
      (ball x₀ ρ) := fun l => Wkp.continuousOn_preciseRepresentative hqn (v l)
  have hK : IsCompact (closedBall x₀ (ρ / 2)) := isCompact_closedBall _ _
  have hKb : closedBall x₀ (ρ / 2) ⊆ ball x₀ ρ := closedBall_subset_ball (by linarith)
  have hbd : ∀ l, ∃ M, ∀ x ∈ closedBall x₀ (ρ / 2),
      ‖preciseRepresentative volume (Wkp.value 2 (v l)) x‖ ≤ M := fun l =>
    hK.exists_bound_of_continuousOn ((hcont l).mono hKb)
  choose M hM using hbd
  have hMb : ∃ M0 : ℝ, ∀ l, M l ≤ M0 := by
    classical
    exact ⟨∑ l, |M l|, fun l => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |M l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l))⟩
  obtain ⟨M0, hM0⟩ := hMb
  refine ⟨ρ / 2, by positivity, M0, fun l => ?_⟩
  have hsub : ball x₀ (ρ / 2) ⊆ ball x₀ ρ := ball_subset_ball (by linarith)
  have h1 := ae_restrict_of_ae_restrict_of_subset hsub
    (Wkp.ae_eq_preciseRepresentative (mu := volume) 2 (v l))
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub (hv l).1
  filter_upwards [h1, h2, ae_restrict_mem measurableSet_ball] with x hx1 hx2 hx3
  rw [← hx2, hx1]
  have := hM l x (ball_subset_closedBall hx3)
  rw [Real.norm_eq_abs] at this
  exact this.trans (hM0 l)

end LocalCalderon.G8
