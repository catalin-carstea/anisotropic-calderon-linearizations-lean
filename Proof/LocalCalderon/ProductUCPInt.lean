module

public import Proof.LocalCalderon.ProductUCPAdm
import Mathlib

/-! Node A2 support: integrability of `F · inX N.appT φ` and the partial-derivative formulas. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PU
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21.IH
open scoped ContDiff Topology

variable {n : ℕ}

theorem ae_bound_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f ⊤ μ) : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  have hfin : eLpNormEssSup f μ ≠ ⊤ := by
    have := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at this
    exact this.ne
  refine ⟨(eLpNormEssSup f μ).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have := ENNReal.toReal_mono hfin hx
  simpa using this

theorem memLp_top_of_continuousOn {K : Set (P n)} (hKc : IsCompact K) {G : P n → ℂ}
    (hG : ContinuousOn G K) : MemLp G ⊤ (volume.restrict K) := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hG
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  exact MemLp.of_bound (hG.aestronglyMeasurable hKm) C
    ((ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => hC x hx))

theorem memLp_top_cmul {K : Set (P n)} (hKc : IsCompact K) {c φ : P n → ℂ}
    (hc : MemLp c ⊤ (volume.restrict K)) (hφ : ContinuousOn φ K) :
    MemLp (fun p => φ p * c p) ⊤ (volume.restrict K) := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hφ
  have h1 : MemLp (fun x => ((|C| : ℝ) : ℂ) * c x) ⊤ (volume.restrict K) := hc.const_mul _
  refine h1.of_le ((hφ.aestronglyMeasurable hKm).mul hc.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hKm).2 (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (((hC x hx).trans (le_abs_self C)).trans_eq (abs_abs C).symm)
    (norm_nonneg _)

theorem integrable_mul_of_formula {Ω : Set (P n)} {F A G c φ : P n → ℂ} (hF : L2LocOn Ω F)
    {K : Set (P n)} (hKc : IsCompact K) (hKΩ : K ⊆ Ω) (hA0 : ∀ p, p ∉ K → A p = 0)
    (hAK : ∀ p ∈ K, A p = G p + c p * φ p) (hG : ContinuousOn G K)
    (hc : MemLp c ⊤ (volume.restrict K)) (hφ : Continuous φ) :
    Integrable (fun p => F p * A p) := by
  have hKm : MeasurableSet K := hKc.isClosed.measurableSet
  have hcφ : MemLp (fun p => φ p * c p) ⊤ (volume.restrict K) :=
    memLp_top_cmul hKc hc hφ.continuousOn
  have hA : MemLp A ⊤ (volume.restrict K) := by
    refine (( memLp_top_of_continuousOn hKc hG).add hcφ).ae_eq ?_
    refine (ae_restrict_iff' hKm).2 (Eventually.of_forall fun p hp => ?_)
    simp only [Pi.add_apply]
    rw [hAK p hp]; ring
  obtain ⟨C, hC⟩ := ae_bound_of_memLp_top hA
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  have hFi : Integrable F (volume.restrict K) := (hF K hKΩ hKc).integrable one_le_two
  have h1 : Integrable (fun p => A p * F p) (volume.restrict K) :=
    hFi.bdd_mul hA.aestronglyMeasurable hC
  have h2 : Integrable (fun p => F p * A p) (volume.restrict K) := by
    simpa [mul_comm] using h1
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h2
  intro p hp
  by_contra hpK
  exact hp (by simp [hA0 p hpK])


/-- Partial-derivative expression of the `x`-action, without the potential term. -/
def Gx (N : Op n) (φ : P n → ℂ) (p : P n) : ℂ :=
  -(∑ i, ∑ k, pd (pd (fun q : P n => N.a q.1 i k * φ q) (Sum.inl k)) (Sum.inl i) p) -
    ∑ i, pd (fun q : P n => N.b q.1 i * φ q) (Sum.inl i) p

/-- Partial-derivative expression of the `y`-action, without the potential term. -/
def Gy (N : Op n) (φ : P n → ℂ) (p : P n) : ℂ :=
  -(∑ i, ∑ k, pd (pd (fun q : P n => N.a q.2 i k * φ q) (Sum.inr k)) (Sum.inr i) p) -
    ∑ i, pd (fun q : P n => N.b q.2 i * φ q) (Sum.inr i) p

theorem inX_formula (N : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => N.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => N.b x i) U) {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {p : P n} (hp : p.1 ∈ U) : inX N.appT φ p = Gx N φ p + N.c p.1 * φ p := by
  rcases p with ⟨x, y⟩
  dsimp only at hp
  have hφp : ContDiffAt ℝ ∞ φ (x, y) := hφ.contDiffAt
  have h2 : ∀ i k, d2 (fun z => N.a z i k * φ (z, y)) i k x =
      pd (pd (fun q : P n => N.a q.1 i k * φ q) (Sum.inl k)) (Sum.inl i) (x, y) := fun i k =>
    d2_slice_fst (Φ := fun q : P n => N.a q.1 i k * φ q)
      (((contDiffAt_fst_comp ((ha i k).contDiffAt (hU.mem_nhds hp))).mul hφp).of_le (by simp)) i k
  have h1 : ∀ i, d1 (fun z => N.b z i * φ (z, y)) i x =
      pd (fun q : P n => N.b q.1 i * φ q) (Sum.inl i) (x, y) := fun i =>
    d1_slice_fst (Φ := fun q : P n => N.b q.1 i * φ q)
      (((contDiffAt_fst_comp ((hb i).contDiffAt (hU.mem_nhds hp))).mul hφp).differentiableAt
        (by simp)) i
  show N.appT (fun x' => φ (x', y)) x = _
  simp only [Op.appT, h2, h1, Gx]

theorem inY_formula (N : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => N.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => N.b x i) U) {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {p : P n} (hp : p.2 ∈ U) : inY N.appT φ p = Gy N φ p + N.c p.2 * φ p := by
  rcases p with ⟨x, y⟩
  dsimp only at hp
  have hφp : ContDiffAt ℝ ∞ φ (x, y) := hφ.contDiffAt
  have h2 : ∀ i k, d2 (fun z => N.a z i k * φ (x, z)) i k y =
      pd (pd (fun q : P n => N.a q.2 i k * φ q) (Sum.inr k)) (Sum.inr i) (x, y) := fun i k =>
    d2_slice_snd (Φ := fun q : P n => N.a q.2 i k * φ q)
      (((contDiffAt_snd_comp ((ha i k).contDiffAt (hU.mem_nhds hp))).mul hφp).of_le (by simp)) i k
  have h1 : ∀ i, d1 (fun z => N.b z i * φ (x, z)) i y =
      pd (fun q : P n => N.b q.2 i * φ q) (Sum.inr i) (x, y) := fun i =>
    d1_slice_snd (Φ := fun q : P n => N.b q.2 i * φ q)
      (((contDiffAt_snd_comp ((hb i).contDiffAt (hU.mem_nhds hp))).mul hφp).differentiableAt
        (by simp)) i
  show N.appT (fun y' => φ (x, y')) y = _
  simp only [Op.appT, h2, h1, Gy]

theorem contDiffOn_pd {O : Set (P n)} (hO : IsOpen O) {Φ : P n → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ O) (s : Fin n ⊕ Fin n) : ContDiffOn ℝ ∞ (pd Φ s) O := by
  unfold pd
  exact (hΦ.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const


theorem integrable_inX (N : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => N.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => N.b x i) U) (hc : LInfLoc U N.c) {Ω : Set (P n)}
    {F : P n → ℂ} (hF : L2LocOn Ω F) {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (hs1 : ∀ p ∈ tsupport φ, p.1 ∈ U) :
    Integrable (fun p => F p * inX N.appT φ p) := by
  have hO : IsOpen (Prod.fst ⁻¹' U : Set (P n)) := hU.preimage continuous_fst
  have hΦa : ∀ i k, ContDiffOn ℝ ∞ (fun q : P n => N.a q.1 i k * φ q) (Prod.fst ⁻¹' U) :=
    fun i k => ((ha i k).comp contDiff_fst.contDiffOn (fun q hq => hq)).mul hφ.contDiffOn
  have hΦb : ∀ i, ContDiffOn ℝ ∞ (fun q : P n => N.b q.1 i * φ q) (Prod.fst ⁻¹' U) :=
    fun i => ((hb i).comp contDiff_fst.contDiffOn (fun q hq => hq)).mul hφ.contDiffOn
  have hG : ContinuousOn (Gx N φ) (Prod.fst ⁻¹' U) := by
    unfold Gx
    refine ContinuousOn.sub (ContinuousOn.neg (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun k _ => ?_)) (continuousOn_finsetSum _ fun i _ => ?_)
    · exact (contDiffOn_pd hO (contDiffOn_pd hO (hΦa i k) _) _).continuousOn
    · exact (contDiffOn_pd hO (hΦb i) _).continuousOn
  refine integrable_mul_of_formula hF (K := tsupport φ) hφc.isCompact hs
    (fun p hp => ?_) (fun p hp => inX_formula N hU ha hb hφ (hs1 p hp))
    (hG.mono fun p hp => hs1 p hp) ?_ hφ.continuous
  · exact (sum_appT_zero N N (notMem_tsupport_iff_eventuallyEq.mp hp)).2.1
  · exact memLp_top_comp hc Prod.fst continuous_fst
      (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (E n)))
        (ν := (volume : Measure (E n)))) hφc.isCompact hs1

theorem integrable_inY (N : Op n) {U : Set (E n)} (hU : IsOpen U)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => N.a x i k) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun x => N.b x i) U) (hc : LInfLoc U N.c) {Ω : Set (P n)}
    {F : P n → ℂ} (hF : L2LocOn Ω F) {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) (hs2 : ∀ p ∈ tsupport φ, p.2 ∈ U) :
    Integrable (fun p => F p * inY N.appT φ p) := by
  have hO : IsOpen (Prod.snd ⁻¹' U : Set (P n)) := hU.preimage continuous_snd
  have hΦa : ∀ i k, ContDiffOn ℝ ∞ (fun q : P n => N.a q.2 i k * φ q) (Prod.snd ⁻¹' U) :=
    fun i k => ((ha i k).comp contDiff_snd.contDiffOn (fun q hq => hq)).mul hφ.contDiffOn
  have hΦb : ∀ i, ContDiffOn ℝ ∞ (fun q : P n => N.b q.2 i * φ q) (Prod.snd ⁻¹' U) :=
    fun i => ((hb i).comp contDiff_snd.contDiffOn (fun q hq => hq)).mul hφ.contDiffOn
  have hG : ContinuousOn (Gy N φ) (Prod.snd ⁻¹' U) := by
    unfold Gy
    refine ContinuousOn.sub (ContinuousOn.neg (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun k _ => ?_)) (continuousOn_finsetSum _ fun i _ => ?_)
    · exact (contDiffOn_pd hO (contDiffOn_pd hO (hΦa i k) _) _).continuousOn
    · exact (contDiffOn_pd hO (hΦb i) _).continuousOn
  refine integrable_mul_of_formula hF (K := tsupport φ) hφc.isCompact hs
    (fun p hp => ?_) (fun p hp => inY_formula N hU ha hb hφ (hs2 p hp))
    (hG.mono fun p hp => hs2 p hp) ?_ hφ.continuous
  · exact (sum_appT_zero N N (notMem_tsupport_iff_eventuallyEq.mp hp)).2.2
  · exact memLp_top_comp hc Prod.snd continuous_snd
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (E n)))
        (ν := (volume : Measure (E n)))) hφc.isCompact hs2

end LocalCalderon.Thm21.PU
