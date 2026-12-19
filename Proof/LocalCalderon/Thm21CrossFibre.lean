module

public import Proof.LocalCalderon.Thm21CrossOps
public import Proof.LocalCalderon.Thm21CrossEnergy
import Mathlib

/-! Fibre characterisation of the weak equations on a product (TeX 2486–2541): an `L²`
function on `A × B` solves the `x`-equation (tested by tensor products) iff almost every
`x`-fibre is an `L²` solution, and similarly in `y`.  The passage from each test function to all
test functions at once uses the separability of `L²`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

/-! ### Generic `L²` facts -/

theorem memLp_conj {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x => conj (f x)) 2 μ :=
  hf.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ => (RCLike.norm_conj _).symm)

/-- The `L²` pairing as an inner product. -/
theorem inner_conj_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f 2 μ) (G : Lp ℂ 2 μ) :
    inner ℂ ((memLp_conj hf).toLp _) G = ∫ x, G x * f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_conj hf).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, Complex.conj_conj]

theorem integrable_mul_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ) {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) : Integrable (fun x => f x * g x) μ :=
  (hf.integrable (by norm_num)).mul_bdd hg hC

theorem ae_memLp_fibre_x {A B : Set (E n)} {G : P n → ℂ}
    (hG : MemLp G 2 (volume.restrict (A ×ˢ B))) :
    ∀ᵐ y ∂(volume.restrict B), MemLp (fun x => G (x, y)) 2 (volume.restrict A) := by
  rw [volume_restrict_rect] at hG
  have hi := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  filter_upwards [hi.prod_left_ae, hG.aestronglyMeasurable.prodMk_right] with y h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).mpr h1

theorem ae_memLp_fibre_y {A B : Set (E n)} {G : P n → ℂ}
    (hG : MemLp G 2 (volume.restrict (A ×ˢ B))) :
    ∀ᵐ x ∂(volume.restrict A), MemLp (fun y => G (x, y)) 2 (volume.restrict B) := by
  rw [volume_restrict_rect] at hG
  have hi := (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  filter_upwards [hi.prod_right_ae, hG.aestronglyMeasurable.prodMk_left] with x h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).mpr h1

/-! ### Test functions -/

theorem testFn_slice_x {A B : Set (E n)} {φ : P n → ℂ} (hφ : TestOn (A ×ˢ B) φ) (y : E n) :
    TestFn A (fun x => φ (x, y)) := by
  have hc : Continuous fun x : E n => (x, y) := continuous_id.prodMk continuous_const
  have hsub : tsupport (fun x => φ (x, y)) ⊆ (fun x : E n => (x, y)) ⁻¹' tsupport φ :=
    closure_minimal (fun x hx => subset_tsupport φ hx) ((isClosed_tsupport φ).preimage hc)
  refine ⟨hφ.1.comp (contDiff_id.prodMk contDiff_const), ?_, fun x hx => (hφ.2.2 (hsub hx)).1⟩
  refine (hφ.2.1.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport _)
    fun x hx => ⟨(x, y), hsub hx, rfl⟩

theorem testFn_slice_y {A B : Set (E n)} {φ : P n → ℂ} (hφ : TestOn (A ×ˢ B) φ) (x : E n) :
    TestFn B (fun y => φ (x, y)) := by
  have hc : Continuous fun y : E n => (x, y) := continuous_const.prodMk continuous_id
  have hsub : tsupport (fun y => φ (x, y)) ⊆ (fun y : E n => (x, y)) ⁻¹' tsupport φ :=
    closure_minimal (fun y hy => subset_tsupport φ hy) ((isClosed_tsupport φ).preimage hc)
  refine ⟨hφ.1.comp (contDiff_const.prodMk contDiff_id), ?_, fun y hy => (hφ.2.2 (hsub hy)).2⟩
  refine (hφ.2.1.isCompact.image continuous_snd).of_isClosed_subset (isClosed_tsupport _)
    fun y hy => ⟨(x, y), hsub hy, rfl⟩

theorem testOn_tensor {A B : Set (E n)} {ψ χ : E n → ℂ} (hψ : TestFn A ψ) (hχ : TestFn B χ) :
    TestOn (A ×ˢ B) (fun p => ψ p.1 * χ p.2) := by
  have hsub : tsupport (fun p : P n => ψ p.1 * χ p.2) ⊆ tsupport ψ ×ˢ tsupport χ := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport ψ).prod (isClosed_tsupport χ))
    have h1 : ψ p.1 ≠ 0 := left_ne_zero_of_mul hp
    have h2 : χ p.2 ≠ 0 := right_ne_zero_of_mul hp
    exact ⟨subset_tsupport ψ h1, subset_tsupport χ h2⟩
  refine ⟨(hψ.1.comp contDiff_fst).mul (hχ.1.comp contDiff_snd), ?_,
    hsub.trans (prod_mono hψ.2.2 hχ.2.2)⟩
  exact (hψ.2.1.isCompact.prod hχ.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) hsub

theorem inX_tensor {T : (E n → ℂ) → E n → ℂ}
    (hT : ∀ (c : ℂ) (v : E n → ℂ) (x : E n), T (fun z => c * v z) x = c * T v x)
    (ψ χ : E n → ℂ) (p : P n) :
    inX T (fun p => ψ p.1 * χ p.2) p = χ p.2 * T ψ p.1 := by
  simp only [inX]
  rw [show (fun x => ψ x * χ p.2) = fun x => χ p.2 * ψ x from funext fun x => mul_comm _ _]
  exact hT _ _ _

theorem inY_tensor {T : (E n → ℂ) → E n → ℂ}
    (hT : ∀ (c : ℂ) (v : E n → ℂ) (x : E n), T (fun z => c * v z) x = c * T v x)
    (ψ χ : E n → ℂ) (p : P n) :
    inY T (fun p => ψ p.1 * χ p.2) p = ψ p.1 * T χ p.2 := by
  simp only [inY]
  exact hT _ _ _

theorem testFn_ofReal {B : Set (E n)} {g : E n → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hgB : tsupport g ⊆ B) : TestFn B (fun y => (g y : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hg, hgc.comp_left Complex.ofReal_zero,
    (tsupport_comp_subset Complex.ofReal_zero g).trans hgB⟩

/-! ### Measurability of the operators on the product -/

theorem GoodOp.memLp {T : (E n → ℂ) → E n → ℂ} {Ω : Set (E n)} (hT : GoodOp T Ω) {ψ : E n → ℂ}
    (hψ : TestFn Ω ψ) {S : Set (E n)} (hS : volume S ≠ ⊤) : MemLp (T ψ) 2 (volume.restrict S) :=
  haveI : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS
  MemLp.of_bound (hT.meas ψ hψ).restrict _ (ae_restrict_of_ae (hT.bdd ψ hψ).choose_spec)

theorem GoodOp.fst {T : (E n → ℂ) → E n → ℂ} {Ω : Set (E n)} (hT : GoodOp T Ω) {ψ : E n → ℂ}
    (hψ : TestFn Ω ψ) :
    AEStronglyMeasurable (fun p : P n => T ψ p.1) volume ∧
      ∀ᵐ p ∂(volume : Measure (P n)), ‖T ψ p.1‖ ≤ (hT.bdd ψ hψ).choose := by
  rw [Measure.volume_eq_prod]
  exact ⟨(hT.meas ψ hψ).comp_fst, Measure.quasiMeasurePreserving_fst.ae (hT.bdd ψ hψ).choose_spec⟩

theorem GoodOp.snd {T : (E n → ℂ) → E n → ℂ} {Ω : Set (E n)} (hT : GoodOp T Ω) {ψ : E n → ℂ}
    (hψ : TestFn Ω ψ) :
    AEStronglyMeasurable (fun p : P n => T ψ p.2) volume ∧
      ∀ᵐ p ∂(volume : Measure (P n)), ‖T ψ p.2‖ ≤ (hT.bdd ψ hψ).choose := by
  rw [Measure.volume_eq_prod]
  exact ⟨(hT.meas ψ hψ).comp_snd, Measure.quasiMeasurePreserving_snd.ae (hT.bdd ψ hψ).choose_spec⟩

theorem bdd_fst {f : E n → ℂ} (hm : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure (E n)), ‖f x‖ ≤ C) :
    AEStronglyMeasurable (fun p : P n => f p.1) volume ∧
      ∀ᵐ p ∂(volume : Measure (P n)), ‖f p.1‖ ≤ C := by
  rw [Measure.volume_eq_prod]
  exact ⟨hm.comp_fst, Measure.quasiMeasurePreserving_fst.ae hC⟩

theorem bdd_snd {f : E n → ℂ} (hm : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure (E n)), ‖f x‖ ≤ C) :
    AEStronglyMeasurable (fun p : P n => f p.2) volume ∧
      ∀ᵐ p ∂(volume : Measure (P n)), ‖f p.2‖ ≤ C := by
  rw [Measure.volume_eq_prod]
  exact ⟨hm.comp_snd, Measure.quasiMeasurePreserving_snd.ae hC⟩

theorem finite_rect {A B : Set (E n)} (hA : volume A ≠ ⊤) (hB : volume B ≠ ⊤) :
    IsFiniteMeasure ((volume : Measure (P n)).restrict (A ×ˢ B)) := by
  refine isFiniteMeasure_restrict.mpr ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top hA hB

/-! ### From one test at a time to all tests -/

/-- If, for each test `ψ`, almost every member of a family of `L²(Ω)` functions annihilates
`T ψ`, then almost every member annihilates all `T ψ` (separability of `L²(Ω)`). -/
theorem ae_L2Sol {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {T : (E n → ℂ) → E n → ℂ} {Ω : Set (E n)} (hT : GoodOp T Ω) (hΩf : volume Ω ≠ ⊤)
    {Φ : α → E n → ℂ} (hL2 : ∀ᵐ a ∂ν, MemLp (Φ a) 2 (volume.restrict Ω))
    (h : ∀ ψ, TestFn Ω ψ → ∀ᵐ a ∂ν, ∫ x in Ω, Φ a x * T ψ x = 0) :
    ∀ᵐ a ∂ν, L2Sol T Ω (Φ a) := by
  set μ : Measure (E n) := volume.restrict Ω
  have hmem : ∀ ψ : {ψ // TestFn Ω ψ}, MemLp (T ψ.1) 2 μ := fun ψ => hT.memLp ψ.2 hΩf
  let ι : {ψ // TestFn Ω ψ} → Lp ℂ 2 μ := fun ψ => (hmem ψ).toLp _
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨t, hts, htc, hdense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (range ι)).exists_countable_dense_subset
  have hpick : ∀ f : t, ∃ ψ : {ψ // TestFn Ω ψ}, ι ψ = f := fun f => hts f.2
  choose ψf hψf using hpick
  have : Countable t := htc.to_subtype
  have hall : ∀ᵐ a ∂ν, ∀ f : t, ∫ x in Ω, Φ a x * T (ψf f).1 x = 0 :=
    ae_all_iff.mpr fun f => h _ (ψf f).2
  filter_upwards [hL2, hall] with a ha hzero
  refine ⟨ha, fun ψ hψs hψc hψΩ => ?_⟩
  set g : Lp ℂ 2 μ := (memLp_conj ha).toLp _
  have key : ∀ ψ' : {ψ // TestFn Ω ψ}, inner ℂ g (ι ψ') = ∫ x in Ω, Φ a x * T ψ'.1 x := by
    intro ψ'
    rw [inner_conj_toLp ha]
    refine integral_congr_ae ?_
    filter_upwards [(hmem ψ').coeFn_toLp] with x hx
    rw [hx, mul_comm]
  have hcl : IsClosed {f : Lp ℂ 2 μ | inner ℂ g f = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have ht0 : t ⊆ {f : Lp ℂ 2 μ | inner ℂ g f = 0} := fun f hf => by
    have := hzero ⟨f, hf⟩
    show inner ℂ g f = 0
    have e := hψf ⟨f, hf⟩
    simp only at e
    rw [← e, key]; exact this
  have hmemS := (closure_minimal ht0 hcl) (hdense (mem_range_self ⟨ψ, hψs, hψc, hψΩ⟩))
  have := key ⟨ψ, hψs, hψc, hψΩ⟩
  simp only [mem_ofPred_eq] at hmemS
  rw [hmemS] at this
  exact this.symm

/-! ### Product equation (tensor tests) implies fibre equations -/

theorem ae_fibre_x {T : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT : GoodOp T A)
    (hB : IsOpen B) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) {G : P n → ℂ}
    (hG : MemLp G 2 (volume.restrict (A ×ˢ B)))
    (h : ∀ ψ χ, TestFn A ψ → TestFn B χ → ∫ p in A ×ˢ B, G p * (χ p.2 * T ψ p.1) = 0) :
    ∀ᵐ y ∂(volume.restrict B), L2Sol T A (fun x => G (x, y)) := by
  have := finite_rect hAf hBf
  refine ae_L2Sol hT hAf (ae_memLp_fibre_x hG) fun ψ hψ => ?_
  obtain ⟨hm, hb⟩ := hT.fst hψ
  have hint : Integrable (fun p : P n => G p * T ψ p.1) (volume.restrict (A ×ˢ B)) :=
    integrable_mul_bdd hG hm.restrict (ae_restrict_of_ae hb)
  have hint' := hint
  rw [volume_restrict_rect] at hint'
  have hloc : IntegrableOn (fun y => ∫ x in A, G (x, y) * T ψ x) B volume :=
    hint'.integral_prod_right
  have h0 := hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc.locallyIntegrableOn
    (fun g hg hgc hgB => ?_)
  · exact (ae_restrict_iff' hB.measurableSet).mpr h0
  have hχ := testFn_ofReal hg hgc hgB
  obtain ⟨hχm, hχb⟩ := bdd_snd hχ.1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => (hχ.1.continuous.bounded_above_of_compact_support hχ.2.1).choose_spec y)
  have hint2 : Integrable (fun p : P n => G p * ((g p.2 : ℂ) * T ψ p.1))
      (volume.restrict (A ×ˢ B)) := by
    have := (integrable_mul_bdd hG (hχm.restrict.mul hm.restrict)
      ((ae_restrict_of_ae hχb).mp ((ae_restrict_of_ae hb).mono fun p h1 h2 =>
        (norm_mul_le _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2)))))
    exact this
  rw [volume_restrict_rect] at hint2
  have e1 : ∫ y, g y • (∫ x in A, G (x, y) * T ψ x) =
      ∫ y in B, ∫ x in A, G (x, y) * ((g y : ℂ) * T ψ x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)]
    · refine setIntegral_congr_fun hB.measurableSet fun y _ => ?_
      simp only [Complex.real_smul]
      rw [← integral_const_mul]
      congr 1; funext x; ring
    · intro y hy
      simp [image_eq_zero_of_notMem_tsupport (fun h => hy (hgB h))]
  rw [e1, ← integral_prod_symm _ hint2, ← volume_restrict_rect]
  exact h ψ _ hψ hχ

theorem ae_fibre_y {T : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT : GoodOp T B)
    (hA : IsOpen A) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) {G : P n → ℂ}
    (hG : MemLp G 2 (volume.restrict (A ×ˢ B)))
    (h : ∀ ψ χ, TestFn A ψ → TestFn B χ → ∫ p in A ×ˢ B, G p * (ψ p.1 * T χ p.2) = 0) :
    ∀ᵐ x ∂(volume.restrict A), L2Sol T B (fun y => G (x, y)) := by
  have := finite_rect hAf hBf
  refine ae_L2Sol hT hBf (ae_memLp_fibre_y hG) fun χ hχ => ?_
  obtain ⟨hm, hb⟩ := hT.snd hχ
  have hint : Integrable (fun p : P n => G p * T χ p.2) (volume.restrict (A ×ˢ B)) :=
    integrable_mul_bdd hG hm.restrict (ae_restrict_of_ae hb)
  have hint' := hint
  rw [volume_restrict_rect] at hint'
  have hloc : IntegrableOn (fun x => ∫ y in B, G (x, y) * T χ y) A volume :=
    hint'.integral_prod_left
  have h0 := hA.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc.locallyIntegrableOn
    (fun g hg hgc hgA => ?_)
  · exact (ae_restrict_iff' hA.measurableSet).mpr h0
  have hψ := testFn_ofReal hg hgc hgA
  obtain ⟨hψm, hψb⟩ := bdd_fst hψ.1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => (hψ.1.continuous.bounded_above_of_compact_support hψ.2.1).choose_spec y)
  have hint2 : Integrable (fun p : P n => G p * ((g p.1 : ℂ) * T χ p.2))
      (volume.restrict (A ×ˢ B)) := by
    have := (integrable_mul_bdd hG (hψm.restrict.mul hm.restrict)
      ((ae_restrict_of_ae hψb).mp ((ae_restrict_of_ae hb).mono fun p h1 h2 =>
        (norm_mul_le _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2)))))
    exact this
  rw [volume_restrict_rect] at hint2
  have e1 : ∫ x, g x • (∫ y in B, G (x, y) * T χ y) =
      ∫ x in A, ∫ y in B, G (x, y) * ((g x : ℂ) * T χ y) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A)]
    · refine setIntegral_congr_fun hA.measurableSet fun x _ => ?_
      simp only [Complex.real_smul]
      rw [← integral_const_mul]
      congr 1; funext y; ring
    · intro x hx
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hgA h))]
  rw [e1, ← integral_prod _ hint2, ← volume_restrict_rect]
  exact h _ χ hψ hχ

/-! ### Fibre equations imply the product equation -/

theorem prod_of_fibre_x {T : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT : GoodX T A)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) {G : P n → ℂ}
    (hG : MemLp G 2 (volume.restrict (A ×ˢ B)))
    (hfib : ∀ᵐ y ∂(volume.restrict B), L2Sol T A (fun x => G (x, y)))
    {φ : P n → ℂ} (hφ : TestOn (A ×ˢ B) φ) : ∫ p in A ×ˢ B, G p * inX T φ p = 0 := by
  have := finite_rect hAf hBf
  obtain ⟨hm, ⟨C, hC⟩, -⟩ := hT φ hφ.1 hφ.2.1 (hφ.2.2.trans (prod_mono le_rfl (subset_univ _)))
  have hint := integrable_mul_bdd hG hm.restrict (ae_restrict_of_ae hC)
  rw [volume_restrict_rect] at hint ⊢
  rw [integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hfib] with y hy
  have hs := testFn_slice_x hφ y
  exact hy.2 _ hs.1 hs.2.1 hs.2.2

theorem prod_of_fibre_y {T : (E n → ℂ) → E n → ℂ} {A B : Set (E n)} (hT : GoodY T B)
    (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤) {G : P n → ℂ}
    (hG : MemLp G 2 (volume.restrict (A ×ˢ B)))
    (hfib : ∀ᵐ x ∂(volume.restrict A), L2Sol T B (fun y => G (x, y)))
    {φ : P n → ℂ} (hφ : TestOn (A ×ˢ B) φ) : ∫ p in A ×ˢ B, G p * inY T φ p = 0 := by
  have := finite_rect hAf hBf
  obtain ⟨hm, ⟨C, hC⟩, -⟩ := hT φ hφ.1 hφ.2.1 (hφ.2.2.trans (prod_mono (subset_univ _) le_rfl))
  have hint := integrable_mul_bdd hG hm.restrict (ae_restrict_of_ae hC)
  rw [volume_restrict_rect] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hfib] with x hx
  have hs := testFn_slice_y hφ x
  exact hx.2 _ hs.1 hs.2.1 hs.2.2

/-- Whole-space integrals against `inX T φ` are integrals over any set containing the support. -/
theorem integral_inX_eq {T : (E n → ℂ) → E n → ℂ} {A : Set (E n)} (hT : GoodX T A)
    {X : Set (P n)} (hXA : X ⊆ A ×ˢ univ) {φ : P n → ℂ} (hφ : TestOn X φ) (F : P n → ℂ) :
    ∫ p, F p * inX T φ p = ∫ p in X, F p * inX T φ p := by
  obtain ⟨-, -, hz⟩ := hT φ hφ.1 hφ.2.1 (hφ.2.2.trans hXA)
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
  rw [hz p (fun h => hp (hφ.2.2 h)), mul_zero]

theorem integral_inY_eq {T : (E n → ℂ) → E n → ℂ} {B : Set (E n)} (hT : GoodY T B)
    {X : Set (P n)} (hXB : X ⊆ univ ×ˢ B) {φ : P n → ℂ} (hφ : TestOn X φ) (F : P n → ℂ) :
    ∫ p, F p * inY T φ p = ∫ p in X, F p * inY T φ p := by
  obtain ⟨-, -, hz⟩ := hT φ hφ.1 hφ.2.1 (hφ.2.2.trans hXB)
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
  rw [hz p (fun h => hp (hφ.2.2 h)), mul_zero]

end LocalCalderon.Thm21.Cross
