module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.Thm21CrossFibre
public import Proof.LocalCalderon.Thm21CrossOps
public import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! B2 `green_joint`: off the diagonal the Green kernel is a joint weak solution.

Step 1 (rectangle): on a rectangle `A × B` with closures disjoint, tensor tests are handled by the
two-sided inverse properties of the kernel; the fibre lemmas of `Thm21CrossFibre` promote this
to all tests supported in `A × B`.  Step 2 (patching): a smooth partition of unity subordinate to
finitely many such rectangles splits a general test function. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21.Cross
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem goodOp_mono {T : (E n → ℂ) → E n → ℂ} {Ω A : Set (E n)} (h : GoodOp T Ω) (hA : A ⊆ Ω) :
    GoodOp T A :=
  ⟨h.cmul, fun ψ hψ => h.meas ψ ⟨hψ.1, hψ.2.1, hψ.2.2.trans hA⟩,
    fun ψ hψ => h.bdd ψ ⟨hψ.1, hψ.2.1, hψ.2.2.trans hA⟩,
    fun ψ hψ => h.zero ψ ⟨hψ.1, hψ.2.1, hψ.2.2.trans hA⟩⟩

theorem goodX_mono {T : (E n → ℂ) → E n → ℂ} {Ω A : Set (E n)} (h : GoodX T Ω) (hA : A ⊆ Ω) :
    GoodX T A := fun φ h1 h2 h3 => h φ h1 h2 (h3.trans (Set.prod_mono hA le_rfl))

theorem goodY_mono {T : (E n → ℂ) → E n → ℂ} {Ω A : Set (E n)} (h : GoodY T Ω) (hA : A ⊆ Ω) :
    GoodY T A := fun φ h1 h2 h3 => h φ h1 h2 (h3.trans (Set.prod_mono le_rfl hA))

/-- A smooth compactly supported function is `H²_loc`. -/
theorem h2Loc_smooth (U : Opens (E n)) {χ : E n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : H2Loc U χ (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ)) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ χ)) := h1.fderiv_right (m := ∞) (by simp)
  have hc1 : HasCompactSupport (fderiv ℝ χ) := hc.fderiv ℝ
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ χ)) := hc1.fderiv ℝ
  have l2 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E n → F), Continuous f →
      HasCompactSupport f → L2Loc (U : Set (E n)) f := fun f hf hfc K _ _ =>
    (hf.memLp_of_hasCompactSupport (p := 2) (μ := volume) hfc).restrict K
  refine ⟨⟨l2 _ hχ.continuous hc, l2 _ h1.continuous hc1, ?_⟩, l2 _ h2.continuous hc2, ?_⟩
  · exact ContDiffOn.hasWeakFDerivOn_fderiv (μ := volume) (hχ.contDiffOn.of_le (by simp))
  · exact ContDiffOn.hasWeakFDerivOn_fderiv (μ := volume) (h1.contDiffOn.of_le (by simp))


/-! ### Rectangles -/

section Rect
variable {L : Op n} {U : Opens (E n)} {G : P n → ℂ} {A B : Set (E n)}

theorem memLp_two_cont {χ : E n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    MemLp χ 2 volume := hχ.continuous.memLp_of_hasCompactSupport hc

theorem mul_eq_zero_of_disjoint {ψ χ : E n → ℂ} (hAB : Disjoint A B) (hψ : TestFn A ψ)
    (hχ : TestFn B χ) (x : E n) : χ x * ψ x = 0 := by
  by_cases hx : x ∈ A
  · have : x ∉ B := fun hb => (Set.disjoint_left.mp hAB hx hb)
    have : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => this (hχ.2.2 h))
    simp [this]
  · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h))
    simp [this]

theorem integ_x {T : (E n → ℂ) → E n → ℂ} (hT : GoodOp T A) (hAf : volume A ≠ ⊤)
    (hBf : volume B ≠ ⊤) (hG : MemLp G 2 (volume.restrict (A ×ˢ B))) {ψ χ : E n → ℂ}
    (hψ : TestFn A ψ) (hχ : TestFn B χ) :
    Integrable (fun p : P n => G p * (χ p.2 * T ψ p.1)) (volume.restrict (A ×ˢ B)) := by
  have := finite_rect hAf hBf
  obtain ⟨hm, hb⟩ := hT.fst hψ
  obtain ⟨hχm, hχb⟩ := bdd_snd hχ.1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => (hχ.1.continuous.bounded_above_of_compact_support hχ.2.1).choose_spec y)
  exact integrable_mul_bdd hG (hχm.restrict.mul hm.restrict)
    ((ae_restrict_of_ae hχb).mp ((ae_restrict_of_ae hb).mono fun p h1 h2 =>
      (norm_mul_le _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2))))

theorem integ_y {T : (E n → ℂ) → E n → ℂ} (hT : GoodOp T B) (hAf : volume A ≠ ⊤)
    (hBf : volume B ≠ ⊤) (hG : MemLp G 2 (volume.restrict (A ×ˢ B))) {ψ χ : E n → ℂ}
    (hψ : TestFn A ψ) (hχ : TestFn B χ) :
    Integrable (fun p : P n => G p * (ψ p.1 * T χ p.2)) (volume.restrict (A ×ˢ B)) := by
  have := finite_rect hAf hBf
  obtain ⟨hm, hb⟩ := hT.snd hχ
  obtain ⟨hψm, hψb⟩ := bdd_fst hψ.1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun y => (hψ.1.continuous.bounded_above_of_compact_support hψ.2.1).choose_spec y)
  exact integrable_mul_bdd hG (hψm.restrict.mul hm.restrict)
    ((ae_restrict_of_ae hψb).mp ((ae_restrict_of_ae hb).mono fun p h1 h2 =>
      (norm_mul_le _ _).trans (mul_le_mul h2 h1 (norm_nonneg _) ((norm_nonneg _).trans h2))))

/-- Tensor tests in `x`: `∫∫ G χ(y) Lᵀψ(x) = 0` for disjoint supports. -/
theorem tensor_x (hG : GreenKernel L U G) (hAU : A ⊆ (U : Set (E n))) (hBU : B ⊆ (U : Set (E n)))
    (hAB : Disjoint A B) (hT : GoodOp L.appT A) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    (hG2 : MemLp G 2 (volume.restrict (A ×ˢ B))) {ψ χ : E n → ℂ} (hψ : TestFn A ψ)
    (hχ : TestFn B χ) : ∫ p in A ×ˢ B, G p * (χ p.2 * L.appT ψ p.1) = 0 := by
  have hr := hG.right_inv χ (memLp_two_cont hχ.1 hχ.2.1) hχ.2.1 (hχ.2.2.trans hBU) ψ hψ.1
    hψ.2.1 (hψ.2.2.trans hAU)
  have h0 : (fun x => χ x * ψ x) = fun _ => 0 := funext fun x => mul_eq_zero_of_disjoint hAB hψ hχ x
  rw [h0] at hr
  simp only [integral_zero] at hr
  have hint := integ_x hT hAf hBf hG2 hψ hχ
  rw [volume_restrict_rect] at hint ⊢
  rw [integral_prod _ hint]
  have e1 : ∀ x, ∫ y in B, G (x, y) * (χ y * L.appT ψ x) = kernelOp (U : Set (E n)) G χ x * L.appT ψ x := by
    intro x
    unfold kernelOp
    rw [← integral_mul_const]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := B) (t := (U : Set (E n)))
      U.isOpen.measurableSet hBU]
    · congr 1; funext y; ring
    · intro y hy
      have : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hχ.2.2 h))
      simp [this]
  simp only [e1]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hr
  · intro x hx
    rw [hT.zero ψ hψ x (fun h => hx (hψ.2.2 h)), mul_zero]

/-- Tensor tests in `y`. -/
theorem tensor_y (hG : GreenKernel L U G) (hAU : A ⊆ (U : Set (E n))) (hBU : B ⊆ (U : Set (E n)))
    (hAB : Disjoint A B) (hT : GoodOp L.app B) (hAf : volume A ≠ ⊤) (hBf : volume B ≠ ⊤)
    (hG2 : MemLp G 2 (volume.restrict (A ×ˢ B))) {ψ χ : E n → ℂ} (hψ : TestFn A ψ)
    (hχ : TestFn B χ) : ∫ p in A ×ˢ B, G p * (ψ p.1 * L.app χ p.2) = 0 := by
  have hl := hG.left_inv χ _ _ (h2Loc_smooth U hχ.1 hχ.2.1) hχ.2.1 (hχ.2.2.trans hBU)
  have hint := integ_y hT hAf hBf hG2 hψ hχ
  rw [volume_restrict_rect] at hint ⊢
  rw [integral_prod _ hint]
  have e1 : ∀ x, ∫ y in B, G (x, y) * (ψ x * L.app χ y) = ψ x * kernelOp (U : Set (E n)) G (L.app χ) x := by
    intro x
    unfold kernelOp
    rw [← integral_const_mul]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := B) (t := (U : Set (E n)))
      U.isOpen.measurableSet hBU]
    · congr 1; funext y; ring
    · intro y hy
      have : L.app χ y = 0 := hT.zero χ hχ y (fun h => hy.2 (hχ.2.2 h))
      simp [this]
  simp only [e1]
  have hl' : ∀ᵐ x ∂(volume.restrict A), kernelOp (U : Set (E n)) G (L.app χ) x = χ x :=
    ae_restrict_of_ae_restrict_of_subset hAU hl
  have : ∀ᵐ x ∂(volume.restrict A), ψ x * kernelOp (U : Set (E n)) G (L.app χ) x = 0 := by
    filter_upwards [hl'] with x hx
    rw [hx, mul_comm]
    exact mul_eq_zero_of_disjoint hAB hψ hχ x
  rw [integral_eq_zero_of_ae this]


theorem joint_rect (hL : L.Admissible U) (hG : GreenKernel L U G) (hA : IsOpen A) (hB : IsOpen B)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) (hAU : A ⊆ (U : Set (E n)))
    (hBU : B ⊆ (U : Set (E n)))
    (hcl : closure A ×ˢ closure B ⊆ (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag))
    {φ : P n → ℂ} (hφ : TestOn (A ×ˢ B) φ) :
    (∫ p, G p * inX L.appT φ p = 0) ∧ (∫ p, G p * inY L.app φ p = 0) := by
  have hAf : volume A ≠ ⊤ := hAb.measure_lt_top.ne
  have hBf : volume B ≠ ⊤ := hBb.measure_lt_top.ne
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    exact (hcl (show (z, z) ∈ closure A ×ˢ closure B from ⟨subset_closure hzA, subset_closure hzB⟩)).2 (Set.mem_diagonal z)
  have hK : IsCompact (closure A ×ˢ closure B) := hAb.isCompact_closure.prod hBb.isCompact_closure
  have hG2 : MemLp G 2 (volume.restrict (A ×ˢ B)) :=
    (hG.offDiag_l2 _ hcl hK).mono_measure
      (Measure.restrict_mono (Set.prod_mono subset_closure subset_closure) le_rfl)
  have g1 := goodOp_mono (goodOp_appT hL U.isOpen) hAU
  have g2 := goodOp_mono (goodOp_app hL U.isOpen) hBU
  have gx := goodX_mono (goodX_appT hL U.isOpen) hAU
  have gy := goodY_mono (goodY_app hL U.isOpen) hBU
  constructor
  · have hfib := ae_fibre_x g1 hB hAf hBf hG2 fun ψ χ hψ hχ => tensor_x hG hAU hBU hAB g1 hAf hBf hG2 hψ hχ
    have := prod_of_fibre_x gx hAf hBf hG2 hfib hφ
    rw [integral_inX_eq gx (X := A ×ˢ B) (Set.prod_mono le_rfl (subset_univ _)) hφ]
    exact this
  · have hfib := ae_fibre_y g2 hA hAf hBf hG2 fun ψ χ hψ hχ => tensor_y hG hAU hBU hAB g2 hAf hBf hG2 hψ hχ
    have := prod_of_fibre_y gy hAf hBf hG2 hfib hφ
    rw [integral_inY_eq gy (X := A ×ˢ B) (Set.prod_mono (subset_univ _) le_rfl) hφ]
    exact this

end Rect


/-! ### Linearity of the operators on finite sums of test functions -/

theorem app_finsum {ι : Type*} (L : Op n) (s : Finset ι) {v : ι → E n → ℂ}
    (hv : ∀ i ∈ s, ContDiff ℝ ∞ (v i)) (x : E n) :
    L.app (fun z => ∑ i ∈ s, v i z) x = ∑ i ∈ s, L.app (v i) x := by
  have hd : ∀ i ∈ s, ∀ z, DifferentiableAt ℝ (v i) z := fun i hi z =>
    (hv i hi).differentiable (by simp) z
  have hd1 : ∀ i ∈ s, ∀ z, DifferentiableAt ℝ (fderiv ℝ (v i)) z := fun i hi z =>
    ((hv i hi).fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
  have h1 : fderiv ℝ (fun z => ∑ i ∈ s, v i z) = fun z => ∑ i ∈ s, fderiv ℝ (v i) z :=
    funext fun z => fderiv_fun_sum (fun i hi => hd i hi z)
  have h2 : fderiv ℝ (fun z => ∑ i ∈ s, fderiv ℝ (v i) z) x =
      ∑ i ∈ s, fderiv ℝ (fderiv ℝ (v i)) x := fderiv_fun_sum (fun i hi => hd1 i hi x)
  simp only [Op.app, Op.jet]
  rw [h1, h2]
  simp only [Finset.mul_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  simp [Finset.mul_sum]
  have e1 : ∀ f : ι → Fin n → Fin n → ℂ,
      ∑ i, ∑ k, ∑ j ∈ s, f j i k = ∑ j ∈ s, ∑ i, ∑ k, f j i k := fun f =>
    (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
  have e2 : ∀ f : ι → Fin n → ℂ, ∑ i, ∑ j ∈ s, f j i = ∑ j ∈ s, ∑ i, f j i := fun f =>
    Finset.sum_comm
  rw [e1 (fun j i k => L.a x i k * (fderiv ℝ (fderiv ℝ (v j)) x (axis i)) (axis k)),
    e2 (fun j i => L.b x i * (fderiv ℝ (v j) x) (axis i))]


theorem appT_finsum {ι : Type*} {L : Op n} {U : Set (E n)} (hU : IsOpen U)
    (hL : L.Admissible U) (s : Finset ι) {v : ι → E n → ℂ}
    (hv : ∀ i ∈ s, ContDiff ℝ ∞ (v i)) (hs : ∀ i ∈ s, tsupport (v i) ⊆ U) (x : E n) :
    L.appT (fun z => ∑ i ∈ s, v i z) x = ∑ i ∈ s, L.appT (v i) x := by
  obtain ⟨ha, hb, -⟩ := hL
  by_cases hx : x ∈ U
  · have hsum : ContDiff ℝ ∞ (fun z => ∑ i ∈ s, v i z) := ContDiff.sum fun i hi => hv i hi
    rw [PU.Op.appT_eq L hU ha hb (hsum.contDiffAt.of_le (by simp)) hx,
      app_finsum _ s hv]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [PU.Op.appT_eq L hU ha hb ((hv i hi).contDiffAt.of_le (by simp)) hx]
  · have hz : ∀ i ∈ s, ∀ᶠ z in 𝓝 x, v i z = 0 := fun i hi =>
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs i hi h))).mono fun z hz => hz
    have hz' : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, v i z = 0 := (Filter.eventually_all_finset s).mpr hz
    have h1 : (fun z => ∑ i ∈ s, v i z) =ᶠ[𝓝 x] 0 :=
      hz'.mono fun z h => by simp [Finset.sum_eq_zero h]
    rw [(PU.app_appT_zero' L h1).2]
    refine (Finset.sum_eq_zero fun i hi => ?_).symm
    exact (PU.app_appT_zero' L (hz i hi |>.mono fun z h => h)).2

theorem testOn_mono {X Y : Set (P n)} (h : X ⊆ Y) {φ : P n → ℂ} (hφ : TestOn X φ) : TestOn Y φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩

section Lin
variable {L : Op n} {U : Opens (E n)} {G : P n → ℂ}

theorem inX_finsum {ι : Type*} (hL : L.Admissible U) (s : Finset ι) {f : ι → P n → ℂ}
    (hf : ∀ i ∈ s, TestOn ((U : Set (E n)) ×ˢ (U : Set (E n))) (f i)) (p : P n) :
    inX L.appT (fun z => ∑ i ∈ s, f i z) p = ∑ i ∈ s, inX L.appT (f i) p := by
  simp only [inX]
  exact appT_finsum U.isOpen hL s (fun i hi => (testFn_slice_x (hf i hi) p.2).1)
    (fun i hi => (testFn_slice_x (hf i hi) p.2).2.2) p.1

theorem inY_finsum {ι : Type*} (s : Finset ι) {f : ι → P n → ℂ}
    (hf : ∀ i ∈ s, TestOn ((U : Set (E n)) ×ˢ (U : Set (E n))) (f i)) (p : P n) :
    inY L.app (fun z => ∑ i ∈ s, f i z) p = ∑ i ∈ s, inY L.app (f i) p := by
  simp only [inY]
  exact app_finsum L s (fun i hi => (testFn_slice_y (hf i hi) p.1).1) p.2

theorem integrable_inX (hL : L.Admissible U) (hG : GreenKernel L U G)
    {φ : P n → ℂ} (hφ : TestOn (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) φ) :
    Integrable (fun p => G p * inX L.appT φ p) := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hG2 := hG.offDiag_l2 _ hφ.2.2 hK
  have hφ' := testOn_mono (inter_subset_left : _ ⊆ (U : Set (E n)) ×ˢ (U : Set (E n))) hφ
  obtain ⟨hm, ⟨C, hC⟩, hz⟩ := goodX_appT hL U.isOpen φ hφ.1 hφ.2.1
    (hφ'.2.2.trans (Set.prod_mono le_rfl (subset_univ _)))
  have : IsFiniteMeasure (volume.restrict (tsupport φ)) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hi := integrable_mul_bdd hG2 hm.restrict (ae_restrict_of_ae hC)
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp hi
  intro p hp
  by_contra hpK
  exact hp (by simp [hz p hpK])

theorem integrable_inY (hL : L.Admissible U) (hG : GreenKernel L U G)
    {φ : P n → ℂ} (hφ : TestOn (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) φ) :
    Integrable (fun p => G p * inY L.app φ p) := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hG2 := hG.offDiag_l2 _ hφ.2.2 hK
  have hφ' := testOn_mono (inter_subset_left : _ ⊆ (U : Set (E n)) ×ˢ (U : Set (E n))) hφ
  obtain ⟨hm, ⟨C, hC⟩, hz⟩ := goodY_app hL U.isOpen φ hφ.1 hφ.2.1
    (hφ'.2.2.trans (Set.prod_mono (subset_univ _) le_rfl))
  have : IsFiniteMeasure (volume.restrict (tsupport φ)) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hi := integrable_mul_bdd hG2 hm.restrict (ae_restrict_of_ae hC)
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp hi
  intro p hp
  by_contra hpK
  exact hp (by simp [hz p hpK])

end Lin


/-! ### Patching -/

/-- A linear-in-finite-sums functional vanishing on tests supported in small rectangles around
every point of `X0` vanishes on all tests supported in `X0`. -/
theorem patch {X0 : Set (P n)} (Λ : (P n → ℂ) → ℂ)
    (hadd : ∀ (ι : Type) (s : Finset ι) (f : ι → P n → ℂ), (∀ i ∈ s, TestOn X0 (f i)) →
      Λ (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, Λ (f i))
    (hloc : ∀ p ∈ X0, ∃ ρ > 0, Metric.ball p.1 ρ ×ˢ Metric.ball p.2 ρ ⊆ X0 ∧
      ∀ φ, TestOn (Metric.ball p.1 ρ ×ˢ Metric.ball p.2 ρ) φ → Λ φ = 0)
    {φ : P n → ℂ} (hφ : TestOn X0 φ) : Λ φ = 0 := by
  choose! ρ hρ hsub hΛ using hloc
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφ.2.1
  have hKX : K ⊆ X0 := hφ.2.2
  have hpos : ∀ i : K, 0 < ρ i.1 := fun i => hρ i.1 (hKX i.2)
  let B1 : ∀ i : K, ContDiffBump (i.1.1) := fun i =>
    ⟨ρ i.1 / 4, ρ i.1 / 2, by linarith [hpos i], by linarith [hpos i]⟩
  let B2 : ∀ i : K, ContDiffBump (i.1.2) := fun i =>
    ⟨ρ i.1 / 4, ρ i.1 / 2, by linarith [hpos i], by linarith [hpos i]⟩
  let g : K → P n → ℝ := fun i z => B1 i z.1 * B2 i z.2
  have gnn : ∀ i z, 0 ≤ g i z := fun i z => mul_nonneg (B1 i).nonneg (B2 i).nonneg
  have gcd : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    ((B1 i).contDiff.comp contDiff_fst).mul ((B2 i).contDiff.comp contDiff_snd)
  have gpos : ∀ i z, z ∈ Metric.ball i.1.1 (ρ i.1 / 2) ×ˢ Metric.ball i.1.2 (ρ i.1 / 2) →
      0 < g i z := fun i z hz => mul_pos ((B1 i).pos_of_mem_ball hz.1) ((B2 i).pos_of_mem_ball hz.2)
  have gsupp : ∀ i z, g i z ≠ 0 →
      z ∈ Metric.closedBall i.1.1 (ρ i.1 / 2) ×ˢ Metric.closedBall i.1.2 (ρ i.1 / 2) := by
    intro i z hz
    have h1 : B1 i z.1 ≠ 0 := left_ne_zero_of_mul hz
    have h2 : B2 i z.2 ≠ 0 := right_ne_zero_of_mul hz
    have e1 : z.1 ∈ Metric.ball i.1.1 (ρ i.1 / 2) := by
      have : z.1 ∈ Function.support (B1 i) := h1
      rw [(B1 i).support_eq] at this
      exact this
    have e2 : z.2 ∈ Metric.ball i.1.2 (ρ i.1 / 2) := by
      have : z.2 ∈ Function.support (B2 i) := h2
      rw [(B2 i).support_eq] at this
      exact this
    exact ⟨Metric.ball_subset_closedBall e1, Metric.ball_subset_closedBall e2⟩
  obtain ⟨t, htcov⟩ := hK.elim_nhds_subcover'
    (fun p hp => Metric.ball p.1 (ρ p / 2) ×ˢ Metric.ball p.2 (ρ p / 2)) (fun p hp =>
      (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self (by linarith [hρ p (hKX hp)]),
          Metric.mem_ball_self (by linarith [hρ p (hKX hp)])⟩)
  set h : P n → ℝ := fun z => ∑ i ∈ t, g i z with hh
  have hhc : ContDiff ℝ ∞ h := ContDiff.sum fun i _ => gcd i
  have hhpos : ∀ z ∈ K, 0 < h z := by
    intro z hz
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (htcov hz)
    exact lt_of_lt_of_le (gpos i z hzi) (Finset.single_le_sum (fun j _ => gnn j z) hi)
  let φ' : K → P n → ℂ := fun i z => ((g i z / h z : ℝ) : ℂ) * φ z
  have hsupp : ∀ i z, φ' i z ≠ 0 → z ∈ K := fun i z hz =>
    subset_tsupport φ (right_ne_zero_of_mul hz)
  have hts : ∀ i, tsupport (φ' i) ⊆ K := fun i =>
    closure_minimal (fun z hz => hsupp i z hz) (isClosed_tsupport φ)
  have hO : IsOpen {z | 0 < h z} := isOpen_lt continuous_const hhc.continuous
  have hφ'd : ∀ i, ContDiff ℝ ∞ (φ' i) := by
    intro i
    refine contDiff_of_tsub hO ?_ ((hts i).trans fun z hz => hhpos z hz)
    have : ContDiffOn ℝ ∞ (fun z => g i z / h z) {z | 0 < h z} :=
      (gcd i).contDiffOn.div hhc.contDiffOn fun z hz => ne_of_gt hz
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn this).mul hφ.1.contDiffOn
  have hφ'c : ∀ i, HasCompactSupport (φ' i) := fun i =>
    hK.of_isClosed_subset (isClosed_tsupport _) (hts i)
  have hφ'ball : ∀ i, tsupport (φ' i) ⊆
      Metric.ball i.1.1 (ρ i.1) ×ˢ Metric.ball i.1.2 (ρ i.1) := by
    intro i
    have hc : IsClosed (Metric.closedBall i.1.1 (ρ i.1 / 2) ×ˢ Metric.closedBall i.1.2 (ρ i.1 / 2)) :=
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    refine (closure_minimal (fun z hz => gsupp i z ?_) hc).trans fun z hz => ?_
    · intro h0
      exact hz (by simp [φ', h0])
    · have := hpos i
      exact ⟨Metric.closedBall_subset_ball (by linarith) hz.1,
        Metric.closedBall_subset_ball (by linarith) hz.2⟩
  have hsumeq : φ = fun z => ∑ i ∈ t, φ' i z := by
    funext z
    by_cases hz : z ∈ K
    · have hz0 := hhpos z hz
      simp only [φ']
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div]
      have : ∑ i ∈ t, g i z = h z := rfl
      rw [this, div_self hz0.ne']
      simp
    · have : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [φ', this]
  have htest : ∀ i ∈ t, TestOn X0 (φ' i) := fun i _ =>
    ⟨hφ'd i, hφ'c i, (hts i).trans hKX⟩
  rw [hsumeq, hadd K t φ' htest]
  exact Finset.sum_eq_zero fun i _ =>
    hΛ i.1 (hKX i.2) _ ⟨hφ'd i, hφ'c i, hφ'ball i⟩


/-- Local rectangles: around each point of `X0` there is a rectangle on which the two
functionals vanish (from `joint_rect`). -/
theorem exists_rect {L : Op n} {U : Opens (E n)} (hL : L.Admissible U) {G : P n → ℂ}
    (hG : GreenKernel L U G) {p : P n}
    (hp : p ∈ ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) :
    ∃ ρ > 0, Metric.ball p.1 ρ ×ˢ Metric.ball p.2 ρ ⊆
        ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag ∧
      ∀ φ, TestOn (Metric.ball p.1 ρ ×ˢ Metric.ball p.2 ρ) φ →
        (∫ q, G q * inX L.appT φ q = 0) ∧ (∫ q, G q * inY L.app φ q = 0) := by
  have hopen : IsOpen (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) :=
    (U.isOpen.prod U.isOpen).inter isClosed_diagonal.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp
  have hcb : Metric.closedBall p.1 (ε / 2) ×ˢ Metric.closedBall p.2 (ε / 2) ⊆
      ((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag := by
    rw [_root_.closedBall_prod_same]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hAU : Metric.ball p.1 (ε / 2) ⊆ (U : Set (E n)) := fun a ha =>
    (hcb (show (a, p.2) ∈ Metric.closedBall p.1 (ε / 2) ×ˢ Metric.closedBall p.2 (ε / 2) from
      ⟨Metric.ball_subset_closedBall ha, Metric.mem_closedBall_self (by linarith)⟩)).1.1
  have hBU : Metric.ball p.2 (ε / 2) ⊆ (U : Set (E n)) := fun b hb =>
    (hcb (show (p.1, b) ∈ Metric.closedBall p.1 (ε / 2) ×ˢ Metric.closedBall p.2 (ε / 2) from
      ⟨Metric.mem_closedBall_self (by linarith), Metric.ball_subset_closedBall hb⟩)).1.2
  refine ⟨ε / 2, by linarith, ?_, fun φ hφ => ?_⟩
  · exact (Set.prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall).trans hcb
  · exact joint_rect hL hG Metric.isOpen_ball Metric.isOpen_ball Metric.isBounded_ball
      Metric.isBounded_ball hAU hBU
      ((Set.prod_mono Metric.closure_ball_subset_closedBall Metric.closure_ball_subset_closedBall).trans hcb) hφ

end LocalCalderon.Thm21.GK

namespace LocalCalderon.Thm21
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21.GK

variable {n : ℕ}

/-- B2. Off the diagonal `G` is a joint solution: `A_{1,x}G = 0`, `A_{1,y}ᵀG = 0`. -/
theorem green_joint {L : Op n} {U : Opens (E n)} (hL : L.Admissible U) {G : P n → ℂ}
    (hG : GreenKernel L U G) :
    WeakJoint L.appT L.app (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) G := by
  refine ⟨hG.offDiag_l2, fun φ hφ => ⟨?_, ?_⟩⟩
  · refine patch (fun φ => ∫ p, G p * inX L.appT φ p) ?_ ?_ hφ
    · intro ι s f hf
      have hf' : ∀ i ∈ s, TestOn ((U : Set (E n)) ×ˢ (U : Set (E n))) (f i) := fun i hi =>
        testOn_mono inter_subset_left (hf i hi)
      simp only [inX_finsum hL s hf', Finset.mul_sum]
      exact integral_finsetSum s fun i hi => integrable_inX hL hG (hf i hi)
    · intro p hp
      obtain ⟨ρ, hρ, hsub, h⟩ := exists_rect hL hG hp
      exact ⟨ρ, hρ, hsub, fun φ hφ => (h φ hφ).1⟩
  · refine patch (fun φ => ∫ p, G p * inY L.app φ p) ?_ ?_ hφ
    · intro ι s f hf
      have hf' : ∀ i ∈ s, TestOn ((U : Set (E n)) ×ˢ (U : Set (E n))) (f i) := fun i hi =>
        testOn_mono inter_subset_left (hf i hi)
      simp only [inY_finsum s hf', Finset.mul_sum]
      exact integral_finsetSum s fun i hi => integrable_inY hL hG (hf i hi)
    · intro p hp
      obtain ⟨ρ, hρ, hsub, h⟩ := exists_rect hL hG hp
      exact ⟨ρ, hρ, hsub, fun φ hφ => (h φ hφ).2⟩

end LocalCalderon.Thm21
