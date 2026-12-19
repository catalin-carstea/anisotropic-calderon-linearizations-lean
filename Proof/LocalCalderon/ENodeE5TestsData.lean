module
public import Proof.LocalCalderon.ENodeE5Ops
public import Proof.LocalCalderon.ENodeE5RemTest
import Proof.LocalCalderon.ENodeE6Scale
import Proof.LocalCalderon.ENodeE6Alg
import Proof.LocalCalderon.ENodeE3MassD
import Proof.LocalCalderon.ENodeGlue
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem mono_smooth (ν : Fin n → ℕ) : ContDiff ℝ ∞ (mono ν) := by
  unfold mono
  generalize (Finset.univ : Finset (Fin n)) = t
  induction t using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E n => (1 : ℂ)))
  | @insert i t hi ht =>
    simp only [Finset.prod_insert hi]
    exact ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).pow _).mul ht

theorem mono_uniform (n : ℕ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ν : Fin n → ℕ), ∑ i, ν i ≤ 3 →
      ∀ x ∈ closedBall (0 : E n) R,
        ‖mono ν x‖ + ‖fderiv ℝ (mono ν) x‖ + ‖iteratedFDeriv ℝ 2 (mono ν) x‖ ≤ B := by
  let N := Fin n → Fin 4
  let z := fun (ν : N) (x : E n) =>
    ‖mono (fun i => (ν i : ℕ)) x‖ + ‖fderiv ℝ (mono fun i => (ν i : ℕ)) x‖ +
      ‖iteratedFDeriv ℝ 2 (mono fun i => (ν i : ℕ)) x‖
  have hb (ν : N) : ∃ Bν : ℝ, 0 ≤ Bν ∧ ∀ x ∈ closedBall (0 : E n) R, z ν x ≤ Bν := by
    have h := mono_smooth (fun i => (ν i : ℕ))
    have hcont : Continuous (z ν) := ((h.continuous.norm).add (h.continuous_fderiv (by simp)).norm).add
      (h.continuous_iteratedFDeriv (by simp)).norm
    obtain ⟨Bν, hBν⟩ := (isCompact_closedBall (0 : E n) R).bddAbove_image hcont.continuousOn
    exact ⟨max 0 Bν, le_max_left _ _, fun x hx => (hBν ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  choose Bν hBν using hb
  refine ⟨∑ ν, Bν ν, Finset.sum_nonneg (fun _ _ => (hBν _).1), fun ν hν x hx => ?_⟩
  let ν' : N := fun i => ⟨ν i, by
    have hi : ν i ≤ ∑ j, ν j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩
  exact ((hBν ν').2 x hx).trans
    (Finset.single_le_sum (f := Bν) (fun i _ => (hBν i).1) (Finset.mem_univ ν'))

theorem smooth_test_bound {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    let B := (c2norm φ).toReal
    ENNReal.ofReal B = c2norm φ ∧
    ∀ x, ‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖ ≤ B := by
  have hfin := ENodeE6.c2norm_ne_top hφ hφc
  refine ⟨ENNReal.ofReal_toReal hfin, fun x => ?_⟩
  have h : ‖φ x‖ₑ + ‖fderiv ℝ φ x‖ₑ + ‖iteratedFDeriv ℝ 2 φ x‖ₑ ≤ c2norm φ :=
    le_iSup (fun x => ‖φ x‖ₑ + ‖fderiv ℝ φ x‖ₑ + ‖iteratedFDeriv ℝ 2 φ x‖ₑ) x
  simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖), ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)] using
      ENNReal.toReal_mono hfin h

theorem measurable_bounded_supported {a : E n → ℂ} {D : Set (E n)} (hD : IsCompact D)
    (ha : AEStronglyMeasurable a volume) (ha0 : ∀ x ∉ D, a x = 0)
    {B : ℝ} (hB : 0 ≤ B) (hab : ∀ᵐ x ∂volume.restrict D, ‖a x‖ ≤ B) :
    ∃ g : E n → ℂ, Measurable g ∧ g =ᵐ[volume] a ∧
      (∀ x ∉ D, g x = 0) ∧ ∀ x, ‖g x‖ ≤ B := by
  let b := ha.aemeasurable.mk a
  have hb : Measurable b := ha.aemeasurable.measurable_mk
  let D' := D ∩ (fun x => ‖b x‖) ⁻¹' Iic B
  have hD' : MeasurableSet D' := hD.measurableSet.inter (measurableSet_Iic.preimage hb.norm)
  refine ⟨D'.indicator b, hb.indicator hD', ?_, ?_, ?_⟩
  · have hab' := (ae_restrict_iff' hD.measurableSet).1 hab
    filter_upwards [hab', ha.aemeasurable.ae_eq_mk] with x hx hbx
    change a x = b x at hbx
    by_cases hd : x ∈ D
    · have hl : ‖b x‖ ≤ B := by rw [← hbx]; exact hx hd
      exact (indicator_of_mem (show x ∈ D' from ⟨hd, hl⟩) _).trans hbx.symm
    · rw [indicator_of_notMem (fun h : x ∈ D' => hd h.1), ha0 x hd]
  · exact fun x hx => indicator_of_notMem (fun h : x ∈ D' => hx h.1) _
  · intro x
    by_cases hx : x ∈ D'
    · rw [indicator_of_mem hx]
      exact hx.2
    · simp [indicator_of_notMem hx, hB]

theorem memLp_bounded_supported {a : E n → ℂ} {D : Set (E n)} (hD : IsCompact D)
    (ha : AEStronglyMeasurable a volume) (ha0 : ∀ x ∉ D, a x = 0)
    {B : ℝ} (hab : ∀ᵐ x ∂volume.restrict D, ‖a x‖ ≤ B) :
    MemLp a 2 volume := by
  have heq : D.indicator a = a := indicator_eq_self.2 (fun x hx => not_not.mp (mt (ha0 x) hx))
  rw [← heq, memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet]
  letI : IsFiniteMeasure ((volume : Measure (E n)).restrict D) := ⟨by simpa using hD.measure_lt_top⟩
  exact MemLp.of_bound ha.restrict B hab

theorem appT_test_data {K : ℕ → ℝ} {Kc : ℝ} (S : Setting n)
    (hStd : S.Std K Kc) (hC2 : S.CoeffBound2 Kc)
    {φ : E n → ℂ} (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hφY : tsupport φ ⊆ S.C.Y₀)
    {Bφ : ℝ} (hBφ : 0 ≤ Bφ)
    (hφB : ∀ x, ‖φ x‖ + ‖fderiv ℝ φ x‖ + ‖iteratedFDeriv ℝ 2 φ x‖ ≤ Bφ) :
    let G := (2 * (n : ℝ) ^ 2 + n + 1) * |Kc|
    ∃ g : E n → ℂ, Measurable g ∧ g =ᵐ[volume] S.L₁.appT φ ∧
      (∀ x ∉ tsupport φ, g x = 0) ∧ ∀ x, ‖g x‖ ≤ G * Bφ := by
  let G := (2 * (n : ℝ) ^ 2 + n + 1) * |Kc|
  have hφΩ : tsupport φ ⊆ S.C.Ω := fun x hx =>
    S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hφY hx)))
  have hTest : Cross.TestFn (S.C.Ω : Set (E n)) φ := ⟨hs, hc, hφΩ⟩
  have hgood := Cross.goodOp_appT S.adm₁ S.C.Ω.isOpen
  refine measurable_bounded_supported hc (hgood.meas φ hTest) (hgood.zero φ hTest)
    (B := G * Bφ) (by dsimp [G]; positivity) ?_
  have hle : tsupport φ ⊆ S.C.Y := hφY.trans (S.C.Y₀_sub_int.trans interior_subset)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hle hC2.1,
    ae_restrict_mem hc.measurableSet] with x hx' hx
  have hxΩ := hφΩ hx
  obtain ⟨ha, hb, _, _⟩ := S.adm₁
  have hbd := e5_appT_le S.L₁ S.C.Ω.isOpen
    (fun i k => (ha i k).of_le (by simp)) (fun i => (hb i).of_le (by simp))
    (hs.of_le (by simp)) hxΩ
    (fun i k => ⟨(hStd.coeff x hxΩ i k).1, (hStd.coeff x hxΩ i k).2.1, (hC2.2 x (hle hx) i k).2⟩)
    (fun i => ⟨(hStd.coeff x hxΩ i i).2.2.1, (hC2.2 x (hle hx) i i).1⟩) hx'.1
  refine hbd.trans ?_
  exact mul_le_mul (by dsimp [G]; gcongr; exact le_abs_self _) (hφB x) (by positivity) (by dsimp [G]; positivity)

theorem app_cut_test_data {K : ℕ → ℝ} {Kc : ℝ} (S : Setting n)
    (hStd : S.Std K Kc) (hC2 : S.CoeffBound2 Kc)
    {F : E n → ℂ} (hF : ContDiff ℝ ∞ F)
    {BF : ℝ} (hBF : 0 ≤ BF)
    (hFB : ∀ x ∈ S.C.Ω, ‖F x‖ + ‖fderiv ℝ F x‖ + ‖iteratedFDeriv ℝ 2 F x‖ ≤ BF) :
    let f := fun y => (S.C.χ y : ℂ) * F y
    let A := ((n : ℝ) ^ 2 + n + 1) * |Kc| * ((|K 0| + 2 * |K 1| + |K 2|) * BF)
    (∀ y ∉ interior S.C.Y, S.L₂.app f y = 0) ∧
    (∀ᵐ y ∂volume, ‖S.L₂.app f y‖ ≤ A) := by
  let z := fun y => (S.C.χ y : ℂ)
  let f := fun y => z y * F y
  let A := ((n : ℝ) ^ 2 + n + 1) * |Kc| * ((|K 0| + 2 * |K 1| + |K 2|) * BF)
  have hz : ContDiff ℝ ∞ z := Complex.ofRealCLM.contDiff.comp S.C.χ_smooth
  have hχ := hStd.bounded.2.2.2.2.1
  have hzbd (k : ℕ) (y : E n) : ‖iteratedFDeriv ℝ k z y‖ ≤ |K k| := by
    have hh := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := S.C.χ)
      S.C.χ_smooth.contDiffAt (x := y) (i := k) (by simp)
    exact hh.le.trans ((hχ k y).trans (le_abs_self _))
  obtain ⟨_, hfcomp, hfχ⟩ := e3_chiu S hF.continuous.continuousOn
  have hfY : tsupport f ⊆ interior S.C.Y := hfχ.trans S.C.χ_supp
  have hfΩ : tsupport f ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hfY hy))
  have hgood := Cross.goodOp_app S.adm₂ S.C.Ω.isOpen
  have htest : Cross.TestFn (S.C.Ω : Set (E n)) f := ⟨hz.mul hF, hfcomp, hfΩ⟩
  have hzero := hgood.zero f htest
  refine ⟨fun y hy => hzero y (fun h => hy (hfY h)), ?_⟩
  have hcY := (ae_restrict_iff' S.C.Y_compact.measurableSet).1 hC2.1
  filter_upwards [hcY] with y hy
  by_cases hyf : y ∈ tsupport f
  · have hyΩ := hfΩ hyf
    have hyY : y ∈ S.C.Y := interior_subset (hfY hyf)
    have h₀ : ‖z y‖ ≤ |K 0| := by simpa using hzbd 0 y
    have h₁ : ‖fderiv ℝ z y‖ ≤ |K 1| := by simpa [norm_iteratedFDeriv_one] using hzbd 1 y
    have h₂ := hzbd 2 y
    have hv : ‖f y‖ ≤ |K 0| * ‖F y‖ := by
      rw [show f y = z y * F y from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)
    have hd₁ := (e5_leib1 isOpen_univ (hz.of_le (by simp)).contDiffOn
      (hF.of_le (by simp)).contDiffOn (mem_univ y)).trans
      (add_le_add (mul_le_mul_of_nonneg_right h₀ (norm_nonneg (fderiv ℝ F y)))
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (F y))))
    have hd₂ := (e5_leib2 isOpen_univ (hz.of_le (by simp)).contDiffOn
      (hF.of_le (by simp)).contDiffOn (mem_univ y)).trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₀ (norm_nonneg (iteratedFDeriv ℝ 2 F y)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (norm_nonneg (fderiv ℝ F y)))
          (by norm_num))) (mul_le_mul_of_nonneg_right h₂ (norm_nonneg (F y))))
    have hh : ‖f y‖ + ‖fderiv ℝ f y‖ + ‖iteratedFDeriv ℝ 2 f y‖ ≤
        (|K 0| + 2 * |K 1| + |K 2|) * BF := by
      have t0 := mul_le_mul_of_nonneg_left (hFB y hyΩ) (abs_nonneg (K 0))
      have t1 := mul_le_mul_of_nonneg_left (hFB y hyΩ) (abs_nonneg (K 1))
      have t2 := mul_le_mul_of_nonneg_left (hFB y hyΩ) (abs_nonneg (K 2))
      change ‖fderiv ℝ f y‖ ≤ _ at hd₁
      change ‖iteratedFDeriv ℝ 2 f y‖ ≤ _ at hd₂
      nlinarith only [hv, hd₁, hd₂, t0, t1, t2,
        mul_nonneg (abs_nonneg (K 1)) (norm_nonneg (F y)),
        mul_nonneg (abs_nonneg (K 1)) (norm_nonneg (iteratedFDeriv ℝ 2 F y)),
        mul_nonneg (abs_nonneg (K 2)) (norm_nonneg (fderiv ℝ F y)),
        mul_nonneg (abs_nonneg (K 2)) (norm_nonneg (iteratedFDeriv ℝ 2 F y))]
    have happ := e5_app_le S.L₂ f (fun i k => (hStd.coeff y hyΩ i k).2.2.2.1)
      (fun i => (hStd.coeff y hyΩ i i).2.2.2.2.2) (hy hyY).2
    refine happ.trans ?_
    change _ ≤ ((n : ℝ) ^ 2 + n + 1) * |Kc| * ((|K 0| + 2 * |K 1| + |K 2|) * BF)
    exact mul_le_mul (by gcongr; exact le_abs_self _) hh (by positivity) (by positivity)
  · change ‖S.L₂.app f y‖ ≤ _
    rw [hzero y hyf, norm_zero]
    positivity

end LocalCalderon.Thm21.Geom.E5
