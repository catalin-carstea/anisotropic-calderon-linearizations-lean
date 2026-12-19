module

public import Proof.LocalCalderon.GlobalT13Piola
public import Proof.LocalCalderon.TransportGhost
import Proof.LocalCalderon.WeakGreenHalf
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! # T13: normal differentiation of the zero extension -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology Distributions

variable {n : ℕ} [NeZero n]
local notation "En" => LocalCalderon.E n
local notation "J" => 𝓡∂ n

omit [NeZero n] in
private theorem integral_test_diag {Ω : Opens En} (φ : 𝓓(Ω, ℝ))
    {u d : Fin n → En → ℝ} {s : Finset (Fin n)}
    (h : ∀ i ∈ s, HasWeakLineDerivOn volume Ω (u i) (d i) (axis i)) :
    (∫ x, ∑ i ∈ s, fderiv ℝ (φ : En → ℝ) x (axis i) * u i x) =
      -(∫ x, φ x * ∑ i ∈ s, d i x) := by
  have hI (i : Fin n) (hi : i ∈ s) : Integrable (fun x => fderiv ℝ (φ : En → ℝ) x (axis i) * u i x) :=
    (h i hi).integrable_fderiv_smul (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
  have hI' (i : Fin n) (hi : i ∈ s) : Integrable (fun x => φ x * d i x) :=
    (h i hi).integrable_smul φ.contDiff.continuous φ.hasCompactSupport φ.tsupport_subset
  rw [integral_finsetSum s hI]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum s hI', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simpa only [smul_eq_mul, ((φ.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv] using
    (h i hi).integral_lineDeriv_smul_eq_neg_integral_smul φ

/-- Test divergence is the sum of the coordinate weak derivatives on the diagonal. -/
theorem divTest_of_diag {Ω : Opens En} {u d : Fin n → En → ℝ}
    (h : ∀ i, HasWeakLineDerivOn volume Ω (u i) (d i) (axis i)) :
    DivTest Ω (fun x => WithLp.toLp 2 (fun i => u i x)) (fun x => ∑ i, d i x) := by
  intro φ
  calc
    _ = ∫ x, ∑ i, fderiv ℝ (φ : En → ℝ) x (axis i) * u i x := by
      exact integral_congr_ae (.of_forall fun x => by
        simpa only [mul_comm] using clm_exp (fderiv ℝ (φ : En → ℝ) x) (WithLp.toLp 2 (fun i => u i x)))
    _ = _ := integral_test_diag φ (fun i _ => h i)

/-- If all tangential diagonal derivatives of a vector field exist, a weak divergence
determines the remaining weak normal derivative. -/
theorem weakNormal_of_divTest {Ω : Opens En} {u d : Fin n → En → ℝ} {g : En → ℝ}
    (hu₀ : LocallyIntegrableOn (u 0) Ω volume) (hg : LocallyIntegrableOn g Ω volume)
    (h : ∀ i ≠ 0, HasWeakLineDerivOn volume Ω (u i) (d i) (axis i))
    (hdiv : DivTest Ω (fun x => WithLp.toLp 2 (fun i => u i x)) g) :
    HasWeakLineDerivOn volume Ω (u 0) (fun x => g x - ∑ i ∈ Finset.univ.erase 0, d i x)
      (axis 0) := by
  classical
  let s : Finset (Fin n) := Finset.univ.erase 0
  have hD : LocallyIntegrableOn (fun x => ∑ i ∈ s, d i x) Ω volume :=
    locallyIntegrableOn_finsetSum s (fun i hi => (h i (Finset.ne_of_mem_erase hi)).locallyIntegrableOn_deriv)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hu₀, hg.sub hD, fun φ => ?_⟩
  let f := fun x => fderiv ℝ (φ : En → ℝ) x (axis (0 : Fin n)) * u 0 x
  let f' := fun x => ∑ i ∈ s, fderiv ℝ (φ : En → ℝ) x (axis i) * u i x
  have hL : Integrable f := hu₀.integrable_smul_left_of_hasCompactSupport
    ((((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn)
    (φ.hasCompactSupport.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans φ.tsupport_subset)
  have hL' : Integrable f' := integrable_finsetSum _ fun i hi =>
    (h i (Finset.ne_of_mem_erase hi)).integrable_fderiv_smul
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
  have hR := φ.integrable_smul hg
  have hR' := φ.integrable_smul hD
  have he : (∫ x, f x + f' x) = -(∫ x, φ x * g x) := by
    refine (integral_congr_ae (.of_forall fun x => ?_)).trans (hdiv φ)
    have hx := clm_exp (fderiv ℝ (φ : En → ℝ) x) (WithLp.toLp 2 (fun i => u i x))
    change _ = _ at hx
    have hs : (∑ i ∈ s, fderiv ℝ (φ : En → ℝ) x (axis i) * u i x) +
        fderiv ℝ (φ : En → ℝ) x (axis (0 : Fin n)) * u 0 x =
        ∑ i, fderiv ℝ (φ : En → ℝ) x (axis i) * u i x :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    calc
      f x + f' x = ∑ i, fderiv ℝ (φ : En → ℝ) x (axis i) * u i x :=
        (add_comm _ _).trans hs
      _ = _ := by simpa only [mul_comm] using hx.symm
  rw [integral_add hL hL'] at he
  have he' := integral_test_diag φ (s := s) (fun i hi => h i (Finset.ne_of_mem_erase hi))
  change (∫ x, f' x) = _ at he'
  rw [he'] at he
  simp only [smul_eq_mul, ((φ.contDiff.differentiable (by simp)) _).lineDeriv_eq_fderiv, mul_sub]
  rw [integral_sub (by exact hR) (by exact hR')]
  linarith

/-- The normal trace condition in the enlarged chart makes the zero extension satisfy the
divergence equation across its face. -/
theorem divTest_zeroExtended {O : Set En} (hO : IsOpen O)
    {u : Fin n → En → ℝ} {d : Fin n → Fin n → En → ℝ}
    (hu : ∀ a, LocalL2 (O ∩ range J) (u a)) (hd : ∀ i a, WeakPartial (O ∩ range J) i (u a) (d i a))
    (h0 : ByParts (O ∩ range J) 0 (u 0) (d 0 0)) :
    DivTest (ghostOpen hO)
      (fun x => WithLp.toLp 2 (fun i => (O ∩ range J).indicator (u i) x))
      (fun x => ∑ i, (O ∩ range J).indicator (d i i) x) := by
  refine divTest_of_diag fun i => hasWeakLineDerivOn_ghost hO (hu i) (hd i i).1 ?_
  by_cases hi : i = 0
  · subst i
    exact h0
  · exact byParts_tangential ⟨O, hO, rfl⟩ hi (hu i) (hd i i).1 (hd i i).2


omit [NeZero n] in
/-- Replace a field in the divergence identity by an almost-everywhere equal representative. -/
theorem DivTest.congr_ae {Ω : Opens En} {u v : En → En} {g : En → ℝ}
    (h : DivTest Ω u g) (huv : u =ᵐ[volume.restrict (Ω : Set En)] v) :
    DivTest Ω v g := by
  intro φ
  refine (integral_congr_ae ?_).trans (h φ)
  filter_upwards [ae_imp_of_ae_restrict huv] with x hx
  by_cases hm : x ∈ (Ω : Set En)
  · rw [hx hm]
  · rw [fderiv_of_notMem_tsupport ℝ (fun hs => hm (φ.tsupport_subset hs)), _root_.zero_apply, _root_.zero_apply]

/-- The weak derivative across the face equals the interior derivative extended by zero.
Use weak uniqueness on each open side and nullity of the face. -/
theorem weakDerivative_ghost_identify {O : Set En} (hO : IsOpen O) {u d Q : En → ℝ} (i : Fin n)
    (hd : WeakPartial (O ∩ range J) i u d)
    (h : HasWeakLineDerivOn volume ⟨O, hO⟩ ((O ∩ range J).indicator u) Q (axis i)) :
    HasWeakLineDerivOn volume ⟨O, hO⟩ ((O ∩ range J).indicator u) ((O ∩ range J).indicator d) (axis i) := by
  let P := interior (O ∩ range J)
  let N := O ∩ {y : En | y 0 < 0}
  have hP := isOpen_interior (s := O ∩ range J)
  have hN := hO.inter isOpen_lt_zero
  have hz (y : En) (hy : y ∈ N) : y ∉ O ∩ range J :=
    fun he => (not_le.mpr hy.2) (mem_range_iff.mp he.2)
  have hpos := (h.mono (interior_subset.trans inter_subset_left :
    P ⊆ O)).ae_eq (hd.2.congr_ae (by
      filter_upwards [ae_restrict_mem hP.measurableSet] with y hy
      exact (indicator_of_mem (interior_subset hy) u).symm))
  have hneg := (h.mono (inter_subset_left : N ⊆ O)).ae_eq
    ((hasWeakLineDerivOn_zero (μ := (volume : Measure En)) (Ω := ⟨N, hN⟩)
      (F := ℝ) (v := axis i)).congr_ae (by
      filter_upwards [ae_restrict_mem hN.measurableSet] with y hy
      exact (indicator_of_notMem (hz y hy) u).symm))
  have hface : ∀ᵐ y ∂(volume : Measure En), y 0 ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp volume_face_eq_zero
  refine h.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem hO.measurableSet, ae_restrict_of_ae hface,
    ae_restrict_of_ae ((ae_restrict_iff' hP.measurableSet).1 hpos),
    ae_restrict_of_ae ((ae_restrict_iff' hN.measurableSet).1 hneg)] with y hy hy0 hp hn
  by_cases h0 : 0 < y 0
  · have hyP : y ∈ P := by rw [show P = _ from interior_inter_range hO]; exact ⟨hy, h0⟩
    rw [hp hyP, indicator_of_mem (interior_subset hyP)]
  · have hyN : y ∈ N := ⟨hy, lt_of_le_of_ne (le_of_not_gt h0) hy0⟩
    rw [hn hyN, indicator_of_notMem (hz y hyN), Pi.zero_apply]



/-- Recover the normal derivative of the original zero extension from its weighted divergence.
All other diagonal derivatives extend across the face by tangential integration by parts. -/
theorem weakNormalGhost_of_weightedDiv {O : Set En} (hO : IsOpen O)
    {u : Fin n → En → ℝ} {d : Fin n → Fin n → En → ℝ}
    (hu : ∀ a, LocalL2 (O ∩ range J) (u a)) (hd : ∀ i a, WeakPartial (O ∩ range J) i (u a) (d i a))
    {weight rhs : En → ℝ} (hweight : ContDiffOn ℝ ∞ weight O)
    (hpos : ∀ x ∈ O, weight x ≠ 0) (hrhs : LocallyIntegrableOn rhs O volume)
    (hdiv : DivTest ⟨O, hO⟩ (fun x =>
      weight x • (WithLp.toLp 2 (fun i => (O ∩ range J).indicator (u i) x) : En)) rhs) :
    HasWeakLineDerivOn volume ⟨O, hO⟩ ((O ∩ range J).indicator (u 0))
      ((O ∩ range J).indicator (d 0 0)) (axis 0) := by
  let B := O ∩ range J
  let U : Opens En := ⟨O, hO⟩
  let Z := fun i => B.indicator (u i)
  let DZ := fun i => B.indicator (d i i)
  have hOU : U ≤ ghostOpen hO := fun x hx => Or.inl hx
  have hZ : LocallyIntegrableOn (Z 0) O volume := (locallyIntegrableOn_ghost hO (hu 0)).mono_set hOU
  have hTZ (i : Fin n) (hi : i ≠ 0) :
      HasWeakLineDerivOn volume U (Z i) (DZ i) (axis i) :=
    (hasWeakLineDerivOn_ghost hO (hu i) (hd i i).1
      (byParts_tangential ⟨O, hO, rfl⟩ hi (hu i) (hd i i).1 (hd i i).2)).mono hOU
  have hweight' (i : Fin n) (hi : i ≠ 0) := (hTZ i hi).contDiffOn_smul hweight
  have hwt : DivTest U (fun x => WithLp.toLp 2 (fun i => weight x * Z i x)) rhs := by
    refine hdiv.congr_ae (.of_forall fun x => ?_)
    apply WithLp.ofLp_injective
    rfl
  have hW := weakNormal_of_divTest
    (hZ.continuousOn_smul_of_isOpen hO hweight.continuousOn) hrhs
    (fun i hi => hweight' i hi) hwt
  have hWinv := hW.contDiffOn_smul (hweight.inv hpos)
  refine weakDerivative_ghost_identify hO 0 (hd 0 0) (hWinv.congr_ae ?_)
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  change (weight x)⁻¹ * (weight x * Z 0 x) = Z 0 x
  rw [← mul_assoc, inv_mul_cancel₀ (hpos x hx), one_mul]


end LocalCalderon.Global.Cap
