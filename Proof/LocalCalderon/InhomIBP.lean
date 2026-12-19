module

public import Proof.LocalCalderon.Thm21CrossFibre
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.InteriorH2Calc
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter LocalCalderon.Thm21.Cross
open scoped ContDiff ENNReal

variable {n : ℕ} {B : Set (E n)}

/-- Moving the outer derivative onto the other factor and the coefficient. -/
theorem ibp_principal_term (hB : IsOpen B) {A u v : E n → ℂ}
    (hA : ContDiffOn ℝ ∞ A B) (hu : ContDiff ℝ ∞ u) (hv : TestFn B v) (i k : Fin n) :
    (∫ x in B, u x * (-(A x * d2 v k i x))) =
      (∫ x in B, d1 v i x * (A x * d1 u k x)) +
      ∫ x in B, d1 v i x * (d1 A k x * u x) := by
  let g : E n → ℂ := fun x => A x * d1 v i x
  have hsub : tsupport (d1 v i) ⊆ B :=
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hv.2.2
  have hgc : HasCompactSupport g := (hv.2.1.fderiv_apply (𝕜 := ℝ) (axis i)).mul_left
  have hgs : tsupport g ⊆ B := tsupport_mul_subset_right.trans hsub
  have hgs' : ContDiff ℝ ∞ (d1 v i) :=
    (hv.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hg := contDiff_mul_of_tsub hB hA hgs' hsub
  have hparts := IH.ibp (hu.of_le (by simp)) (hg.of_le (by simp)) hgc k
  have hzero1 (x : E n) (hx : x ∉ B) : u x * d1 g k x = 0 := by
    rw [PU.d1_eq_zero_of_eventuallyEq (ev_zero_of_notMem (fun h => hx (hgs h))) k, mul_zero]
  have hzero2 (x : E n) (hx : x ∉ B) : d1 u k x * g x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hgs h)), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) hzero1,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) hzero2] at hparts
  have hp (x : E n) (hx : x ∈ B) :
      u x * d1 g k x = u x * (A x * d2 v k i x) + d1 v i x * (d1 A k x * u x) := by
    have hAd := (hA.contDiffAt (hB.mem_nhds hx)).differentiableAt (by simp)
    rw [IH.d1_mul hAd (hgs'.differentiable (by simp) x), PU.d2_eq]
    ring
  have hterm₁ := contDiff_mul_of_tsub hB hA
    ((hgs'.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    ((tsupport_fderiv_apply_subset ℝ (axis k)).trans hsub)
  have hterm₂ := contDiff_mul_of_tsub hB (PU.contDiffOn_d1 hB hA k) hgs' hsub
  have hi₁ : Integrable (fun x => u x * (A x * d2 v k i x)) (volume.restrict B) :=
    ((hu.continuous.mul hterm₁.continuous).integrable_of_hasCompactSupport
      ((hv.2.1.fderiv_apply (𝕜 := ℝ) (axis i)).fderiv_apply (𝕜 := ℝ)
        (axis k)).mul_left.mul_left).restrict
  have hi₂ : Integrable (fun x => d1 v i x * (d1 A k x * u x)) (volume.restrict B) := by
    have hg₂ : HasCompactSupport (fun x => d1 A k x * d1 v i x) :=
      (hv.2.1.fderiv_apply (𝕜 := ℝ) (axis i)).mul_left
    have hi : Integrable (fun x => u x * (d1 A k x * d1 v i x)) (volume.restrict B) :=
      ((hu.continuous.mul hterm₂.continuous).integrable_of_hasCompactSupport
      hg₂.mul_left).restrict (s := B)
    exact hi.congr (Eventually.of_forall fun x => by ring)
  rw [setIntegral_congr_fun hB.measurableSet hp, integral_add hi₁ hi₂] at hparts
  have hcomm : (∫ x in B, d1 u k x * g x) = ∫ x in B, d1 v i x * (A x * d1 u k x) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by simp only [g]; ring
  rw [hcomm] at hparts
  rw [show (fun x => u x * (-(A x * d2 v k i x))) =
      fun x => -(u x * (A x * d2 v k i x)) from funext fun x => mul_neg _ _,
    integral_neg]
  linear_combination -hparts

end LocalCalderon.Thm21.Inhom
