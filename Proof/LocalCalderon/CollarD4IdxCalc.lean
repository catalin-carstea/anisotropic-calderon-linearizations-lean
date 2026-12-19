module

public import Proof.LocalCalderon.CollarCurvRiem
import Mathlib

/-! # D4 index bound, step 1: calculus of `chr` along maps -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Idx
open Set Filter Topology LocalCalderon.Thm21 LocalCalderon.Thm21.Geom.D1
open scoped ContDiff
variable {n : ℕ}

theorem chr_eq_sum (G : MetricField n) (z U V : E n) :
    chr G z U V = ∑ k, ∑ i, ∑ j, (christoffel G z k i j * U i * V j) • axis k := by
  unfold chr
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]

theorem coord_hasFDerivAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : X → E n}
    {q : X} (hA : DifferentiableAt ℝ A q) (i : Fin n) :
    HasFDerivAt (fun q' => A q' i) ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).comp (fderiv ℝ A q)) q :=
  (EuclideanSpace.proj i : E n →L[ℝ] ℝ).hasFDerivAt.comp q hA.hasFDerivAt

theorem fderiv_sum_apply {X F ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → X → F} {q : X}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) q) (w : X) :
    fderiv ℝ (fun z => ∑ i ∈ s, f i z) q w = ∑ i ∈ s, fderiv ℝ (f i) q w := by
  simp [fderiv_fun_sum hf]

theorem hasFDerivAt_chr_term {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : MetricField n) {F A B : X → E n} {q : X}
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun w => christoffel G w l j k) (F q))
    (hF : DifferentiableAt ℝ F q) (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q)
    (k i j : Fin n) (w : X) :
    fderiv ℝ (fun q' => christoffel G (F q') k i j * A q' i * B q' j) q w =
      fderiv ℝ (fun z => christoffel G z k i j) (F q) (fderiv ℝ F q w) * A q i * B q j +
      christoffel G (F q) k i j * fderiv ℝ A q w i * B q j +
      christoffel G (F q) k i j * A q i * fderiv ℝ B q w j := by
  have h1 : HasFDerivAt (fun q' => christoffel G (F q') k i j)
      ((fderiv ℝ (fun z => christoffel G z k i j) (F q)).comp (fderiv ℝ F q)) q :=
    (hΓ k i j).hasFDerivAt.comp q hF.hasFDerivAt
  have hh : HasFDerivAt (fun q' => christoffel G (F q') k i j * A q' i * B q' j) _ q :=
    (h1.mul (coord_hasFDerivAt hA i)).mul (coord_hasFDerivAt hB j)
  rw [hh.fderiv]
  simp
  ring

theorem differentiableAt_chr_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : MetricField n) {F A B : X → E n} {q : X}
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun w => christoffel G w l j k) (F q))
    (hF : DifferentiableAt ℝ F q) (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q) :
    DifferentiableAt ℝ (fun q' => chr G (F q') (A q') (B q')) q := by
  simp only [chr_eq_sum]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun i _ =>
    DifferentiableAt.fun_sum fun j _ => ?_
  have h1 : DifferentiableAt ℝ (fun q' => christoffel G (F q') k i j) q :=
    (hΓ k i j).comp q hF
  exact (((h1.mul (coord_hasFDerivAt hA i).differentiableAt).mul
    (coord_hasFDerivAt hB j).differentiableAt).smul_const (axis k : E n))

theorem fderiv_chr_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : MetricField n) {F A B : X → E n} {q : X}
    (hΓ : ∀ l j k, DifferentiableAt ℝ (fun w => christoffel G w l j k) (F q))
    (hF : DifferentiableAt ℝ F q) (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q)
    (w : X) :
    fderiv ℝ (fun q' => chr G (F q') (A q') (B q')) q w =
      chr G (F q) (fderiv ℝ A q w) (B q) + chr G (F q) (A q) (fderiv ℝ B q w) +
        fderiv ℝ (fun z => chr G z (A q) (B q)) (F q) (fderiv ℝ F q w) := by
  have hterm : ∀ k i j, DifferentiableAt ℝ
      (fun q' => christoffel G (F q') k i j * A q' i * B q' j) q := by
    intro k i j
    have h1 : DifferentiableAt ℝ (fun q' => christoffel G (F q') k i j) q :=
      (hΓ k i j).comp q hF
    exact (h1.mul (coord_hasFDerivAt hA i).differentiableAt).mul
      (coord_hasFDerivAt hB j).differentiableAt
  have hz : ∀ k i j, DifferentiableAt ℝ (fun z => christoffel G z k i j * A q i * B q j) (F q) :=
    fun k i j => ((hΓ k i j).mul_const _).mul_const _
  have e1 : (fun q' => chr G (F q') (A q') (B q')) = fun q' => ∑ k, ∑ i, ∑ j,
      (christoffel G (F q') k i j * A q' i * B q' j) • (axis k : E n) := by
    funext q'; exact chr_eq_sum G _ _ _
  have e2 : (fun z => chr G z (A q) (B q)) = fun z => ∑ k, ∑ i, ∑ j,
      (christoffel G z k i j * A q i * B q j) • (axis k : E n) := by
    funext z; exact chr_eq_sum G _ _ _
  rw [e1, e2]
  rw [fderiv_sum_apply _ (fun k _ => DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum
    fun j _ => (hterm k i j).smul_const _),
    fderiv_sum_apply _ (fun k _ => DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum
    fun j _ => (hz k i j).smul_const _)]
  rw [chr_eq_sum G (F q) (fderiv ℝ A q w) (B q), chr_eq_sum G (F q) (A q) (fderiv ℝ B q w)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_sum_apply _ (fun i _ => DifferentiableAt.fun_sum fun j _ => (hterm k i j).smul_const _),
    fderiv_sum_apply _ (fun i _ => DifferentiableAt.fun_sum fun j _ => (hz k i j).smul_const _)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_sum_apply _ (fun j _ => (hterm k i j).smul_const _),
    fderiv_sum_apply _ (fun j _ => (hz k i j).smul_const _)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_smul_const (hterm k i j), fderiv_smul_const (hz k i j)]
  have h3 := hasFDerivAt_chr_term G hΓ hF hA hB k i j w
  have h4 : fderiv ℝ (fun z => christoffel G z k i j * A q i * B q j) (F q) =
      (B q j * A q i) • fderiv ℝ (fun z => christoffel G z k i j) (F q) := by
    rw [fderiv_mul_const ((hΓ k i j).mul_const _), fderiv_mul_const (hΓ k i j)]
    simp [smul_smul, mul_comm]
  have h5 : ∀ (c : ℝ) (L : E n →L[ℝ] ℝ) (w : E n), (c • L) w = c * L w := fun c L w => rfl
  simp only [ContinuousLinearMap.smulRight_apply, h3, h4, h5, ← add_smul]
  congr 1
  ring


theorem gIn_eq_sum (G : MetricField n) (z U V : E n) :
    gIn G z U V = ∑ i, ∑ j, G z i j * U i * V j := rfl

theorem differentiableAt_gIn_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : MetricField n) {F A B : X → E n} {q : X}
    (hG : ∀ a b, DifferentiableAt ℝ (fun w => G w a b) (F q))
    (hF : DifferentiableAt ℝ F q) (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q) :
    DifferentiableAt ℝ (fun q' => gIn G (F q') (A q') (B q')) q := by
  simp only [gIn_eq_sum]
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    (((hG i j).comp q hF).mul (coord_hasFDerivAt hA i).differentiableAt).mul
      (coord_hasFDerivAt hB j).differentiableAt

theorem fderiv_gIn_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (G : MetricField n) {F A B : X → E n} {q : X}
    (hG : ∀ a b, DifferentiableAt ℝ (fun w => G w a b) (F q))
    (hF : DifferentiableAt ℝ F q) (hA : DifferentiableAt ℝ A q) (hB : DifferentiableAt ℝ B q)
    (w : X) :
    fderiv ℝ (fun q' => gIn G (F q') (A q') (B q')) q w =
      fderiv ℝ (fun z => gIn G z (A q) (B q)) (F q) (fderiv ℝ F q w) +
        gIn G (F q) (fderiv ℝ A q w) (B q) + gIn G (F q) (A q) (fderiv ℝ B q w) := by
  have hterm : ∀ i j, HasFDerivAt (fun q' => G (F q') i j * A q' i * B q' j) _ q := fun i j =>
    (((hG i j).hasFDerivAt.comp q hF.hasFDerivAt).mul (coord_hasFDerivAt hA i)).mul
      (coord_hasFDerivAt hB j)
  have hz : ∀ i j, DifferentiableAt ℝ (fun z => G z i j * A q i * B q j) (F q) :=
    fun i j => ((hG i j).mul_const _).mul_const _
  have e1 : (fun q' => gIn G (F q') (A q') (B q')) =
      fun q' => ∑ i, ∑ j, G (F q') i j * A q' i * B q' j := by
    funext q'; exact gIn_eq_sum _ _ _ _
  have e2 : (fun z => gIn G z (A q) (B q)) = fun z => ∑ i, ∑ j, G z i j * A q i * B q j := by
    funext z; exact gIn_eq_sum _ _ _ _
  rw [e1, e2]
  rw [fderiv_sum_apply _ (fun i _ => DifferentiableAt.fun_sum fun j _ => (hterm i j).differentiableAt),
    fderiv_sum_apply _ (fun i _ => DifferentiableAt.fun_sum fun j _ => hz i j)]
  rw [gIn_eq_sum G (F q) (fderiv ℝ A q w) (B q), gIn_eq_sum G (F q) (A q) (fderiv ℝ B q w)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_sum_apply _ (fun j _ => (hterm i j).differentiableAt),
    fderiv_sum_apply _ (fun j _ => hz i j)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hterm i j).fderiv]
  have h4 : fderiv ℝ (fun z => G z i j * A q i * B q j) (F q) =
      (B q j * A q i) • fderiv ℝ (fun z => G z i j) (F q) := by
    rw [fderiv_mul_const ((hG i j).mul_const _), fderiv_mul_const (hG i j)]
    simp [smul_smul, mul_comm]
  have h5 : ∀ (c : ℝ) (L : E n →L[ℝ] ℝ) (w : E n), (c • L) w = c * L w := fun c L w => rfl
  simp only [coord_hasFDerivAt, h4, h5]
  simp [mul_comm, mul_left_comm]
  ring

end LocalCalderon.Thm21.Geom.Idx
