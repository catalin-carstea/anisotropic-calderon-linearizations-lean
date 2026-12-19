module

public import Proof.LocalCalderon.GlobalPatchG3Gram
public import Proof.LocalCalderon.GlobalPatchG3Test
public import Proof.LocalCalderon.Magnetic
public import Proof.LocalCalderon.GlobalPatchMetric
import Mathlib

/-! # G3: the weak Green integrand read in a patch -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section Green

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [MeasurableSpace M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)
local notation "Ie" => 𝓘(ℝ, E n)
local notation "Cc" => 𝓘(ℝ, ℂ)

/-- The differential of a scalar function, as a form. -/
def GP.dForm (v : M → ℂ) : Form n M := fun x => mfderiv J Cc v x

/-- The integrand of `greenPair` for a test function `v`. -/
def GP.greenIntegrand (g : Metric n M) (A : Form n M) (q u : M → ℂ) (Du : Form n M)
    (v : M → ℂ) (x : M) : ℂ :=
  (∑ i : Fin n, ∑ j : Fin n, (((gram g x)⁻¹ i j : ℝ) : ℂ) *
    (Du x (basisAt x i) + Complex.I * A x (basisAt x i) * u x) *
    ((show ℂ from mfderiv J Cc v x (basisAt x j)) - Complex.I * A x (basisAt x j) * v x))
    + q x * u x * v x

theorem GP.greenPair_eq (g : Metric n M) (μ : Measure M) (A : Form n M) (q u : M → ℂ)
    (Du : Form n M) (v : M → ℂ) :
    greenPair g μ A q u Du v = ∫ x, GP.greenIntegrand g A q u Du v x ∂μ := rfl

theorem GP.greenIntegrand_patch (g : Metric n M) (c : CoordPatch n M) (A : Form n M)
    (q u : M → ℂ) (Du : Form n M) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (c.U : Set (E n))) {y : E n}
    (hy : y ∈ (c.U : Set (E n))) :
    (Thm21.Jg (pullMetric g c.φ) y : ℂ) * GP.greenIntegrand g A q u Du (GP.testFn c ψ) (c.φ y) =
      (∑ j : Fin n, ∑ k : Fin n, ((Thm21.Dg (pullMetric g c.φ) y j k : ℝ) : ℂ) *
        (Du (c.φ y) (mfderiv Ie J c.φ y (axis j)) +
          Complex.I * pullForm A c.φ y j * u (c.φ y)) *
        (fderiv ℝ ψ y (axis k) - Complex.I * pullForm A c.φ y k * ψ y)) +
      (Thm21.Jg (pullMetric g c.φ) y : ℂ) * q (c.φ y) * u (c.φ y) * ψ y := by
  have hc1 := GP.contraction_patch g c
    (fun x => Du x + (Complex.I * u x) • A x)
    (fun x => GP.dForm (GP.testFn c ψ) x - (Complex.I * GP.testFn c ψ x) • A x) hy
  unfold GP.greenIntegrand
  have e1 : ∀ i, Du (c.φ y) (basisAt (c.φ y) i) + Complex.I * A (c.φ y) (basisAt (c.φ y) i) * u (c.φ y) =
      (Du (c.φ y) + (Complex.I * u (c.φ y)) • A (c.φ y)) (basisAt (c.φ y) i) := fun i => by
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have e2 : ∀ j, ((show ℂ from mfderiv J Cc (GP.testFn c ψ) (c.φ y) (basisAt (c.φ y) j)) -
      Complex.I * A (c.φ y) (basisAt (c.φ y) j) * GP.testFn c ψ (c.φ y)) =
      ((GP.dForm (GP.testFn c ψ) (c.φ y) -
        (Complex.I * GP.testFn c ψ (c.φ y)) • A (c.φ y) : T (c.φ y) →L[ℝ] ℂ)) (basisAt (c.φ y) j) := fun j => by
    show _ = (GP.dForm (GP.testFn c ψ) (c.φ y) (basisAt (c.φ y) j) : ℂ) -
      ((Complex.I * GP.testFn c ψ (c.φ y)) • A (c.φ y)) (basisAt (c.φ y) j)
    simp only [smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_comm (A _ _), ← mul_assoc]
    rfl
  simp only [e1, e2]
  rw [hc1]
  have hα : ∀ k, (Du (c.φ y) + (Complex.I * u (c.φ y)) • A (c.φ y)) (mfderiv Ie J c.φ y (axis k)) =
      Du (c.φ y) (mfderiv Ie J c.φ y (axis k)) + Complex.I * pullForm A c.φ y k * u (c.φ y) :=
    fun k => by
      simp only [add_apply, smul_apply, smul_eq_mul, pullForm]; ring
  have hβ : ∀ l, ((GP.dForm (GP.testFn c ψ) (c.φ y) -
      (Complex.I * ψ y) • A (c.φ y) : T (c.φ y) →L[ℝ] ℂ))
        (mfderiv Ie J c.φ y (axis l)) =
      fderiv ℝ ψ y (axis l) - Complex.I * pullForm A c.φ y l * ψ y := fun l => by
    have := GP.mfderiv_testFn c hψ hc hs hy l
    show (GP.dForm (GP.testFn c ψ) (c.φ y) (mfderiv Ie J c.φ y (axis l)) : ℂ) -
      ((Complex.I * ψ y) • A (c.φ y)) (mfderiv Ie J c.φ y (axis l)) = _
    simp only [smul_apply, smul_eq_mul, pullForm]
    have h2 : (GP.dForm (GP.testFn c ψ) (c.φ y) (mfderiv Ie J c.φ y (axis l)) : ℂ) =
      fderiv ℝ ψ y (axis l) := this
    rw [h2]; ring
  simp only [hα, hβ, GP.testFn_apply c ψ hy]
  rw [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Thm21.Dg, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  · ring

end Green

end LocalCalderon.Global
