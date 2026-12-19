module

public import Proof.LocalCalderon.GlobalT12KornSmooth
import Mathlib
import TauCeti.Analysis.Sobolev.Mollification.GraphNorm

/-! # T12: common smooth approximation in the symmetric-gradient graph norm -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The distributional coefficient `∂ᵢ uⱼ + ∂ⱼ uᵢ` is represented by `e`. -/
def SymmetricDerivative (u : E n → E n) (i j : Fin n) (e : E n → ℝ) : Prop :=
  ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x * e x) = -((∫ x, partialD i φ x * u x j) + ∫ x, partialD j φ x * u x i)

/-- One sequence approximates the displacement and all the given symmetric derivatives in
`L²`. Only the symmetric derivatives are assumed to lie in `L²` here. -/
theorem exists_smooth_symmetricDerivative_approx (s : Finset (Fin n))
    {u : E n → E n} (hu : MemLp u 2 volume)
    {e : Fin n → Fin n → E n → ℝ} (he : ∀ i ∈ s, ∀ j ∈ s, MemLp (e i j) 2 volume)
    (hSym : ∀ i ∈ s, ∀ j ∈ s, SymmetricDerivative u i j (e i j)) :
    ∃ f : ℕ → E n → E n, (∀ k, ContDiff ℝ ∞ (f k) ∧ HasCompactSupport (f k)) ∧
      Tendsto (fun k => eLpNorm (f k - u) 2 volume) atTop (𝓝 0) ∧
      ∀ i ∈ s, ∀ j ∈ s, Tendsto (fun k => eLpNorm
        (fun x => partialD i (fun y => f k y j) x + partialD j (fun y => f k y i) x - e i j x)
        2 volume) atTop (𝓝 0) := by
  obtain ⟨f, hf, hf₀, hA⟩ := hu.exists_seq_contDiff_hasCompactSupport_tendsto_graph
    (Y := ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine ⟨f, hf, hf₀, fun i hi j hj => ?_⟩
  let v : Fin 2 → Fin 1 → E n := fun l _ => if l = 0 then axis i else axis j
  let c : Fin 2 → E n →L[ℝ] ℝ := fun l => if l = 0 then EuclideanSpace.proj j else EuclideanSpace.proj i
  have hφ (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (a : Fin n) :
      Integrable (fun x => partialD a φ x • u x) :=
    (hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable_smul_left_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply (𝕜 := ℝ) (axis a))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hOp := hA (N := 2) (fun _ => 1) v c (he i hi j hj) (fun φ hφ' hφc => by
    have hip := hφ φ hφ' hφc i
    have hjp := hφ φ hφ' hφc j
    have eqi := (ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj j : E n →L[ℝ] ℝ) hip).symm
    have eqj := (ContinuousLinearMap.integral_comp_comm
      (EuclideanSpace.proj i : E n →L[ℝ] ℝ) hjp).symm
    simp only [Fin.sum_univ_two, v, c, ite_true, ite_false, h10, pow_one,
      iteratedFDeriv_one_apply, smul_eq_mul, neg_one_mul, ← neg_add]
    change (∫ x, φ x * e i j x) = -((EuclideanSpace.proj j : E n →L[ℝ] ℝ)
      (∫ x, partialD i φ x • u x) + (EuclideanSpace.proj i : E n →L[ℝ] ℝ)
      (∫ x, partialD j φ x • u x))
    rw [eqi, eqj]
    exact hSym i hi j hj φ hφ' hφc)
  refine hOp.congr fun k => congrArg (fun h : E n → ℝ => eLpNorm h 2 volume) ?_
  funext x
  have hcomp (a b : Fin n) :
      partialD a (fun y => f k y b) x = fderiv ℝ (f k) x (axis a) b := by
    have h := ((EuclideanSpace.proj b : E n →L[ℝ] ℝ).hasFDerivAt.comp x
      ((hf k).1.differentiable (by simp) x).hasFDerivAt).fderiv
    exact congrArg (fun L : E n →L[ℝ] ℝ => L (axis a)) h
  simp only [Pi.sub_apply, Fin.sum_univ_two, v, c, ite_true, h10, ite_false,
    iteratedFDeriv_one_apply, hcomp]
  rfl

end LocalCalderon.Global.T12
