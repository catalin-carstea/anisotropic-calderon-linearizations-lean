module

public import Proof.LocalCalderon.GlobalG11G8Strong

@[expose] public section
noncomputable section
namespace LocalCalderon.G8
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal Matrix

variable {n : ℕ} [NeZero n]
local notation "J" => 𝓡∂ n

abbrev principal (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) :=
  Jd x • (gi x)ᵀ

def firstCoeff (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → E n → ℂ) (j : Fin n) (x : E n) : ℂ :=
  (Jd x : ℂ) * (∑ i, (gi x j i : ℂ) * (-(Complex.I * α i x))) -
    cco Jd gi α j x - ∑ i, dpart i (fun y => (principal Jd gi y i j : ℂ)) x

def zeroCoeff (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → E n → ℂ) (x : E n) : ℂ :=
  (Jd x : ℂ) * (∑ i, ∑ j, (gi x i j : ℂ) * (α i x * α j x)) -
    ∑ j, dpart j (cco Jd gi α j) x

theorem firstCoeff_continuous {O : Set (E n)} (hO : IsOpen O)
    {Jd : E n → ℝ} {gi : E n → Matrix (Fin n) (Fin n) ℝ} {α : Fin n → E n → ℂ}
    (hJd : ContDiffOn ℝ ∞ Jd (O ∩ range J))
    (hgi : ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) (O ∩ range J))
    (hα : ∀ i, ContDiffOn ℝ ∞ (α i) (O ∩ range J)) (j : Fin n) :
    ContinuousOn (firstCoeff Jd gi α j) (O ∩ range J) := by
  have hc := (contDiffOn_cco hJd hgi hα j).continuousOn
  have hp (i) : ContDiffOn ℝ ∞ (fun y => (principal Jd gi y i j : ℂ)) (O ∩ range J) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hJd.mul (hgi j i))
  have hd (i) := (contDiffOn_dpart ⟨O, hO, rfl⟩ (hp i) i).continuousOn
  have he (i) : ContinuousOn (fun y => (gi y j i : ℂ) * (-(Complex.I * α i y))) (O ∩ range J) :=
    (Complex.continuous_ofReal.comp_continuousOn (hgi j i).continuousOn).mul
      ((continuousOn_const.mul (hα i).continuousOn).neg)
  exact (((Complex.continuous_ofReal.comp_continuousOn hJd.continuousOn).mul
    (continuousOn_finsetSum _ fun i _ => he i)).sub hc).sub (continuousOn_finsetSum _ fun i _ => hd i)

theorem zeroCoeff_continuous {O : Set (E n)} (hO : IsOpen O)
    {Jd : E n → ℝ} {gi : E n → Matrix (Fin n) (Fin n) ℝ} {α : Fin n → E n → ℂ}
    (hJd : ContDiffOn ℝ ∞ Jd (O ∩ range J))
    (hgi : ∀ i j, ContDiffOn ℝ ∞ (fun y => gi y i j) (O ∩ range J))
    (hα : ∀ i, ContDiffOn ℝ ∞ (α i) (O ∩ range J)) :
    ContinuousOn (zeroCoeff Jd gi α) (O ∩ range J) := by
  have hd (j) := (contDiffOn_dpart ⟨O, hO, rfl⟩ (contDiffOn_cco hJd hgi hα j) j).continuousOn
  have he (i j) : ContinuousOn (fun y => (gi y i j : ℂ) * (α i y * α j y)) (O ∩ range J) :=
    (Complex.continuous_ofReal.comp_continuousOn (hgi i j).continuousOn).mul
      ((hα i).continuousOn.mul (hα j).continuousOn)
  exact ((Complex.continuous_ofReal.comp_continuousOn hJd.continuousOn).mul
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => he i j)).sub
      (continuousOn_finsetSum _ fun j _ => hd j)

theorem principal_rhs (Jd : E n → ℝ) (gi : E n → Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → E n → ℂ) (Q Fc U : E n → ℂ) (D : Fin n → E n → ℂ) (x : E n) :
    -forcing Jd gi α Q Fc U D x - (∑ i, ∑ j, dpart i (fun y => (principal Jd gi y i j : ℂ)) x * D j x) =
    (zeroCoeff Jd gi α x + (Jd x : ℂ) * Q x) * U x +
      (∑ j, firstCoeff Jd gi α j x * D j x) - (Jd x : ℂ) * Fc x := by
  unfold forcing zco zeroCoeff firstCoeff
  rw [Finset.sum_comm (f := fun i j => dpart i (fun y => (principal Jd gi y i j : ℂ)) x * D j x)]
  simp only [sub_mul, add_mul, mul_add, Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]
  have h₁ : (∑ i, ∑ j, (Jd x : ℂ) * ((gi x i j : ℂ) * (α i x * α j x * U x))) =
      ∑ i, ∑ j, ((Jd x : ℂ) * ((gi x i j : ℂ) * (α i x * α j x))) * U x := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ : (∑ i, ∑ j, (Jd x : ℂ) * ((gi x i j : ℂ) * -(Complex.I * α j x * D i x))) =
      ∑ i, ∑ j, ((Jd x : ℂ) * ((gi x i j : ℂ) * -(Complex.I * α j x))) * D i x := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [h₁, h₂]
  ring

end LocalCalderon.G8
