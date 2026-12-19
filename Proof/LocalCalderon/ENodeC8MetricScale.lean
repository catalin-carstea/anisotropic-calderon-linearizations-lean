module

public import Proof.LocalCalderon.ENodeC8StrictParam
public import Proof.LocalCalderon.GreenBdAffine
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology Matrix
open scoped ContDiff
open LocalCalderon.Thm21

variable {n : ℕ}

/-- Rescale a metric around a moving centre, keeping its matrix at the scale zero.
For positive scales this is the pullback metric divided by the square of the scale. -/
def metricAtScale (g : E n → Matrix (Fin n) (Fin n) ℝ) (p : E n × ℝ) (z : E n) :
    Matrix (Fin n) (Fin n) ℝ := g (GB.affine p.1 p.2 z)

theorem d1_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {a z : E n} {r : ℝ}
    (hf : DifferentiableAt ℝ f (GB.affine a r z)) (i : Fin n) :
    d1 (f ∘ GB.affine a r) i z = r • d1 f i (GB.affine a r z) := by
  have hA : HasFDerivAt (GB.affine a r)
      (r • ContinuousLinearMap.id ℝ (E n)) z := by
    unfold GB.affine
    exact ((hasFDerivAt_id z).const_smul r).add_const a
  unfold d1
  rw [(hf.hasFDerivAt.comp z hA).fderiv]
  simp

theorem metricAtScale_Γ {g : E n → Matrix (Fin n) (Fin n) ℝ} {U : Set (E n)}
    (hU : IsOpen U) (hg : SmoothElliptic U g) (p : E n × ℝ) (z : E n)
    (hz : GB.affine p.1 p.2 z ∈ U) (k i j : Fin n) :
    christoffel (metricAtScale g p) z k i j = p.2 * christoffel g (GB.affine p.1 p.2 z) k i j := by
  have h (a b l : Fin n) :
      d1 (fun z => g (GB.affine p.1 p.2 z) a b) l z =
        p.2 * d1 (fun x => g x a b) l (GB.affine p.1 p.2 z) :=
    d1_affine ((hg.1 a b).differentiableOn (by simp) |>.differentiableAt (hU.mem_nhds hz)) l
  unfold christoffel
  simp only [metricAtScale, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  ring

theorem metricAtScale_continuous (g : E n → Matrix (Fin n) (Fin n) ℝ)
    {U : Set (E n)} (hU : IsOpen U) (hg : SmoothElliptic U g) (h0 : (0 : E n) ∈ U)
    (z : E n) (i j k : Fin n) :
    ContinuousAt (fun p : (E n × ℝ) × E n => metricAtScale g p.1 p.2 i j) ((0, 0), z) ∧
    ContinuousAt (fun p : (E n × ℝ) × E n => christoffel (metricAtScale g p.1) p.2 k i j)
      ((0, 0), z) := by
  let a : (E n × ℝ) × E n → E n := fun p => GB.affine p.1.1 p.1.2 p.2
  have ha : Continuous a := by unfold a GB.affine; fun_prop
  have ha0 : a ((0,0), z) = 0 := by simp [a, GB.affine]
  have h₁ (i j : Fin n) : ContinuousAt (fun x => g x i j) 0 :=
    (hg.1 i j).continuousOn.continuousAt (hU.mem_nhds h0)
  have hd (i j k : Fin n) : ContinuousAt (d1 (fun x => g x i j) k) 0 := by
    have hj : ContDiffOn ℝ ∞ (fderiv ℝ (fun x => g x i j)) U :=
      (hg.1 i j).fderiv_of_isOpen hU (by simp)
    exact (hj.clm_apply (contDiffOn_const (c := axis k))).continuousOn.continuousAt (hU.mem_nhds h0)
  have hinv (k l : Fin n) : ContinuousAt (fun x => (g x)⁻¹ k l) 0 :=
    PG.continuousAt_inv_matrix (hg.2 0 h0) h₁ k l
  have hΓ : ContinuousAt (fun x => christoffel g x k i j) 0 := by
    unfold christoffel
    apply ContinuousAt.const_mul
    apply sum_continuousAt
    intro m
    exact (hinv k m).mul (((hd j m i).add (hd i m j)).sub (hd i j m))
  have hu₀ : a ((0,0), z) ∈ U := by rw [ha0]; exact h0
  have hA {f : E n → ℝ} (hf : ContinuousAt f 0) :
      ContinuousAt (fun p => f (a p)) ((0,0), z) :=
    hf.comp_of_eq ha.continuousAt ha0
  refine ⟨hA (h₁ i j), ?_⟩
  have hgerm : (fun p : (E n × ℝ) × E n => christoffel (metricAtScale g p.1) p.2 k i j) =ᶠ[𝓝 ((0,0), z)]
      (fun p => p.1.2 * christoffel g (a p) k i j) :=
    (ha.continuousAt.eventually (hU.mem_nhds hu₀)).mono fun p hp => metricAtScale_Γ hU hg p.1 p.2 hp k i j
  exact (continuous_snd.comp continuous_fst).continuousAt.mul (hA hΓ) |>.congr hgerm.symm

end LocalCalderon.Thm21.Geom.C8
