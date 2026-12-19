module

public import Proof.LocalCalderon.InteriorH2Reg
import Mathlib

/-! Passing from the very weak formulation to the divergence-form identity. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem integrable_mul_L2 {u : E n → ℂ} (hu : MemLp u 2 volume) {X : E n → ℂ} (hX : Continuous X)
    (hXc : HasCompactSupport X) : Integrable (fun x => u x * X x) volume :=
  hu.integrable_mul (q := 2) (hX.memLp_of_hasCompactSupport hXc)

theorem hcs_sumC {ι : Type*} (s : Finset ι) {f : ι → E n → ℂ}
    (h : ∀ i ∈ s, HasCompactSupport (f i)) : HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (HasCompactSupport.zero : HasCompactSupport (0 : E n → ℂ))
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact this

/-- The second order test expression of the divergence-form equation. -/
def Zt (m : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℂ) (x : E n) : ℂ :=
  ∑ i, ∑ k, d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i x

theorem contDiff_Zt {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {ψ : E n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (Zt m ψ) := by
  unfold Zt
  refine ContDiff.sum fun i _ => ContDiff.sum fun k _ => contDiff_d1_top ?_ i
  exact (Complex.ofRealCLM.contDiff.comp (hm.smooth i k)).mul (contDiff_d1_top hψ k)

theorem hasCompactSupport_Zt {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {ψ : E n → ℂ}
    (hψc : HasCompactSupport ψ) : HasCompactSupport (Zt m ψ) := by
  unfold Zt
  have : ∀ i k, HasCompactSupport (d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i) := fun i k =>
    hasCompactSupport_d1 ((hasCompactSupport_d1 hψc k).mul_left) i
  exact hcs_sumC _ fun i _ => hcs_sumC _ fun k _ => this i k

theorem weakAt_of_eq {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m)
    {zt : Fin n → E n → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (zt i)) {u g : E n → ℂ} (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) {O : Set (E n)}
    (hrel : ∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ O →
      ∫ x, u x * (-(Zt m ψ x) - ∑ i, d1 (fun z => zt i z * ψ z) i x) = ∫ x, g x * ψ x)
    {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) :
    WeakAt m u (fun x => g x + (∑ i, d1 (zt i) i x) * u x) (fun i x => -(zt i x) * u x) ψ := by
  have h0 := hrel ψ hψ hψc hψO
  set A1 : E n → ℂ := fun x => (∑ i, d1 (zt i) i x) * ψ x with hA1
  set A2 : E n → ℂ := fun x => ∑ i, zt i x * d1 ψ i x with hA2
  have hdz : ∀ i, Continuous (d1 (zt i) i) := fun i => (contDiff_d1_top (hz i) i).continuous
  have cA1 : Continuous A1 :=
    (continuous_finsetSum _ fun i _ => hdz i).mul hψ.continuous
  have sA1 : HasCompactSupport A1 := hψc.mul_left
  have cA2 : Continuous A2 :=
    continuous_finsetSum _ fun i _ => (hz i).continuous.mul (contDiff_d1_top hψ i).continuous
  have sA2 : HasCompactSupport A2 := by
    refine hcs_sumC _ fun i _ => ?_
    exact (hasCompactSupport_d1 hψc i).mul_left
  have cZ := (contDiff_Zt hm hψ).continuous
  have sZ := hasCompactSupport_Zt hm hψc
  have iZ := integrable_mul_L2 hu cZ sZ
  have iA1 := integrable_mul_L2 hu cA1 sA1
  have iA2 := integrable_mul_L2 hu cA2 sA2
  have igψ := integrable_mul_L2 hg hψ.continuous hψc
  have hS : ∀ x, ∑ i, d1 (fun z => zt i z * ψ z) i x = A1 x + A2 x := by
    intro x
    simp only [hA1, hA2, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact d1_mul ((hz i).differentiable (by simp) x) ((hψ.differentiable (by simp)) x) i
  have e1 : ∫ x, u x * (-(Zt m ψ x) - ∑ i, d1 (fun z => zt i z * ψ z) i x) =
      -(∫ x, u x * Zt m ψ x) - (∫ x, u x * A1 x) - ∫ x, u x * A2 x := by
    have : (fun x => u x * (-(Zt m ψ x) - ∑ i, d1 (fun z => zt i z * ψ z) i x)) =
        fun x => -(u x * Zt m ψ x) - u x * A1 x - u x * A2 x := by
      funext x; rw [hS x]; ring
    have iN : Integrable (fun x => -(u x * Zt m ψ x)) volume := iZ.neg
    have iNA : Integrable (fun x => -(u x * Zt m ψ x) - u x * A1 x) volume := iN.sub iA1
    rw [this, integral_sub iNA iA2, integral_sub iN iA1, integral_neg]
  have e2 : ∫ x, (g x + (∑ i, d1 (zt i) i x) * u x) * ψ x = (∫ x, g x * ψ x) + ∫ x, u x * A1 x := by
    have : (fun x => (g x + (∑ i, d1 (zt i) i x) * u x) * ψ x) = fun x => g x * ψ x + u x * A1 x := by
      funext x; simp only [hA1]; ring
    rw [this, integral_add igψ iA1]
  have e3 : ∫ x, ∑ i, (-(zt i x) * u x) * d1 ψ i x = -∫ x, u x * A2 x := by
    rw [← integral_neg]
    congr 1; funext x
    simp only [hA2, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold WeakAt
  simp only [Zt] at h0 e1
  show -(∫ y, u y * Zt m ψ y) = _
  rw [e2, e3]
  rw [e1] at h0
  have : -(∫ y, u y * Zt m ψ y) = (∫ x, g x * ψ x) + (∫ x, u x * A1 x) + ∫ x, u x * A2 x := by
    unfold Zt; linear_combination h0
  rw [this]; ring

end LocalCalderon.Thm21.IH
