module

public import Proof.LocalCalderon.InteriorH2Comm
public import Proof.LocalCalderon.InteriorH2Bridge
import Mathlib

/-! Calculus identities for the differentiated equation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem diffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}
    (hf : ContDiff ℝ ∞ f) (x : E n) : DifferentiableAt ℝ f x :=
  (hf.differentiable (by simp)) x

/-- The derivative of the coefficient part. -/
def Ycoef (m : E n → Matrix (Fin n) (Fin n) ℝ) (l : Fin n) (ψ : E n → ℂ) (i : Fin n) (z : E n) : ℂ :=
  ∑ k, ((d1 (fun y => m y i k) l z : ℝ) : ℂ) * d1 ψ k z

theorem contDiff_Ycoef {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {ψ : E n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (l i : Fin n) : ContDiff ℝ ∞ (Ycoef m l ψ i) := by
  unfold Ycoef
  refine ContDiff.sum fun k _ => ?_
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_d1_top (hm.smooth i k) l)).mul
    (contDiff_d1_top hψ k)

theorem hasCompactSupport_Ycoef {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {ψ : E n → ℂ}
    (hψc : HasCompactSupport ψ) (l i : Fin n) : HasCompactSupport (Ycoef m l ψ i) := by
  unfold Ycoef
  exact hcs_sumC _ fun k _ => (hasCompactSupport_d1 hψc k).mul_left

theorem tsupport_Ycoef {m : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℂ} (l i : Fin n) :
    tsupport (Ycoef m l ψ i) ⊆ tsupport ψ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport ψ)
  by_contra h
  have hψ : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 h
  apply hx
  unfold Ycoef
  refine Finset.sum_eq_zero fun k _ => ?_
  have h2 : d1 ψ k x = 0 := d1_eq_zero_of_ev hψ k
  simp [h2]

theorem identA {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {ψ : E n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (l : Fin n) (x : E n) :
    Zt m (d1 ψ l) x = d1 (Zt m ψ) l x - ∑ i, d1 (Ycoef m l ψ i) i x := by
  have hP : ∀ i k, ContDiff ℝ ∞ (fun z => (m z i k : ℂ) * d1 ψ k z) := fun i k =>
    (Complex.ofRealCLM.contDiff.comp (hm.smooth i k)).mul (contDiff_d1_top hψ k)
  have hdP : ∀ i k, ContDiff ℝ ∞ (d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i) := fun i k =>
    contDiff_d1_top (hP i k) i
  have e1 : d1 (Zt m ψ) l x = ∑ i, ∑ k, d1 (d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i) l x := by
    unfold Zt
    rw [d1_sum _ (fun i _ => diffAt (ContDiff.sum fun k _ => hdP i k) x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [d1_sum _ (fun k _ => diffAt (hdP i k) x)]
  have e2 : ∀ i k, d1 (d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i) l x =
      d1 (fun z => ((d1 (fun y => m y i k) l z : ℝ) : ℂ) * d1 ψ k z) i x +
        d1 (fun z => (m z i k : ℂ) * d1 (d1 ψ l) k z) i x := by
    intro i k
    rw [d1_comm (hP i k) i l x]
    have hpt : d1 (fun z => (m z i k : ℂ) * d1 ψ k z) l =
        fun z => ((d1 (fun y => m y i k) l z : ℝ) : ℂ) * d1 ψ k z +
          (m z i k : ℂ) * d1 (d1 ψ l) k z := by
      funext z
      rw [d1_real_mul (diffAt (hm.smooth i k) z) (diffAt (contDiff_d1_top hψ k) z),
        d1_comm hψ k l z]
    rw [hpt, d1_add]
    · exact diffAt ((Complex.ofRealCLM.contDiff.comp (contDiff_d1_top (hm.smooth i k) l)).mul
        (contDiff_d1_top hψ k)) x
    · exact diffAt ((Complex.ofRealCLM.contDiff.comp (hm.smooth i k)).mul
        (contDiff_d1_top (contDiff_d1_top hψ l) k)) x
  rw [e1]
  simp only [e2, Finset.sum_add_distrib]
  have e3 : ∑ i, d1 (Ycoef m l ψ i) i x = ∑ i, ∑ k,
      d1 (fun z => ((d1 (fun y => m y i k) l z : ℝ) : ℂ) * d1 ψ k z) i x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Ycoef
    refine d1_sum Finset.univ (f := fun k z => ((d1 (fun y => m y i k) l z : ℝ) : ℂ) * d1 ψ k z)
      (fun k _ => ?_) i
    exact diffAt ((Complex.ofRealCLM.contDiff.comp
      (contDiff_d1_top (hm.smooth i k) l)).mul (contDiff_d1_top hψ k)) x
  rw [e3]
  unfold Zt
  ring

theorem identB {zt : Fin n → E n → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (zt i)) {ψ : E n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (l : Fin n) (x : E n) :
    ∑ i, d1 (fun z => zt i z * d1 ψ l z) i x =
      d1 (fun y => ∑ i, d1 (fun z => zt i z * ψ z) i y) l x -
        ∑ i, d1 (fun z => d1 (zt i) l z * ψ z) i x := by
  have hP : ∀ i, ContDiff ℝ ∞ (fun z => zt i z * ψ z) := fun i => (hz i).mul hψ
  have hdP : ∀ i, ContDiff ℝ ∞ (d1 (fun z => zt i z * ψ z) i) := fun i => contDiff_d1_top (hP i) i
  rw [d1_sum _ (fun i _ => diffAt (hdP i) x)]
  have e : ∀ i, d1 (d1 (fun z => zt i z * ψ z) i) l x =
      d1 (fun z => d1 (zt i) l z * ψ z) i x + d1 (fun z => zt i z * d1 ψ l z) i x := by
    intro i
    rw [d1_comm (hP i) i l x]
    have hpt : d1 (fun z => zt i z * ψ z) l =
        fun z => d1 (zt i) l z * ψ z + zt i z * d1 ψ l z := by
      funext z
      exact d1_mul (diffAt (hz i) z) (diffAt hψ z) l
    rw [hpt, d1_add]
    · exact diffAt ((contDiff_d1_top (hz i) l).mul hψ) x
    · exact diffAt ((hz i).mul (contDiff_d1_top hψ l)) x
  simp only [e, Finset.sum_add_distrib]
  ring

end LocalCalderon.Thm21.IH
