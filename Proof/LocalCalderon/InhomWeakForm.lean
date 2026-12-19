module

public import Proof.LocalCalderon.InhomForm
public import Proof.LocalCalderon.InhomIBP
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.InteriorH2Calc
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter LocalCalderon.Thm21.Cross
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate

variable {n : ℕ} {B : Set (E n)}

def divergenceLower (a : E n → Matrix (Fin n) (Fin n) ℝ) (b : E n → Fin n → ℂ)
    (x : E n) (i : Fin n) : ℂ :=
  b x i + ∑ k, d1 (fun z => (a z i k : ℂ)) k x

private theorem top_of_smoothCompact {f : E n → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f ⊤ (volume.restrict B) :=
  (hf.memLp_of_hasCompactSupport hc).restrict B

private theorem integrable_top_mul3 [IsFiniteMeasure (volume.restrict B)] {f g h : E n → ℂ}
    (hf : MemLp f ⊤ (volume.restrict B)) (hg : MemLp g ⊤ (volume.restrict B))
    (hh : MemLp h ⊤ (volume.restrict B)) :
    Integrable (fun x => f x * (g x * h x)) (volume.restrict B) :=
  (hf.mul (hg.mul hh : MemLp (fun x => g x * h x) ⊤ (volume.restrict B)) :
    MemLp (fun x => f x * (g x * h x)) ⊤ (volume.restrict B)).integrable (by simp)

theorem smooth_form_eq_app (hB : IsOpen B) (hBf : volume B ≠ ⊤)
    (a : E n → Matrix (Fin n) (Fin n) ℝ) (b : E n → Fin n → ℂ) (c : E n → ℂ)
    (ha : ∀ i k, ContDiffOn ℝ ∞ (fun x => (a x i k : ℂ)) B)
    (hAm : ∀ i k, MemLp (fun x => (a x i k : ℂ)) ⊤ (volume.restrict B))
    (hAdm : ∀ i k, MemLp (d1 (fun x => (a x i k : ℂ)) k) ⊤ (volume.restrict B))
    (hbm : ∀ i, MemLp (fun x => b x i) ⊤ (volume.restrict B))
    (hcm : MemLp c ⊤ (volume.restrict B)) {u v : E n → ℂ}
    (hu : TestFn B u) (hv : TestFn B v) :
    (∫ x in B, (∑ i, ∑ k, d1 v i x * ((a x i k : ℂ) * d1 u k x)) +
        (∑ i, d1 v i x * (divergenceLower a b x i * u x)) + v x * (c x * u x)) =
      ∫ x in B, u x * (Op.app ⟨fun x => cplx (a x), b, c⟩ v x) := by
  have := isFiniteMeasure_restrict.mpr hBf
  have hu0 : MemLp u ⊤ (volume.restrict B) := top_of_smoothCompact hu.1.continuous hu.2.1
  have hv0 : MemLp v ⊤ (volume.restrict B) := top_of_smoothCompact hv.1.continuous hv.2.1
  have hdu : ∀ k, MemLp (d1 u k) ⊤ (volume.restrict B) := fun k =>
    top_of_smoothCompact (continuous_d1 hu.1 k) (hu.2.1.fderiv_apply (𝕜 := ℝ) _)
  have hdv : ∀ i, MemLp (d1 v i) ⊤ (volume.restrict B) := fun i =>
    top_of_smoothCompact (continuous_d1 hv.1 i) (hv.2.1.fderiv_apply (𝕜 := ℝ) _)
  have hd2 : ∀ k i, MemLp (fun x => d2 v k i x) ⊤ (volume.restrict B) := fun k i =>
    top_of_smoothCompact (continuous_d2 hv.1 k i)
      ((hv.2.1.fderiv_apply (𝕜 := ℝ) (axis i)).fderiv_apply (𝕜 := ℝ) (axis k))
  let A : Fin n → Fin n → E n → ℂ := fun i k x => d1 v i x * ((a x i k : ℂ) * d1 u k x)
  let D : Fin n → Fin n → E n → ℂ := fun i k x => d1 v i x * (d1 (fun z => (a z i k : ℂ)) k x * u x)
  let J : Fin n → Fin n → E n → ℂ := fun i k x => u x * (-( (a x i k : ℂ) * d2 v k i x))
  let L : Fin n → E n → ℂ := fun i x => d1 v i x * (b x i * u x)
  let C : E n → ℂ := fun x => v x * (c x * u x)
  have hA : ∀ i k, Integrable (A i k) (volume.restrict B) := fun i k =>
    integrable_top_mul3 (hdv i) (hAm i k) (hdu k)
  have hD : ∀ i k, Integrable (D i k) (volume.restrict B) := fun i k =>
    integrable_top_mul3 (hdv i) (hAdm i k) hu0
  have hJ : ∀ i k, Integrable (J i k) (volume.restrict B) := by
    intro i k
    exact (integrable_top_mul3 hu0 (hAm i k) (hd2 k i)).neg.congr
      (Eventually.of_forall fun x => (mul_neg _ _).symm)
  have hL : ∀ i, Integrable (L i) (volume.restrict B) := fun i =>
    integrable_top_mul3 (hdv i) (hbm i) hu0
  have hC : Integrable C (volume.restrict B) := integrable_top_mul3 hv0 hcm hu0
  have hLeft : ∀ x,
      (∑ i, ∑ k, A i k x) + (∑ i, d1 v i x * (divergenceLower a b x i * u x)) + C x =
      (∑ i, ∑ k, (A i k x + D i k x)) + (∑ i, L i x) + C x := by
    intro x
    simp only [divergenceLower, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib,
      A, D, L]
    abel
  have hRight : ∀ x, u x * (Op.app ⟨fun x => cplx (a x), b, c⟩ v x) =
      (∑ i, ∑ k, J i k x) + (∑ i, L i x) + C x := by
    intro x
    rw [PU.Op.app_eq_d _ ((hv.1.of_le (by simp)).contDiffAt)]
    simp only [cplx, Matrix.map_apply, mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib, mul_neg,
      J, L, C]
    rw [show (∑ i, ∑ k, -(u x * ((a x i k : ℂ) * d2 v i k x))) =
        ∑ i, ∑ k, -(u x * ((a x i k : ℂ) * d2 v k i x)) from
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
        rw [PU.d2_symm ((hv.1.of_le (by simp)).contDiffAt) i k]]
    have hb' : (∑ i, u x * (b x i * d1 v i x)) = ∑ i, d1 v i x * (b x i * u x) :=
      Finset.sum_congr rfl fun i _ => by ring
    change (∑ i, ∑ k, -(u x * ((a x i k : ℂ) * d2 v k i x))) +
      (∑ i, u x * (b x i * d1 v i x)) + u x * (c x * v x) = _
    rw [hb']
    ring
  rw [integral_congr_ae (Eventually.of_forall hRight)]
  refine (integral_congr_ae (Eventually.of_forall hLeft)).trans ?_
  have hsum {F G : Fin n → Fin n → E n → ℂ}
      (hF : ∀ i k, Integrable (F i k) (volume.restrict B))
      (hG : ∀ i k, Integrable (G i k) (volume.restrict B))
      (he : ∀ i k, (∫ x in B, F i k x) = ∫ x in B, G i k x) :
      (∫ x in B, (∑ i, ∑ k, F i k x) + (∑ i, L i x) + C x) =
        ∫ x in B, (∑ i, ∑ k, G i k x) + (∑ i, L i x) + C x := by
    have hFi := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun k _ => hF i k
    have hGi := integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun k _ => hG i k
    have hLi := integrable_finsetSum Finset.univ fun i _ => hL i
    rw [show (∫ x in B, (∑ i, ∑ k, F i k x) + (∑ i, L i x) + C x) =
        _ from (by simpa only [Pi.add_apply] using (integral_add (hFi.add hLi) hC)),
      show (∫ x in B, (∑ i, ∑ k, G i k x) + (∑ i, L i x) + C x) =
        _ from (by simpa only [Pi.add_apply] using (integral_add (hGi.add hLi) hC)),
      integral_add hFi hLi, integral_add hGi hLi,
      integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun k _ => hF i k),
      integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun k _ => hG i k)]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by
      rw [integral_finsetSum Finset.univ (fun k _ => hF i k), integral_finsetSum Finset.univ (fun k _ => hG i k)]
      exact Finset.sum_congr rfl fun k _ => he i k
  apply hsum (fun i k => (hA i k).add (hD i k)) hJ
  intro i k
  change (∫ x in B, A i k x + D i k x) = ∫ x in B, J i k x
  rw [integral_add (hA i k) (hD i k)]
  exact (ibp_principal_term hB (ha i k) hu.1 hv i k).symm

end LocalCalderon.Thm21.Inhom
