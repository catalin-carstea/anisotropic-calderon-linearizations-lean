module

public import Proof.LocalCalderon.InteriorH2Ident
public import Proof.LocalCalderon.InteriorH2Jet
import Mathlib

/-! The differentiated divergence-form equation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

theorem tsupport_subset_of_zero_off {ψ f : E n → ℂ}
    (h : ∀ x, x ∉ tsupport ψ → f x = 0) : tsupport f ⊆ tsupport ψ :=
  closure_minimal (fun x hx => by by_contra hc; exact hx (h x hc)) (isClosed_tsupport ψ)

theorem tsupport_Zt_subset {m : E n → Matrix (Fin n) (Fin n) ℝ} {ψ : E n → ℂ} :
    tsupport (Zt m ψ) ⊆ tsupport ψ := tsupport_subset_of_zero_off fun _ hx => Zt_zero_off hx

theorem tsupport_dsum_subset {c : Fin n → E n → ℂ} {ψ : E n → ℂ} :
    tsupport (fun y => ∑ i, d1 (fun z => c i z * ψ z) i y) ⊆ tsupport ψ :=
  tsupport_subset_of_zero_off fun _ hx => Finset.sum_eq_zero fun i _ => d1_prod_zero_off hx i

/-- Coefficient `G'` of the differentiated equation. -/
def G2 (zt : Fin n → E n → ℂ) (w : Fin n → E n → ℂ) (l : Fin n) (x : E n) : ℂ :=
  (∑ i, d1 (zt i) i x) * w l x - ∑ i, w i x * d1 (zt i) l x

/-- Coefficients `H'` of the differentiated equation. -/
def H2 (m : E n → Matrix (Fin n) (Fin n) ℝ) (zt : Fin n → E n → ℂ) (g : E n → ℂ)
    (w : Fin n → E n → ℂ) (l k : Fin n) (x : E n) : ℂ :=
  (if k = l then g x else 0) - w l x * zt k x +
    ∑ i, w i x * ((d1 (fun y => m y i k) l x : ℝ) : ℂ)

theorem stage2_weak {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m)
    {zt : Fin n → E n → ℂ} (hz : ∀ i, ContDiff ℝ ∞ (zt i)) {u g : E n → ℂ}
    {V : TopologicalSpace.Opens (E n)} {w : Fin n → E n → ℂ}
    (hw : TauCeti.HasWeakFDerivOn volume V u (fun x => ofCoords fun k => w k x))
    (hgl : LocallyIntegrableOn g V volume)
    (hrel : ∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      ∫ x, u x * (-(Zt m ψ x) - ∑ i, d1 (fun z => zt i z * ψ z) i x) = ∫ x, g x * ψ x)
    (l : Fin n) {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ V) :
    WeakAt m (w l) (G2 zt w l) (H2 m zt g w l) ψ := by
  have hul : LocallyIntegrableOn u V volume := (TauCeti.hasWeakFDerivOn_iff.1 hw 0).locallyIntegrableOn
  have hwl : ∀ i, LocallyIntegrableOn (w i) V volume := fun i => by
    have := (TauCeti.hasWeakFDerivOn_iff.1 hw (axis i)).locallyIntegrableOn_deriv
    simpa [ofCoords_axis] using this
  -- smooth building blocks
  have hZ : ContDiff ℝ ∞ (Zt m ψ) := contDiff_Zt hm hψ
  have hDs : ContDiff ℝ ∞ (fun y => ∑ i, d1 (fun z => zt i z * ψ z) i y) :=
    ContDiff.sum fun i _ => contDiff_d1_top ((hz i).mul hψ) i
  set Th : E n → ℂ := fun y => Zt m ψ y + ∑ i, d1 (fun z => zt i z * ψ z) i y with hTh
  have hThs : ContDiff ℝ ∞ Th := hZ.add hDs
  have hThc : HasCompactSupport Th := (hasCompactSupport_Zt hm hψc).add
    (hcs_sumC _ fun i _ => hasCompactSupport_d1 hψc.mul_left i)
  have hThV : tsupport Th ⊆ V :=
    (tsupport_add _ _).trans (union_subset tsupport_Zt_subset tsupport_dsum_subset) |>.trans hψV
  have hYs : ∀ i, ContDiff ℝ ∞ (Ycoef m l ψ i) := fun i => contDiff_Ycoef hm hψ l i
  have hYc : ∀ i, HasCompactSupport (Ycoef m l ψ i) := fun i => hasCompactSupport_Ycoef hm hψc l i
  have hYV : ∀ i, tsupport (Ycoef m l ψ i) ⊆ V := fun i => (tsupport_Ycoef l i).trans hψV
  set Zi : Fin n → E n → ℂ := fun i z => d1 (zt i) l z * ψ z with hZi
  have hZis : ∀ i, ContDiff ℝ ∞ (Zi i) := fun i => (contDiff_d1_top (hz i) l).mul hψ
  have hZic : ∀ i, HasCompactSupport (Zi i) := fun i => hψc.mul_left
  have hZiV : ∀ i, tsupport (Zi i) ⊆ V := fun i => tsupport_mul_subset_right.trans hψV
  have hψ'  : ContDiff ℝ ∞ (d1 ψ l) := contDiff_d1_top hψ l
  have hψ'c : HasCompactSupport (d1 ψ l) := hasCompactSupport_d1 hψc l
  have hψ'V : tsupport (d1 ψ l) ⊆ V := (tsupport_d1_subset l).trans hψV
  have h0 := hrel (d1 ψ l) hψ' hψ'c hψ'V
  -- pointwise rewriting of the integrand
  have hpt : ∀ x, u x * (-(Zt m (d1 ψ l) x) - ∑ i, d1 (fun z => zt i z * d1 ψ l z) i x) =
      -(u x * d1 Th l x) + ∑ i, u x * d1 (Ycoef m l ψ i) i x + ∑ i, u x * d1 (Zi i) i x := by
    intro x
    rw [identA hm hψ l x, identB hz hψ l x]
    rw [d1_add (diffAt hZ x) (diffAt hDs x), ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [hZi]
    ring
  have iU1 : Integrable (fun x => u x * d1 Th l x) volume :=
    integrable_mul_cs hul (contDiff_d1_top hThs l).continuous (hasCompactSupport_d1 hThc l)
      ((tsupport_d1_subset l).trans hThV)
  have iUY : ∀ i, Integrable (fun x => u x * d1 (Ycoef m l ψ i) i x) volume := fun i =>
    integrable_mul_cs hul (contDiff_d1_top (hYs i) i).continuous (hasCompactSupport_d1 (hYc i) i)
      ((tsupport_d1_subset i).trans (hYV i))
  have iUZ : ∀ i, Integrable (fun x => u x * d1 (Zi i) i x) volume := fun i =>
    integrable_mul_cs hul (contDiff_d1_top (hZis i) i).continuous (hasCompactSupport_d1 (hZic i) i)
      ((tsupport_d1_subset i).trans (hZiV i))
  have h1 : -(∫ x, u x * d1 Th l x) + (∑ i, ∫ x, u x * d1 (Ycoef m l ψ i) i x) +
      ∑ i, ∫ x, u x * d1 (Zi i) i x = ∫ x, g x * d1 ψ l x := by
    have iY' : Integrable (fun x => ∑ i, u x * d1 (Ycoef m l ψ i) i x) volume :=
      integrable_finsetSum _ fun i _ => iUY i
    have iZ' : Integrable (fun x => ∑ i, u x * d1 (Zi i) i x) volume :=
      integrable_finsetSum _ fun i _ => iUZ i
    have eY : ∫ x, ∑ i, u x * d1 (Ycoef m l ψ i) i x = ∑ i, ∫ x, u x * d1 (Ycoef m l ψ i) i x :=
      integral_finsetSum _ (fun i _ => iUY i)
    have eZ : ∫ x, ∑ i, u x * d1 (Zi i) i x = ∑ i, ∫ x, u x * d1 (Zi i) i x :=
      integral_finsetSum _ (fun i _ => iUZ i)
    have iA : Integrable (fun x => -(u x * d1 Th l x) + ∑ i, u x * d1 (Ycoef m l ψ i) i x) volume :=
      iU1.neg.add iY'
    have key : ∫ x, u x * (-(Zt m (d1 ψ l) x) - ∑ i, d1 (fun z => zt i z * d1 ψ l z) i x) =
        -(∫ x, u x * d1 Th l x) + (∫ x, ∑ i, u x * d1 (Ycoef m l ψ i) i x) +
          ∫ x, ∑ i, u x * d1 (Zi i) i x := by
      have iN : Integrable (fun x => -(u x * d1 Th l x)) volume := iU1.neg
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_add iA iZ',
        integral_add iN iY', integral_neg]
    rw [key, eY, eZ] at h0
    exact h0
  have h2 : ∫ x, u x * d1 Th l x = -∫ x, w l x * Th x := ibp_coord hw l hThs hThc hThV
  have h3 : ∀ i, ∫ x, u x * d1 (Ycoef m l ψ i) i x = -∫ x, w i x * Ycoef m l ψ i x := fun i =>
    ibp_coord hw i (hYs i) (hYc i) (hYV i)
  have h4 : ∀ i, ∫ x, u x * d1 (Zi i) i x = -∫ x, w i x * Zi i x := fun i =>
    ibp_coord hw i (hZis i) (hZic i) (hZiV i)
  simp only [h2, h3, h4, Finset.sum_neg_distrib, neg_neg] at h1
  -- integrability of the remaining pieces
  have iI1 : Integrable (fun x => w l x * Zt m ψ x) volume :=
    integrable_mul_cs (hwl l) hZ.continuous (hasCompactSupport_Zt hm hψc)
      (tsupport_Zt_subset.trans hψV)
  have hdz : ∀ i, Continuous (d1 (zt i) i) := fun i => (contDiff_d1_top (hz i) i).continuous
  have iJ2 : Integrable (fun x => w l x * ((∑ i, d1 (zt i) i x) * ψ x)) volume :=
    integrable_mul_cs (hwl l) ((continuous_finsetSum _ fun i _ => hdz i).mul hψ.continuous)
      hψc.mul_left (tsupport_mul_subset_right.trans hψV)
  have iJ3 : ∀ i, Integrable (fun x => w l x * (zt i x * d1 ψ i x)) volume := fun i =>
    integrable_mul_cs (hwl l) ((hz i).continuous.mul (contDiff_d1_top hψ i).continuous)
      (hasCompactSupport_d1 hψc i).mul_left
      (tsupport_mul_subset_right.trans ((tsupport_d1_subset i).trans hψV))
  have iWY : ∀ i, Integrable (fun x => w i x * Ycoef m l ψ i x) volume := fun i =>
    integrable_mul_cs (hwl i) (hYs i).continuous (hYc i) (hYV i)
  have iWZ : ∀ i, Integrable (fun x => w i x * Zi i x) volume := fun i =>
    integrable_mul_cs (hwl i) (hZis i).continuous (hZic i) (hZiV i)
  have iG : Integrable (fun x => g x * d1 ψ l x) volume :=
    integrable_mul_cs hgl hψ'.continuous hψ'c hψ'V
  -- decomposition of `∫ w l * Th`
  have eTh : ∫ x, w l x * Th x = (∫ x, w l x * Zt m ψ x) +
      (∫ x, w l x * ((∑ i, d1 (zt i) i x) * ψ x)) + ∑ i, ∫ x, w l x * (zt i x * d1 ψ i x) := by
    have iJ3s : Integrable (fun x => ∑ i, w l x * (zt i x * d1 ψ i x)) volume :=
      integrable_finsetSum _ fun i _ => iJ3 i
    have iIJ : Integrable (fun x => w l x * Zt m ψ x + w l x * ((∑ i, d1 (zt i) i x) * ψ x))
        volume := iI1.add iJ2
    have eJ3 : ∫ x, ∑ i, w l x * (zt i x * d1 ψ i x) = ∑ i, ∫ x, w l x * (zt i x * d1 ψ i x) :=
      integral_finsetSum _ (fun i _ => iJ3 i)
    rw [← eJ3, ← integral_add iI1 iJ2, ← integral_add iIJ iJ3s]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : ∑ i, d1 (fun z => zt i z * ψ z) i x =
        ∑ i, (d1 (zt i) i x * ψ x + zt i x * d1 ψ i x) :=
      Finset.sum_congr rfl fun i _ => d1_mul (diffAt (hz i) x) (diffAt hψ x) i
    simp only [hTh, this, Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, Finset.mul_sum]
    ring
  have iWZs : Integrable (fun x => ∑ i, w i x * Zi i x) volume :=
    integrable_finsetSum _ fun i _ => iWZ i
  have iWYs : Integrable (fun x => ∑ i, w i x * Ycoef m l ψ i x) volume :=
    integrable_finsetSum _ fun i _ => iWY i
  have iJ3s : Integrable (fun x => ∑ i, w l x * (zt i x * d1 ψ i x)) volume :=
    integrable_finsetSum _ fun i _ => iJ3 i
  have eWZ : ∫ x, ∑ i, w i x * Zi i x = ∑ i, ∫ x, w i x * Zi i x :=
    integral_finsetSum _ (fun i _ => iWZ i)
  have eWY : ∫ x, ∑ i, w i x * Ycoef m l ψ i x = ∑ i, ∫ x, w i x * Ycoef m l ψ i x :=
    integral_finsetSum _ (fun i _ => iWY i)
  have eJ3 : ∫ x, ∑ i, w l x * (zt i x * d1 ψ i x) = ∑ i, ∫ x, w l x * (zt i x * d1 ψ i x) :=
    integral_finsetSum _ (fun i _ => iJ3 i)
  have eG : ∫ x, G2 zt w l x * ψ x = (∫ x, w l x * ((∑ i, d1 (zt i) i x) * ψ x)) -
      ∑ i, ∫ x, w i x * Zi i x := by
    rw [← eWZ, ← integral_sub iJ2 iWZs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G2, hZi]
    have e2 : (∑ i, w i x * d1 (zt i) l x) * ψ x = ∑ i, w i x * (d1 (zt i) l x * ψ x) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [sub_mul, e2]
    ring
  have eH : ∫ x, ∑ i, H2 m zt g w l i x * d1 ψ i x = (∫ x, g x * d1 ψ l x) -
      (∫ x, ∑ i, w l x * (zt i x * d1 ψ i x)) + ∫ x, ∑ i, w i x * Ycoef m l ψ i x := by
    have iA : Integrable (fun x => g x * d1 ψ l x - ∑ i, w l x * (zt i x * d1 ψ i x)) volume :=
      iG.sub iJ3s
    rw [← integral_sub iG iJ3s, ← integral_add iA iWYs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have s1 : ∑ k, H2 m zt g w l k x * d1 ψ k x =
        (∑ k, (if k = l then g x else 0) * d1 ψ k x) - ∑ k, w l x * (zt k x * d1 ψ k x) +
          ∑ k, (∑ i, w i x * ((d1 (fun y => m y i k) l x : ℝ) : ℂ)) * d1 ψ k x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [H2]; ring
    have s2 : ∑ k, (if k = l then g x else 0) * d1 ψ k x = g x * d1 ψ l x := by
      simp [ite_mul]
    have s3 : ∑ k, (∑ i, w i x * ((d1 (fun y => m y i k) l x : ℝ) : ℂ)) * d1 ψ k x =
        ∑ i, w i x * Ycoef m l ψ i x := by
      unfold Ycoef
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    show ∑ k, H2 m zt g w l k x * d1 ψ k x = _
    rw [s1, s2, s3]
  unfold WeakAt
  have hZ' : ∫ y, w l y * ∑ i, ∑ k, d1 (fun z => (m z i k : ℂ) * d1 ψ k z) i y =
      ∫ x, w l x * Zt m ψ x := rfl
  rw [hZ', eG, eH, eJ3] 
  rw [eTh] at h1
  rw [eWY]
  linear_combination -h1

end LocalCalderon.Thm21.IH
