module

public import Proof.LocalCalderon.GlobalG11Converse
import Proof.LocalCalderon.GlobalPatchG3Ibp
import Proof.LocalCalderon.GreenB0Setup

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

theorem local_integrable_mul_of_top {U : Opens (E n)} {u a : E n → ℂ}
    (hu : L2Loc (U : Set (E n)) u) (ha : LInfLoc (U : Set (E n)) a) :
    LocallyIntegrableOn (fun x => a x * u x) (U : Set (E n)) volume := by
  rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
  intro K hK hKc
  haveI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  exact ((hu K hK hKc).integrable one_le_two |>.mul_of_top_left (ha K hK hKc)).congr
    (Eventually.of_forall fun _ => mul_comm _ _)

theorem ibp_jet_appT {U : Opens (E n)} {L : Thm21.Op n} (hL : L.Admissible U)
    {u ψ : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hH : H2Loc U u Du D2u) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ (U : Set (E n))) :
    ∫ x, u x * L.appT ψ x = ∫ x, L.jet u Du D2u x * ψ x := by
  let T := tsupport ψ
  let a := fun i k => (U : Set (E n)).indicator (fun x => L.a x i k * ψ x)
  let b := fun i => (U : Set (E n)).indicator (fun x => L.b x i * ψ x)
  have ha : ∀ i k, ContDiff ℝ ∞ (a i k) ∧ HasCompactSupport (a i k) ∧ tsupport (a i k) ⊆ T :=
    fun i k => GP.contDiff_indicator U.isOpen hψc hs ((hL.1 i k).mul hψ.contDiffOn)
      fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have hb : ∀ i, ContDiff ℝ ∞ (b i) ∧ HasCompactSupport (b i) ∧ tsupport (b i) ⊆ T :=
    fun i => GP.contDiff_indicator U.isOpen hψc hs ((hL.2.1 i).mul hψ.contDiffOn)
      fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have haz : ∀ i k x, a i k x = L.a x i k * ψ x := by
    intro i k x
    by_cases hx : x ∈ (U : Set (E n))
    · simp [a, hx]
    · simp [a, hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  have hbz : ∀ i x, b i x = L.b x i * ψ x := by
    intro i x
    by_cases hx : x ∈ (U : Set (E n))
    · simp [b, hx]
    · simp [b, hx, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  have haeq : ∀ i k, a i k = fun x => L.a x i k * ψ x := fun i k => funext (haz i k)
  have hbeq : ∀ i, b i = fun x => L.b x i * ψ x := fun i => funext (hbz i)
  have h1 (i : Fin n) := hH.1.2.2.hasWeakLineDerivOn (axis i)
  have h2 (i k : Fin n) := (hH.2.2.hasWeakLineDerivOn (axis i)).clm_comp
    (ContinuousLinearMap.apply ℝ ℂ (axis k))
  have hda (i k j : Fin n) : ContDiff ℝ ∞ (fun x => Thm21.d1 (a i k) j x) ∧
      HasCompactSupport (fun x => Thm21.d1 (a i k) j x) ∧
      tsupport (fun x => Thm21.d1 (a i k) j x) ⊆ T :=
    ⟨((ha i k).1.fderiv_right (by simp)).clm_apply contDiff_const,
      (ha i k).2.1.fderiv_apply ℝ (axis j),
      (tsupport_fderiv_apply_subset ℝ (axis j)).trans (ha i k).2.2⟩
  have hdda (i k : Fin n) : ContDiff ℝ ∞ (fun x => Thm21.d2 (a i k) i k x) ∧
      HasCompactSupport (fun x => Thm21.d2 (a i k) i k x) ∧
      tsupport (fun x => Thm21.d2 (a i k) i k x) ⊆ T :=
    ⟨((hda i k k).1.fderiv_right (by simp)).clm_apply contDiff_const,
      (hda i k k).2.1.fderiv_apply ℝ (axis i),
      (tsupport_fderiv_apply_subset ℝ (axis i)).trans (hda i k k).2.2⟩
  have hdb (i : Fin n) : ContDiff ℝ ∞ (fun x => Thm21.d1 (b i) i x) ∧
      HasCompactSupport (fun x => Thm21.d1 (b i) i x) ∧
      tsupport (fun x => Thm21.d1 (b i) i x) ⊆ T :=
    ⟨((hb i).1.fderiv_right (by simp)).clm_apply contDiff_const,
      (hb i).2.1.fderiv_apply ℝ (axis i),
      (tsupport_fderiv_apply_subset ℝ (axis i)).trans (hb i).2.2⟩
  have haI (i k : Fin n) :
      ∫ x, Thm21.d2 (a i k) i k x * u x = ∫ x, a i k x * D2u x (axis i) (axis k) := by
    have hswap : ∀ x, Thm21.d2 (a i k) i k x = Thm21.d2 (a i k) k i x := by
      intro x
      have hd : ContDiff ℝ 1 (fderiv ℝ (a i k)) := (ha i k).1.fderiv_right (by simp)
      have hda' := hd.differentiable one_ne_zero x
      simp only [Thm21.d2]
      rw [fderiv_clm_apply hda' (differentiableAt_const (axis k)),
        fderiv_clm_apply hda' (differentiableAt_const (axis i))]
      have hz (v : E n) : fderiv ℝ (fun _ : E n => v) x = 0 := congrFun (fderiv_const (𝕜 := ℝ) (E := E n) v) x
      simp only [add_apply, ContinuousLinearMap.comp_apply, hz, zero_apply, map_zero, zero_add]
      change (fderiv ℝ (fderiv ℝ (a i k)) x (axis i)) (axis k) =
        (fderiv ℝ (fderiv ℝ (a i k)) x (axis k)) (axis i)
      exact ((ha i k).1.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)) (axis i) (axis k)
    simp_rw [hswap]
    change ∫ x, fderiv ℝ (fun y => Thm21.d1 (a i k) i y) x (axis k) * u x = _
    rw [GP.weak_ibp_complex (h1 k) (hda i k i).1 (hda i k i).2.1 ((hda i k i).2.2.trans hs)]
    have eq := GP.weak_ibp_complex (h2 i k) (ha i k).1 (ha i k).2.1 ((ha i k).2.2.trans hs)
    exact congrArg Neg.neg eq |>.trans (neg_neg _)
  have hbI (i : Fin n) :
      ∫ x, Thm21.d1 (b i) i x * u x = -∫ x, b i x * Du x (axis i) :=
    GP.weak_ibp_complex (h1 i) (hb i).1 (hb i).2.1 ((hb i).2.2.trans hs)
  have hIa (i k : Fin n) : Integrable (fun x => Thm21.d2 (a i k) i k x * u x) :=
    GP.integrable_mul_cts (h1 0).locallyIntegrableOn (hdda i k).1.continuous
      (hdda i k).2.1 ((hdda i k).2.2.trans hs)
  have hIb (i : Fin n) : Integrable (fun x => Thm21.d1 (b i) i x * u x) :=
    GP.integrable_mul_cts (h1 0).locallyIntegrableOn (hdb i).1.continuous (hdb i).2.1
      ((hdb i).2.2.trans hs)
  have hJa (i k : Fin n) : Integrable (fun x => a i k x * D2u x (axis i) (axis k)) :=
    GP.integrable_mul_cts (h2 i k).locallyIntegrableOn_deriv (ha i k).1.continuous
      (ha i k).2.1 ((ha i k).2.2.trans hs)
  have hJb (i : Fin n) : Integrable (fun x => b i x * Du x (axis i)) :=
    GP.integrable_mul_cts (h1 i).locallyIntegrableOn_deriv (hb i).1.continuous
      (hb i).2.1 ((hb i).2.2.trans hs)
  have hP : Integrable (fun x => ψ x * (L.c x * u x)) :=
    GP.integrable_mul_cts (local_integrable_mul_of_top hH.1.1 hL.2.2.1)
      hψ.continuous hψc hs
  have hLeft : ∀ x, u x * L.appT ψ x =
      -(∑ i, ∑ k, Thm21.d2 (a i k) i k x * u x) - (∑ i, Thm21.d1 (b i) i x * u x) +
        ψ x * (L.c x * u x) := by
    intro x
    simp only [Thm21.Op.appT, haeq, hbeq, ← Finset.sum_mul]
    ring
  have hRight : ∀ x, L.jet u Du D2u x * ψ x =
      -(∑ i, ∑ k, a i k x * D2u x (axis i) (axis k)) +
        (∑ i, b i x * Du x (axis i)) + ψ x * (L.c x * u x) := by
    intro x
    simp only [Thm21.Op.jet, haz, hbz]
    rw [add_mul, add_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  simp_rw [hLeft, hRight]
  have i1 := integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ => hIa i k
  have i2 := integrable_finsetSum Finset.univ fun i _ => hIb i
  have j1 := integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun k _ => hJa i k
  have j2 := integrable_finsetSum Finset.univ fun i _ => hJb i
  have ni1 : Integrable (fun x => -(∑ i, ∑ k, Thm21.d2 (a i k) i k x * u x)) := i1.neg
  have nj1 : Integrable (fun x => -(∑ i, ∑ k, a i k x * D2u x (axis i) (axis k))) := j1.neg
  have i12 : Integrable (fun x => -(∑ i, ∑ k, Thm21.d2 (a i k) i k x * u x) -
      ∑ i, Thm21.d1 (b i) i x * u x) := ni1.sub i2
  have j12 : Integrable (fun x => -(∑ i, ∑ k, a i k x * D2u x (axis i) (axis k)) +
      ∑ i, b i x * Du x (axis i)) := nj1.add j2
  rw [integral_add i12 hP, integral_sub ni1 i2, integral_add j12 hP, integral_add nj1 j2,
    integral_neg, integral_neg]
  rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun k _ => hIa i k),
    integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum Finset.univ fun k _ => hJa i k),
    integral_finsetSum Finset.univ (fun i _ => hIb i), integral_finsetSum Finset.univ (fun i _ => hJb i)]
  simp_rw [integral_finsetSum Finset.univ (fun k _ => hIa _ k), integral_finsetSum Finset.univ (fun k _ => hJa _ k),
    haI, hbI, Finset.sum_neg_distrib, sub_neg_eq_add]

end LocalCalderon.Global.G11
