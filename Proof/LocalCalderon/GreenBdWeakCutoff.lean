module

public import Proof.LocalCalderon.GreenBdCutoff
public import Proof.LocalCalderon.Thm21CrossOps
import Proof.LocalCalderon.InteriorH2Ibp
import Proof.LocalCalderon.Thm21CrossFibre
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open MeasureTheory Filter TopologicalSpace Set TauCeti
open LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.Cross
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- Transfer an inhomogeneous weak equation through a compact cutoff. The
first-order terms of the transpose commutator are moved onto the weak solution
by integration by parts. -/
theorem weak_cutoff_transfer {L : Op n} {Ω V : Opens (E n)} (hV : V ≤ Ω)
    (hL : L.Admissible Ω) {u f : E n → ℂ} (hu : VeryWeakSol L V u f)
    (hf : L2Loc V f) {Du : E n → E n →L[ℝ] ℂ} (hDu : HasWeakFDerivOn volume V u Du)
    {χ c : E n → ℂ} {b : Fin n → E n → ℂ}
    (hχ : TestFn V χ) (hc : TestFn V c) (hb : ∀ i, TestFn V (b i))
    (hcomm : ∀ φ, TestFn Ω φ → ∀ x,
      L.appT (fun z => χ z * φ z) x =
        χ x * L.appT φ x + (∑ i, b i x * d1 φ i x) + c x * φ x) :
    VeryWeakSol L Ω (fun x => χ x * u x) (fun x =>
      χ x * f x + (∑ i, (d1 (b i) i x * u x + b i x * Du x (axis i))) - c x * u x) := by
  have hloc := l2Loc_locallyIntegrableOn V.isOpen hu.1
  have hχ2 : MemLp (fun x => χ x * u x) 2 volume := by
    let S := tsupport χ
    have huv := hu.1 S hχ.2.2 hχ.2.1
    rw [← memLp_indicator_iff_restrict (isClosed_tsupport χ).measurableSet.nullMeasurableSet] at huv
    have hh : MemLp χ ⊤ volume := hχ.1.continuous.memLp_of_hasCompactSupport hχ.2.1
    refine (hh.mul huv).ae_eq (.of_forall fun y => ?_)
    change χ y * S.indicator u y = χ y * u y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  refine ⟨fun K _ _ => hχ2.restrict K, ?_⟩
  intro φ hφ hφc hs
  let ψ := fun z => χ z * φ z
  have hψ : TestFn V ψ :=
    ⟨hχ.1.mul hφ, hχ.2.1.mul_right, tsupport_mul_subset_left.trans hχ.2.2⟩
  have hφ' : TestFn Ω φ := ⟨hφ, hφc, hs⟩
  let Z := fun x => χ x * u x * L.appT φ x
  let J := fun i x => u x * (b i x * d1 φ i x)
  let A := fun i x => u x * (d1 (b i) i x * φ x)
  let D := fun i x => Du x (axis i) * (b i x * φ x)
  let P := fun x => u x * (c x * φ x)
  have hZ : Integrable Z := by
    let S := tsupport χ
    have hSm : IsFiniteMeasure ((volume : Measure (E n)).restrict S) :=
      isFiniteMeasure_restrict.mpr hχ.2.1.measure_lt_top.ne
    have hgood := goodOp_appT hL Ω.isOpen
    apply (integrableOn_iff_integrable_of_support_subset (s := S) _).1
    · exact integrable_mul_bdd (hχ2.restrict S) (hgood.meas φ hφ').restrict
        (ae_restrict_of_ae (hgood.bdd φ hφ').choose_spec)
    · intro x hx
      exact subset_tsupport χ (fun he => hx (by dsimp [Z]; rw [he, zero_mul, zero_mul]))
  have hJ i : Integrable (J i) := by
    apply IH.integrable_mul_cs hloc ((hb i).1.mul (IH.contDiff_d1_top hφ i)).continuous (hb i).2.1.mul_right
    exact tsupport_mul_subset_left.trans (hb i).2.2
  have hA i : Integrable (A i) := by
    apply IH.integrable_mul_cs hloc ((IH.contDiff_d1_top (hb i).1 i).mul hφ).continuous
      (((hb i).2.1.fderiv_apply (𝕜 := ℝ) _).mul_right)
    exact tsupport_mul_subset_left.trans ((IH.tsupport_d1_subset i).trans (hb i).2.2)
  have hD i : Integrable (D i) := by
    apply IH.integrable_mul_cs (hDu.hasWeakLineDerivOn (axis i)).locallyIntegrableOn_deriv
      ((hb i).1.mul hφ).continuous (hb i).2.1.mul_right
    exact tsupport_mul_subset_left.trans (hb i).2.2
  have hP : Integrable P :=
    IH.integrable_mul_cs hloc (hc.1.mul hφ).continuous hc.2.1.mul_right (tsupport_mul_subset_left.trans hc.2.2)
  have hibp i : (∫ x, J i x) = -(∫ x, D i x) - ∫ x, A i x := by
    have hi := IH.ibp_weak (hDu.hasWeakLineDerivOn (axis i)) ((hb i).1.mul hφ)
      (hb i).2.1.mul_right (tsupport_mul_subset_left.trans (hb i).2.2)
    have hpoint : (fun x => u x * fderiv ℝ (fun z => b i z * φ z) x (axis i)) =
        fun x => A i x + J i x := by
      funext x
      change u x * d1 (fun z => b i z * φ z) i x = _
      rw [IH.d1_mul ((hb i).1.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
      dsimp [A, J]
      ring
    rw [hpoint, integral_add (hA i) (hJ i)] at hi
    change (∫ x, A i x) + (∫ x, J i x) = -(∫ x, D i x) at hi
    linear_combination hi
  have hmain := hu.2 ψ hψ.1 hψ.2.1 hψ.2.2
  have hleft : (fun x => u x * L.appT ψ x) = fun x => Z x + (∑ i, J i x) + P x := by
    funext x
    rw [hcomm φ hφ' x, mul_add, mul_add, Finset.mul_sum]
    dsimp [Z, J, P]
    congr 2
    ring
  rw [hleft] at hmain
  have hJs : Integrable (fun x => ∑ i, J i x) :=
    integrable_finsetSum Finset.univ (fun i _ => hJ i)
  have hjadd := integral_add (hZ.add hJs) hP
  have hjadd' := integral_add hZ hJs
  simp only [Pi.add_apply] at hjadd hjadd'
  rw [hjadd, hjadd', integral_finsetSum Finset.univ (fun i _ => hJ i)] at hmain
  have hrhs : (fun x =>
      (χ x * f x + (∑ i, (d1 (b i) i x * u x + b i x * Du x (axis i))) - c x * u x) * φ x) =
      fun x => f x * ψ x + (∑ i, (A i x + D i x)) - P x := by
    funext x
    dsimp [ψ, A, D, P]
    rw [sub_mul, add_mul, Finset.sum_mul]
    congr 1
    · congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  change (∫ x, Z x) = ∫ x,
    (χ x * f x + (∑ i, (d1 (b i) i x * u x + b i x * Du x (axis i))) - c x * u x) * φ x
  rw [hrhs]
  have hfψ : Integrable (fun x => f x * ψ x) :=
    IH.integrable_mul_cs (l2Loc_locallyIntegrableOn V.isOpen hf) hψ.1.continuous hψ.2.1 hψ.2.2
  have hAD : Integrable (fun x => ∑ i, (A i x + D i x)) :=
    integrable_finsetSum Finset.univ (fun i _ => (hA i).add (hD i))
  have hrw := integral_sub (hfψ.add hAD) hP
  have hrw' := integral_add hfψ hAD
  simp only [Pi.sub_apply, Pi.add_apply] at hrw hrw'
  have hfs := integral_finsetSum Finset.univ (fun i _ => (hA i).add (hD i))
  simp only [Pi.add_apply] at hfs
  rw [hrw, hrw', hfs]
  have hsum : (∑ i, ∫ x, A i x + D i x) = -(∑ i, ∫ x, J i x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (hA i) (hD i), hibp i]
    ring
  rw [hsum, ← hmain]
  ring

end LocalCalderon.Thm21.GB
