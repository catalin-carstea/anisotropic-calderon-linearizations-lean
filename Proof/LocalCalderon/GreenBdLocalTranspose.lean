module

public import Proof.LocalCalderon.GreenBdLocalCLM
import Proof.LocalCalderon.GreenJoint
import Proof.LocalCalderon.GreenB0Bound
public import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB

open Set MeasureTheory TopologicalSpace Filter
open LocalCalderon.Thm21.Cross LocalCalderon.Thm21.GK LocalCalderon.Thm21.GK0 LocalCalderon.Thm21.PU
open scoped ENNReal ContDiff InnerProductSpace ComplexConjugate

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {G : P n → ℂ}

/-- The two-sided inverse identity yields a weak equation for the bilinear
transpose of the compactly restricted Green operator. -/
theorem green_compact_transpose_solves (hL : L.Admissible U) (hG : GreenKernel L U G)
    {A : Set (E n)} (hA : IsCompact A) (hAU : A ⊆ U)
    {T : Lp ℂ 2 (volume.restrict A) →L[ℂ] Lp ℂ 2 (volume.restrict A)}
    (hT : ∀ f, (T f : E n → ℂ) =ᵐ[volume.restrict A] kernelOp U G (A.indicator (f : E n → ℂ)))
    {V : Opens (E n)} (hVA : (V : Set (E n)) ⊆ A) (f : Lp ℂ 2 (volume.restrict A)) :
    VeryWeakSol (Lt L) V (fun x => conj (T.adjoint f x)) (fun x => conj (f x)) := by
  refine ⟨fun K hKV _ => (memLp_conj (Lp.memLp (T.adjoint f))).mono_measure
    (Measure.restrict_mono (hKV.trans hVA) le_rfl), ?_⟩
  intro φ hφ hφc hts
  have htsA := hts.trans hVA
  have htsU := htsA.trans hAU
  have htest : TestFn U φ := ⟨hφ, hφc, htsU⟩
  have hApp : MemLp (L.app φ) 2 (volume.restrict A) :=
    (goodOp_app hL U.isOpen).memLp htest hA.measure_lt_top.ne
  let a := hApp.toLp (L.app φ)
  have hφM : MemLp φ 2 (volume.restrict A) :=
    (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict A
  let b := hφM.toLp φ
  have ha : (a : E n → ℂ) =ᵐ[volume.restrict A] L.app φ := hApp.coeFn_toLp
  have hb : (b : E n → ℂ) =ᵐ[volume.restrict A] φ := hφM.coeFn_toLp
  have hind0 : A.indicator (L.app φ) = L.app φ := by
    funext y
    by_cases hy : y ∈ A
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy, (app_appT_zero L (fun h => hy (htsA h))).1]
  have hind : A.indicator (a : E n → ℂ) =ᵐ[volume] L.app φ := by
    rw [← hind0]
    exact indicator_ae_congr hA.isClosed.measurableSet ha
  have hleft : T a = b := by
    apply Lp.ext
    have hh := ae_restrict_of_ae_restrict_of_subset hAU
      (hG.left_inv φ _ _ (h2Loc_smooth U hφ hφc) hφc htsU)
    filter_upwards [hT a, hh, hb] with x h1 h2 h3
    rw [h1, h3, ← h2]
    exact integral_congr_ae ((ae_restrict_of_ae hind).mono fun y hy => congrArg (G (x, y) * ·) hy)
  have hpair : inner ℂ (T.adjoint f) a = inner ℂ f b := by
    rw [ContinuousLinearMap.adjoint_inner_left, hleft]
  rw [L2.inner_def, L2.inner_def] at hpair
  have hpair' : (∫ x in A, conj (T.adjoint f x) * L.app φ x) =
      ∫ x in A, conj (f x) * φ x := by
    refine (integral_congr_ae ?_).trans (hpair.trans (integral_congr_ae ?_))
    · filter_upwards [ha] with x hx
      simp [hx, RCLike.inner_apply, mul_comm]
    · filter_upwards [hb] with x hx
      simp [hx, RCLike.inner_apply, mul_comm]
  have h1 : (∫ x, conj (T.adjoint f x) * L.app φ x) =
      ∫ x in A, conj (T.adjoint f x) * L.app φ x := by
    simpa only [Measure.restrict_univ] using
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure (E n)))
        (f := fun x => conj (T.adjoint f x) * L.app φ x) MeasurableSet.univ (subset_univ A)
        (fun x hx => by rw [(app_appT_zero L (fun h => hx.2 (htsA h))).1, mul_zero]))
  have h2 : (∫ x, conj (f x) * φ x) = ∫ x in A, conj (f x) * φ x := by
    simpa only [Measure.restrict_univ] using
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure (E n)))
        (f := fun x => conj (f x) * φ x) MeasurableSet.univ (subset_univ A)
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (htsA h)), mul_zero]))
  have hEq : ∀ x, (Lt L).appT φ x = L.app φ x :=
    Op.appT_Lt L U.isOpen hL.1 hL.2.1 hφ htsU
  change (∫ x, conj (T.adjoint f x) * (Lt L).appT φ x) = ∫ x, conj (f x) * φ x
  simpa only [hEq, h1, h2] using hpair'

end LocalCalderon.Thm21.GB
