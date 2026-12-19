module
public import Proof.LocalCalderon.Thm21Defs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Proof.LocalCalderon.CollarF2WeakProduct
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TauCeti TopologicalSpace LocalCalderon.Thm21
open scoped ContDiff ENNReal Topology

/-- Integration by parts with a weak test and its derivative supported in a
compact subset of the open set. Both pairs of weak jets are locally L². -/
theorem weak_directional_ibp {N : ℕ} {O : Opens (E N)} {v : E N}
    {f f' g g' : E N → ℂ}
    (hf : HasWeakLineDerivOn volume O f f' v) (hg : HasWeakLineDerivOn volume O g g' v)
    (hlp : ∀ Q, IsCompact Q → Q ⊆ O →
      MemLp f 2 (volume.restrict Q) ∧ MemLp f' 2 (volume.restrict Q) ∧
      MemLp g 2 (volume.restrict Q) ∧ MemLp g' 2 (volume.restrict Q))
    {K : Set (E N)} (hK : IsCompact K) (hKO : K ⊆ O)
    (hg0 : ∀ x ∉ K, g x = 0) (hg'0 : ∀ x ∉ K, g' x = 0) :
    (∫ x, f' x * g x) = -(∫ x, f x * g' x) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hprod := weak_bilinear_pairing B hf hg
    (fun Q hQ hQO => (hlp Q hQ hQO).1) (fun Q hQ hQO => (hlp Q hQ hQO).2.1)
    (fun Q hQ hQO => (hlp Q hQ hQO).2.2.1) (fun Q hQ hQO => (hlp Q hQ hQO).2.2.2)
  have hprod' : HasWeakLineDerivOn volume O (fun x => f x * g x)
      (fun x => f' x * g x + f x * g' x) v := hprod
  obtain ⟨η, hη, -, hηK, hηc, hηO⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one O.isOpen hKO
  have htest := hprod'.integral_fderiv_smul_eq_neg_integral_smul
    (hη.of_le (by norm_num)) hηc hηO
  have hηD : ∀ x, fderiv ℝ η x v • (f x * g x) = 0 := by
    intro x
    by_cases hx : x ∈ K
    · have heq : η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := hηK x hx
      simp [heq.fderiv_eq]
    · simp [hg0 x hx]
  have hηJ : ∀ x, η x • (f' x * g x + f x * g' x) = f' x * g x + f x * g' x := by
    intro x
    by_cases hx : x ∈ K
    · have heq : η =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := hηK x hx
      rw [heq.eq_of_nhds, one_smul]
    · simp [hg0 x hx, hg'0 x hx]
  simp only [hηD, hηJ, integral_zero] at htest
  obtain ⟨hi, hi', hj, hj'⟩ := hlp K hK hKO
  have hInt₁ : Integrable (fun x => f' x * g x) := by
    have hi₁ : IntegrableOn (fun x => f' x * g x) K :=
      memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hi' hj)
    exact (integrableOn_iff_integrable_of_support_subset
      (fun x hx => by by_contra h; exact hx (by simp [hg0 x h]))).1 hi₁
  have hInt₂ : Integrable (fun x => f x * g' x) := by
    have hi₂ : IntegrableOn (fun x => f x * g' x) K :=
      memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hi hj')
    exact (integrableOn_iff_integrable_of_support_subset
      (fun x hx => by by_contra h; exact hx (by simp [hg'0 x h]))).1 hi₂
  rw [integral_add hInt₁ hInt₂] at htest
  exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp htest.symm)


private theorem memLp_top_of_continuousOn_compact {N : ℕ} {K : Set (E N)}
    (hK : IsCompact K) {f : E N → ℝ} (hf : ContinuousOn f K) :
    MemLp f ∞ (volume.restrict K) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.norm
  exact memLp_top_of_bound (hf.aestronglyMeasurable hK.measurableSet) M
    ((ae_restrict_mem hK.measurableSet).mono fun p hp => hM ⟨p, hp, rfl⟩)

private theorem weak_weighted_test_jet {N : ℕ} {O : Opens (E N)} {v : E N}
    {H G : E N → ℂ} (hH : HasWeakLineDerivOn volume O H G v)
    {ψ : E N → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    HasWeakLineDerivOn volume O (fun x => (ψ x : ℂ) ^ 2 * star (H x))
      (fun x => (ψ x : ℂ) ^ 2 * star (G x) +
        ((2 * ψ x * fderiv ℝ ψ x v : ℝ) : ℂ) * star (H x)) v := by
  have hstar := hH.clm_comp Complex.conjCLE.toContinuousLinearMap
  have hprod := hstar.contDiff_smul (hψ.pow 2)
  convert hprod using 2
  · rename_i x
    simp [Complex.real_smul, Complex.ofReal_pow]
  · rename_i x
    have hD := ((hψ.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv
    simp [Complex.real_smul, Complex.ofReal_pow, hD]

/-- The weak flux component may be tested against the compact weighted
conjugate of the kernel. Both flux and kernel pairs use local L² jets. -/
theorem weak_weighted_test_direction {N : ℕ} {O : Opens (E N)} {v : E N}
    {Q Qd H G : E N → ℂ} (hQ : HasWeakLineDerivOn volume O Q Qd v)
    (hH : HasWeakLineDerivOn volume O H G v)
    (hLp : ∀ K, IsCompact K → K ⊆ O →
      MemLp Q 2 (volume.restrict K) ∧ MemLp Qd 2 (volume.restrict K) ∧
      MemLp H 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K))
    {ψ : E N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) :
    (∫ x, -(Qd x * ((ψ x : ℂ) ^ 2 * star (H x)))) =
      ∫ x, Q x * ((ψ x : ℂ) ^ 2 * star (G x) +
        ((2 * ψ x * fderiv ℝ ψ x v : ℝ) : ℂ) * star (H x)) := by
  have hweak := weak_weighted_test_jet hH hψ
  have hDψ := (hψ.continuous_fderiv (by simp)).clm_apply (show Continuous (fun _ : E N => v) from continuous_const)
  have hlocal (K : Set (E N)) (hK : IsCompact K) (hKO : K ⊆ O) :
      MemLp Q 2 (volume.restrict K) ∧ MemLp Qd 2 (volume.restrict K) ∧
        MemLp (fun x => (ψ x : ℂ) ^ 2 * star (H x)) 2 (volume.restrict K) ∧
        MemLp (fun x => (ψ x : ℂ) ^ 2 * star (G x) +
          ((2 * ψ x * fderiv ℝ ψ x v : ℝ) : ℂ) * star (H x)) 2 (volume.restrict K) := by
    obtain ⟨hQl, hQdl, hHl, hGl⟩ := hLp K hK hKO
    have hHl' := hHl.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
    have hGl' := hGl.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
    have hψl := memLp_top_of_continuousOn_compact hK (hψ.continuous.pow 2).continuousOn
    have hDψl := memLp_top_of_continuousOn_compact hK
      ((hψ.continuous.const_mul 2).mul hDψ).continuousOn
    refine ⟨hQl, hQdl, ?_, ?_⟩
    · convert hψl.smul (r := 2) hHl' using 1
      funext x
      simp [Complex.real_smul]
    · convert (hψl.smul (r := 2) hGl').add (hDψl.smul (r := 2) hHl') using 1
      funext x
      simp [Complex.real_smul]
  have hibp := weak_directional_ibp hQ hweak hlocal hψc.isCompact hψO
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  rw [integral_neg, hibp, neg_neg]

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.weak_directional_ibp
#print axioms LocalCalderon.Thm21.Geom.Trace.weak_weighted_test_direction
