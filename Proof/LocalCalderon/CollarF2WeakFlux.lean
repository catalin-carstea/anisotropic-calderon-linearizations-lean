module
public import Proof.LocalCalderon.CollarF2WeakTest
public import Proof.LocalCalderon.CollarF2MetricFlux
import TauCeti.Analysis.Sobolev.Leibniz
import Proof.LocalCalderon.PropGermInterp
import Proof.LocalCalderon.CollarF2WeakCutoff
import Mathlib

public section
namespace LocalCalderon.Thm21.Geom.Trace
open Set Filter MeasureTheory TauCeti TopologicalSpace LocalCalderon.Thm21
open scoped Topology ContDiff ENNReal BigOperators
set_option maxSynthPendingDepth 4
variable {N : ℕ}

@[expose] noncomputable def jetGradientNorm (G : E N → E N →L[ℝ] ℂ) (x : E N) : ℝ :=
  Real.sqrt (∑ i : Fin N, ‖G x (axis i)‖ ^ 2)

@[expose] noncomputable def jetFlux (A : E N → Matrix (Fin N) (Fin N) ℝ)
    (G : E N → E N →L[ℝ] ℂ) (i : Fin N) (x : E N) : ℂ :=
  ∑ j : Fin N, A x i j • G x (axis j)

@[expose] noncomputable def jetFluxDeriv (A : E N → Matrix (Fin N) (Fin N) ℝ)
    (G : E N → E N →L[ℝ] ℂ) (D : E N → E N →L[ℝ] E N →L[ℝ] ℂ)
    (i k : Fin N) (x : E N) : ℂ :=
  ∑ j : Fin N, (A x i j • D x (axis k) (axis j) +
    d1 (fun y => A y i j) k x • G x (axis j))

@[expose] noncomputable def weakFluxPrincipal
    (A : E N → Matrix (Fin N) (Fin N) ℝ) (G : E N → E N →L[ℝ] ℂ)
    (ψ : E N → ℝ) (x : E N) : ℂ :=
  ∑ i : Fin N, jetFlux A G i x * ((ψ x : ℂ) ^ 2 * star (G x (axis i)))

@[expose] noncomputable def weakFluxCutoff
    (A : E N → Matrix (Fin N) (Fin N) ℝ) (H : E N → ℂ)
    (G : E N → E N →L[ℝ] ℂ) (ψ : E N → ℝ) (x : E N) : ℂ :=
  ∑ i : Fin N, jetFlux A G i x * (((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x))

theorem jetFlux_weak {O : Opens (E N)} {G : E N → E N →L[ℝ] ℂ}
    {D : E N → E N →L[ℝ] E N →L[ℝ] ℂ} (hD : HasWeakFDerivOn volume O G D)
    {A : E N → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (i k : Fin N) :
    HasWeakLineDerivOn volume O (jetFlux A G i) (jetFluxDeriv A G D i k) (axis k) := by
  unfold jetFlux jetFluxDeriv
  exact HasWeakLineDerivOn.sum Finset.univ fun j _ =>
    ((hD.hasWeakLineDerivOn (axis k)).clm_comp
      (ContinuousLinearMap.apply ℝ ℂ (axis j))).contDiff_smul (hA i j)

private theorem cont_memLp_top {K : Set (E N)} (hK : IsCompact K)
    {g : E N → ℝ} (hg : Continuous g) : MemLp g ∞ (volume.restrict K) := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image hg.norm.continuousOn
  exact memLp_top_of_bound hg.aestronglyMeasurable M
    ((ae_restrict_mem hK.measurableSet).mono fun p hp => hM ⟨p, hp, rfl⟩)

theorem jetFlux_memLp {K : Set (E N)} (hK : IsCompact K)
    {G : E N → E N →L[ℝ] ℂ} {D : E N → E N →L[ℝ] E N →L[ℝ] ℂ}
    (hG : MemLp G 2 (volume.restrict K)) (hD : MemLp D 2 (volume.restrict K))
    {A : E N → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    (i k : Fin N) :
    MemLp (jetFlux A G i) 2 (volume.restrict K) ∧
      MemLp (jetFluxDeriv A G D i k) 2 (volume.restrict K) := by
  have hg (j : Fin N) := hG.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℂ (axis j))
  have hd (j : Fin N) := (hD.continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ (E N →L[ℝ] ℂ) (axis k))).continuousLinearMap_comp
      (ContinuousLinearMap.apply ℝ ℂ (axis j))
  have ha (j : Fin N) := cont_memLp_top hK (hA i j).continuous
  have had (j : Fin N) := cont_memLp_top hK
    (((hA i j).continuous_fderiv (by simp)).clm_apply continuous_const :
      Continuous (fun x => d1 (fun y => A y i j) k x))
  constructor
  · unfold jetFlux
    exact memLp_finsetSum Finset.univ (fun j _ => (ha j).smul (r := 2) (hg j))
  · unfold jetFluxDeriv
    exact memLp_finsetSum Finset.univ (fun j _ => ((ha j).smul (r := 2) (hd j)).add
      ((had j).smul (r := 2) (hg j)))

/-- Pointwise flux coercivity and cutoff estimates for a supplied first jet. -/
theorem weakFlux_test_bounds (C : Collar n) {K : ℕ → ℝ} (hC : C.Bounded K)
    {A : E (n + n) → Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    {H : E (n + n) → ℂ} {G : E (n + n) → E (n + n) →L[ℝ] ℂ}
    {ψ : E (n + n) → ℝ} {x : E (n + n)}
    (hΩ : ψ x ≠ 0 → (PU.peInv x).1 ∈ C.Ω ∧ (PU.peInv x).2 ∈ C.Ω)
    (hA : ψ x ≠ 0 → A x = normalizedProductMatrix C (PU.peInv x)) (hψ : 0 ≤ ψ x) :
    let u := 1 + (n : ℝ) ^ 2 * K 0
    let lo := (K 0)⁻¹ ^ n / u
    let up := ((n + n : ℕ) : ℝ) ^ 2 * (u ^ n * K 0)
    lo * (ψ x * jetGradientNorm G x) ^ 2 ≤ (weakFluxPrincipal A G ψ x).re ∧
      ‖weakFluxCutoff A H G ψ x‖ ≤
      2 * up * ψ x * jetGradientNorm G x * ‖fderiv ℝ ψ x‖ * ‖H x‖ := by
  let h := fun y => H x + G x (y - x)
  have hh : h x = H x := by simp [h]
  have hfd : fderiv ℝ h x = G x := by
    have hd := (G x).hasFDerivAt.comp x (hasFDerivAt_id x |>.sub_const x)
    simpa [h] using hd.const_add (H x) |>.fderiv
  have hd (i : Fin (n + n)) : d1 h i x = G x (axis i) := by rw [d1, hfd]
  simpa only [coordinateGradientNorm, jetGradientNorm, hd, hh, smoothTestParts, complexFlux,
    weakFluxPrincipal, weakFluxCutoff, jetFlux, Complex.real_smul] using
    (normalizedFlux_test_bounds (H := h) C hC hΩ hA hψ)


/-- Weak divergence testing against the weighted conjugate of the kernel,
with all three terms absolutely integrable. -/
theorem weak_weighted_flux {O : Opens (E N)}
    {H : E N → ℂ} {G : E N → E N →L[ℝ] ℂ} {D : E N → E N →L[ℝ] E N →L[ℝ] ℂ}
    (hH : HasWeakFDerivOn volume O H G) (hD : HasWeakFDerivOn volume O G D)
    (hLp : ∀ K, IsCompact K → K ⊆ O →
      MemLp H 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K) ∧
        MemLp D 2 (volume.restrict K))
    {A : E N → Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j))
    {ψ : E N → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) :
    let F := fun x => (-(∑ i, jetFluxDeriv A G D i i x)) * ((ψ x : ℂ) ^ 2 * star (H x))
    Integrable F ∧ Integrable (weakFluxPrincipal A G ψ) ∧ Integrable (weakFluxCutoff A H G ψ) ∧
      (∫ x, (weakFluxPrincipal A G ψ x).re) =
        ∫ x, (F x).re - (weakFluxCutoff A H G ψ x).re := by
  let K := tsupport ψ
  have hK : IsCompact K := hψc.isCompact
  obtain ⟨hHl, hGl, hD2l⟩ := hLp K hK hψO
  let f (i : Fin N) (x : E N) := -(jetFluxDeriv A G D i i x * ((ψ x : ℂ) ^ 2 * star (H x)))
  let e (i : Fin N) (x : E N) := jetFlux A G i x * ((ψ x : ℂ) ^ 2 * star (G x (axis i)))
  let t (i : Fin N) (x : E N) := jetFlux A G i x *
    (((2 * ψ x * d1 ψ i x : ℝ) : ℂ) * star (H x))
  have hψl : MemLp (fun x => ψ x ^ 2) ∞ (volume.restrict K) :=
    cont_memLp_top hK (hψ.continuous.pow 2)
  have hDl (i : Fin N) : MemLp (fun x => 2 * ψ x * d1 ψ i x) ∞ (volume.restrict K) :=
    cont_memLp_top hK ((hψ.continuous.const_mul 2).mul
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const))
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hStarHl := hHl.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hG' (i : Fin N) := (hGl.continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ ℂ (axis i))).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hF (i : Fin N) : Integrable (f i) := by
    have hI : IntegrableOn (f i) K := by
      apply (memLp_one_iff_integrable.1 _).neg
      exact B.memLp_of_bilin 1 (jetFlux_memLp hK hGl hD2l hA i i).2 (by
        convert hψl.smul (r := 2) hStarHl using 1
        funext x
        simp [Complex.real_smul])
    apply (integrableOn_iff_integrable_of_support_subset _).1 hI
    intro x hx
    by_contra hxK
    exact hx (by simp [f, image_eq_zero_of_notMem_tsupport hxK])
  have hE (i : Fin N) : Integrable (e i) := by
    have hI : IntegrableOn (e i) K := memLp_one_iff_integrable.1
      (B.memLp_of_bilin 1 (jetFlux_memLp hK hGl hD2l hA i i).1 (by
        convert hψl.smul (r := 2) (hG' i) using 1
        funext x
        simp [Complex.real_smul]))
    apply (integrableOn_iff_integrable_of_support_subset _).1 hI
    intro x hx
    by_contra hxK
    exact hx (by simp [e, image_eq_zero_of_notMem_tsupport hxK])
  have hT (i : Fin N) : Integrable (t i) := by
    have hI : IntegrableOn (t i) K := memLp_one_iff_integrable.1
      (B.memLp_of_bilin 1 (jetFlux_memLp hK hGl hD2l hA i i).1 (by
        convert (hDl i).smul (r := 2) hStarHl using 1
        funext x
        simp [Complex.real_smul]))
    apply (integrableOn_iff_integrable_of_support_subset _).1 hI
    intro x hx
    by_contra hxK
    exact hx (by simp [t, image_eq_zero_of_notMem_tsupport hxK])
  have hpart (i : Fin N) : (∫ x, f i x) = (∫ x, e i x) + ∫ x, t i x := by
    have hQ (Q : Set (E N)) (hQc : IsCompact Q) (hQO : Q ⊆ O) :
        MemLp (jetFlux A G i) 2 (volume.restrict Q) ∧
        MemLp (jetFluxDeriv A G D i i) 2 (volume.restrict Q) ∧
        MemLp H 2 (volume.restrict Q) ∧ MemLp (fun x => G x (axis i)) 2 (volume.restrict Q) := by
      obtain ⟨hH, hG, hD⟩ := hLp Q hQc hQO
      obtain ⟨hQ, hQd⟩ := jetFlux_memLp hQc hG hD hA i i
      exact ⟨hQ, hQd, hH, hG.continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℂ (axis i))⟩
    have h := weak_weighted_test_direction (jetFlux_weak hD hA i i)
      (hH.hasWeakLineDerivOn (axis i)) hQ hψ hψc hψO
    rw [← integral_add (hE i) (hT i)]
    simpa only [f, e, t, mul_add, d1] using h
  have hFi : Integrable (fun x => ∑ i, f i x) := integrable_finsetSum _ (fun i _ => hF i)
  have hEi : Integrable (fun x => ∑ i, e i x) := integrable_finsetSum _ (fun i _ => hE i)
  have hTi : Integrable (fun x => ∑ i, t i x) := integrable_finsetSum _ (fun i _ => hT i)
  have hsum : (∫ x, ∑ i, f i x) = (∫ x, ∑ i, e i x) + ∫ x, ∑ i, t i x := by
    rw [integral_finsetSum _ (fun i _ => hF i), integral_finsetSum _ (fun i _ => hE i),
      integral_finsetSum _ (fun i _ => hT i), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hpart i)
  have hfEq : (fun x => -(∑ i, jetFluxDeriv A G D i i x) * ((ψ x : ℂ) ^ 2 * star (H x))) =
      fun x => ∑ i, f i x := by
    funext x
    simp [f, Finset.sum_mul]
  refine ⟨hfEq ▸ hFi, hEi, hTi, ?_⟩
  dsimp only
  change (∫ x, (∑ i, e i x).re) = ∫ x,
    ((-(∑ i, jetFluxDeriv A G D i i x)) * ((ψ x : ℂ) ^ 2 * star (H x))).re - (∑ i, t i x).re
  have hnEq := congrArg (fun g : E N → ℂ => fun x => (g x).re - (∑ i, t i x).re) hfEq
  rw [show (fun x => ((-(∑ i, jetFluxDeriv A G D i i x)) * ((ψ x : ℂ) ^ 2 * star (H x))).re -
      (∑ i, t i x).re) = (fun x => (∑ i, f i x).re - (∑ i, t i x).re) from hnEq]
  change (∫ x, Complex.reCLM (∑ i, e i x)) =
    ∫ x, Complex.reCLM (∑ i, f i x) - Complex.reCLM (∑ i, t i x)
  simp_rw [← map_sub]
  have hft : Integrable (fun x => (∑ i, f i x) - ∑ i, t i x) := hFi.sub hTi
  rw [Complex.reCLM.integral_comp_comm hEi, Complex.reCLM.integral_comp_comm hft]
  congr 1
  rw [integral_sub hFi hTi, hsum]
  abel

end LocalCalderon.Thm21.Geom.Trace
#print axioms LocalCalderon.Thm21.Geom.Trace.jetFlux_weak
#print axioms LocalCalderon.Thm21.Geom.Trace.jetFlux_memLp
#print axioms LocalCalderon.Thm21.Geom.Trace.weakFlux_test_bounds
#print axioms LocalCalderon.Thm21.Geom.Trace.weak_weighted_flux
