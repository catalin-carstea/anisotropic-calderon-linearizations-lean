module

public import Proof.LocalCalderon.CollarBGUPathJets
public import TauCeti.Analysis.ODE.InitialCondition
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open Filter Set
open scoped ContDiff Topology NNReal
variable {X Y : Type}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem norm_positive_linear_jet_le (a : X →L[ℝ] Y) (j : ℕ) (hj : 0 < j) (x : X) :
    ‖iteratedFDeriv ℝ j a x‖ ≤ ‖a‖ := by
  rcases Nat.eq_or_lt_of_le hj with h | h
  · subst j
    rw [norm_iteratedFDeriv_one, a.fderiv]
  · obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' h
    rw [hl, a.iteratedFDeriv_add_two, norm_zero]
    exact norm_nonneg _

/-- All positive derivatives of the time-one flow are bounded by the
corresponding field bounds, when the derivative of the field along the
trajectory is bounded by one half. -/
theorem exists_uniform_time_one_jet_bounds [CompleteSpace X] (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (F : X → X) (hF : ContDiff ℝ ∞ F) (K : ℝ≥0) (hK : LipschitzWith K F) (x : X),
        (∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ F (ODE.globalSolution F hK x t)‖ ≤ 1 / 2) →
        (∀ j, 1 ≤ j → ∀ t ∈ Icc (0 : ℝ) 1,
          ‖iteratedFDeriv ℝ j F (ODE.globalSolution F hK x t)‖ ≤ B j) →
        ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j (fun z => ODE.globalSolution F hK z 1) x‖ ≤ C j := by
  let T := Icc (0 : ℝ) 1
  let P := C(T, X)
  let J : P →L[ℝ] P := ContinuousMap.unitIntervalIntegral
  let A : X →L[ℝ] P := ContinuousLinearMap.const ℝ T
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [one_mul]
    change ‖z‖ ≤ ‖z‖
    exact le_rfl
  have hJ : ‖J‖ ≤ 1 := ContinuousMap.norm_unitIntervalIntegral_le_one
  obtain ⟨C, hC, hInv⟩ := exists_positive_implicit_jet_bounds
    (X := X) (Y := P) (Z := P) 2 (by norm_num) (fun j => 1 + B j) (fun _ => 1)
      (fun j => by linarith [hB j]) (fun _ => zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro F hF K hK x hsmall hb
  let Γ : X → P := fun z =>
    ⟨fun t => ODE.globalSolution F hK z t,
      (ODE.continuous_globalSolution_apply F hK z).comp continuous_subtypeVal⟩
  have hΓ : Continuous Γ := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (ODE.continuous_globalSolution F hK).comp
      ((continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst)
  let N : P → P := pathPostcomp (T := T) F
  let R : P → P := fun p => p - J (N p)
  have hN : ContDiff ℝ ∞ N := contDiff_iff_contDiffAt.mpr fun p =>
    pathPostcomp_contDiffAt isOpen_univ hF.contDiffOn fun _ => trivial
  have hR : ContDiff ℝ ∞ R := contDiff_id.sub (J.contDiff.comp hN)
  have hEq (z : X) : R (Γ z) = A z := by
    ext t
    have h := ODE.globalSolution_eq_integral F hK z t
    have he : N (Γ z) = ⟨F ∘ Γ z, hF.continuous.comp (Γ z).continuous⟩ :=
      ContinuousMap.mkD_of_continuous (hF.continuous.comp (Γ z).continuous)
    change Γ z t - J (N (Γ z)) t = z
    rw [he, ContinuousMap.unitIntervalIntegral_apply]
    have hi : (∫ r in (0 : ℝ)..↑t, F ((Γ z) (projIcc 0 1 zero_le_one r))) =
        ∫ r in (0 : ℝ)..↑t, F (ODE.globalSolution F hK z r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le t.property.1] at hr
      simp only [Γ, projIcc_of_mem zero_le_one ⟨hr.1, hr.2.trans t.property.2⟩]
      rfl
    change ODE.globalSolution F hK z t -
        (∫ r in (0 : ℝ)..↑t, F ((Γ z) (projIcc 0 1 zero_le_one r))) = z
    rw [hi]
    exact sub_eq_of_eq_add h
  let p := Γ x
  let D := J.comp (fderiv ℝ N p)
  have hDp : ‖D‖ ≤ 1 / 2 := by
    have hN' : ‖fderiv ℝ N p‖ ≤ 1 / 2 := by
      rw [← norm_iteratedFDeriv_one]
      exact norm_iteratedFDeriv_pathPostcomp_le hF p 1 _ (by norm_num) fun t => by
        rw [norm_iteratedFDeriv_one]
        exact hsmall t t.property
    exact (ContinuousLinearMap.opNorm_comp_le J (fderiv ℝ N p)).trans (by
      simpa only [one_mul] using mul_le_mul hJ hN' (norm_nonneg (fderiv ℝ N p)) zero_le_one)
  have hRd : fderiv ℝ R p = ContinuousLinearMap.id ℝ P - D := by
    have hN' := (hN.differentiable (by simp) p).hasFDerivAt
    exact ((hasFDerivAt_id p).sub (J.hasFDerivAt.comp p hN')).fderiv
  have hRi : (fderiv ℝ R p).IsInvertible := by
    rw [hRd, ← ContinuousLinearMap.one_def, ContinuousLinearMap.isInvertible_iff_isUnit]
    exact isUnit_one_sub_of_norm_lt_one (x := D) (show ‖D‖ < 1 from hDp.trans_lt (by norm_num))
  obtain ⟨L, hL⟩ := hRi
  have hLp : ‖(L.symm : P →L[ℝ] P)‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    let v := L.symm w
    have hLv : L v = w := L.apply_symm_apply w
    have he : v - D v = w := by
      have hh := DFunLike.congr_fun (hL.trans hRd) v
      change L v = v - D v at hh
      exact hh.symm.trans hLv
    have hv : ‖v‖ ≤ ‖w‖ + ‖D‖ * ‖v‖ :=
      (norm_le_insert w v).trans (by
        rw [← he, sub_sub_cancel_left, norm_neg]
        exact add_le_add le_rfl (D.le_opNorm v))
    change ‖v‖ ≤ 2 * ‖w‖
    nlinarith [mul_le_mul_of_nonneg_right hDp (norm_nonneg v)]
  have hR' : HasFDerivAt R (L : P →L[ℝ] P) p := by
    rw [hL]
    exact (hR.differentiable (by simp) p).hasFDerivAt
  have hRat : ContDiffAt ℝ ∞ R p := hR.contDiffAt
  let inv := hRat.localInverse hR' (by simp)
  have hi : ContDiffAt ℝ ∞ inv (R p) := hRat.to_localInverse hR' (by simp)
  have hgp : ContDiffAt ℝ ∞ Γ x := by
    have hi' : ContDiffAt ℝ ∞ inv (A x) := hEq x ▸ hi
    have hleft := (hRat.hasStrictFDerivAt hR' (by simp)).eventually_left_inverse
    have he' : Γ =ᶠ[𝓝 x] inv ∘ A := by
      filter_upwards [hΓ.continuousAt.eventually hleft] with z hz
      exact (hEq z ▸ hz).symm
    exact (hi'.comp x A.contDiff.contDiffAt).congr_of_eventuallyEq he'
  have hRbound j (hj : 1 ≤ j) : ‖iteratedFDeriv ℝ j R p‖ ≤ 1 + B j := by
    have hlin := norm_positive_linear_jet_le (ContinuousLinearMap.id ℝ P) j hj p
    have hNbound := norm_iteratedFDeriv_pathPostcomp_le hF p j (B j) (hB j)
      (fun t => hb j hj t t.property)
    have hJbound : ‖iteratedFDeriv ℝ j (J ∘ N) p‖ ≤ B j := by
      rw [J.iteratedFDeriv_comp_left hN.contDiffAt (by simp)]
      exact (J.norm_compContinuousMultilinearMap_le _).trans (by
        simpa only [one_mul] using
          mul_le_mul hJ hNbound (norm_nonneg (iteratedFDeriv ℝ j N p)) zero_le_one)
    have he' : iteratedFDeriv ℝ j R p =
        iteratedFDeriv ℝ j (ContinuousLinearMap.id ℝ P) p - iteratedFDeriv ℝ j (J ∘ N) p :=
      iteratedFDeriv_sub_apply (ContinuousLinearMap.id ℝ P).contDiff.contDiffAt
        ((J.contDiff.comp hN).contDiffAt.of_le (show (j : ℕ∞ω) ≤ ∞ by simp))
    rw [he']
    exact (norm_sub_le _ _).trans (add_le_add (hlin.trans ContinuousLinearMap.norm_id_le) hJbound)
  have hleftInv : (L.symm : P →L[ℝ] P).comp (fderiv ℝ R p) =
      ContinuousLinearMap.id ℝ P := by
    rw [← hL]
    apply ContinuousLinearMap.ext
    intro w
    exact L.symm_apply_apply w
  have hjets j (hj : 1 ≤ j) : ‖iteratedFDeriv ℝ j Γ x‖ ≤ C j :=
    hInv (f := R) (a := A) hRat hgp (Eventually.of_forall hEq) L.symm hleftInv hLp hRbound
      (fun k hk => (norm_positive_linear_jet_le A k hk x).trans hA) j hj
  intro j hj
  let E := ContinuousMap.evalCLM ℝ (⟨1, right_mem_Icc.mpr zero_le_one⟩ : T) (M := X)
  have hE : ‖E‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    simpa only [E, ContinuousMap.evalCLM_apply, one_mul] using
      w.norm_coe_le_norm (⟨1, right_mem_Icc.mpr zero_le_one⟩ : T)
  change ‖iteratedFDeriv ℝ j (E ∘ Γ) x‖ ≤ _
  rw [E.iteratedFDeriv_comp_left hgp (by simp)]
  exact (E.norm_compContinuousMultilinearMap_le _).trans (by
    simpa only [one_mul] using
      mul_le_mul hE (hjets j hj) (norm_nonneg (iteratedFDeriv ℝ j Γ x)) zero_le_one)

end LocalCalderon.Thm21.Geom.BG
