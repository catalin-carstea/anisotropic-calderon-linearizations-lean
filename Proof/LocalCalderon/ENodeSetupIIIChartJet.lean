module

public import Proof.LocalCalderon.ENodeSetupIIIChartMixed
import Proof.LocalCalderon.GlobalG11JetIBP
import Proof.LocalCalderon.GlobalPatchG3Ibp
import Proof.LocalCalderon.GlobalPatchG5Adm
import Proof.LocalCalderon.Thm21CrossOps
import Proof.LocalCalderon.GreenB0Setup
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set TopologicalSpace MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Application of the transpose on supported tests intertwines on all of space. -/
theorem magOp_appT_linearPull_test (e : E n ≃L[ℝ] E n)
    (U : Opens (E n)) {g : MetricField n} (hg : SmoothElliptic U g)
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U) (q : E n → ℂ)
    {ψ : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψU : tsupport ψ ⊆ U) (x : E n) :
    (magOp (linearPullMetric e g) (linearPullPotential e A) (q ∘ e)).appT (ψ ∘ e) x =
      (chartJacobian e : ℂ) * (magOp g A q).appT ψ (e x) := by
  by_cases hx : e x ∈ U
  · rw [magOp_appT_linearPull e U.isOpen hg hA q hψ hx, chartJacobian_eq]
  · have h₁ : x ∉ tsupport (ψ ∘ e) := by
      rw [chart_tsupport]
      exact fun h => hx (hψU h)
    have h₂ : e x ∉ tsupport ψ := fun h => hx (hψU h)
    rw [Cross.appT_local _ (notMem_tsupport_iff_eventuallyEq.mp h₁),
      Cross.appT_local _ (notMem_tsupport_iff_eventuallyEq.mp h₂), mul_zero]

private theorem jet_L2Loc {U : Opens (E n)} {L : Op n} (hL : L.Admissible U)
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : H2Loc U u Du D2u) : L2Loc (U : Set (E n)) (L.jet u Du D2u) :=
  fun K hKU hK =>
    GK0.memLp_jet hL hK hKU (hu.1.1 K hKU hK) (hu.1.2.1 K hKU hK) (hu.2.1 K hKU hK)

private theorem jet_locInt {U : Opens (E n)} {f : E n → ℂ}
    (h : L2Loc (U : Set (E n)) f) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
  intro K hKU hc
  let _ : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
  exact (h K hKU hc).integrable one_le_two

/-- The magnetic jet intertwines almost everywhere on Sobolev inputs. The proof
uses the weak integration-by-parts characterisation of the nondivergence jet. -/
theorem magOp_jet_linearPull [NeZero n] (e : E n ≃L[ℝ] E n)
    {U : Opens (E n)} {g : MetricField n} (hg : SmoothElliptic U g)
    {A : E n → Fin n → ℂ} (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U)
    {q : E n → ℂ} (hq : LInfLoc (U : Set (E n)) q)
    {u : E n → ℂ} {Du : E n → E n →L[ℝ] ℂ} {D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ}
    (hu : H2Loc U u Du D2u) :
    let V : Opens (E n) := ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩
    (magOp (linearPullMetric e g) (linearPullPotential e A) (q ∘ e)).jet
      (u ∘ e) (fun x => chartDerivative e (Du (e x)))
      (fun x => (chartDerivative e).comp ((D2u (e x)).comp e.toContinuousLinearMap))
      =ᵐ[volume.restrict V] fun x => (chartJacobian e : ℂ) * (magOp g A q).jet u Du D2u (e x) := by
  let V : Opens (E n) := ⟨e ⁻¹' (U : Set (E n)), U.isOpen.preimage e.continuous⟩
  let L := magOp g A q
  let L' := magOp (linearPullMetric e g) (linearPullPotential e A) (q ∘ e)
  let c : ℂ := (chartJacobian e : ℂ)
  let w := u ∘ e
  let Dw := fun x => chartDerivative e (Du (e x))
  let D2w := fun x => (chartDerivative e).comp ((D2u (e x)).comp e.toContinuousLinearMap)
  let j := L.jet u Du D2u
  let j' := L'.jet w Dw D2w
  change j' =ᵐ[volume.restrict V] (fun x => c * j (e x))
  have hw : H2Loc V w Dw D2w := chart_h2 e hu
  have hL : L.Admissible U := Global.GP.magOp_admissible U.isOpen hg hA hq
  have hL' : L'.Admissible V := Global.GP.magOp_admissible V.isOpen
    (linearPullMetric_elliptic hg e) (linearPullPotential_smooth e hA) (chart_l2 e hq)
  have hj : LocallyIntegrableOn (fun x => c * j (e x)) V volume :=
    jet_locInt (fun K hKU hK => (chart_l2 e (jet_L2Loc hL hu) K hKU hK).const_mul c)
  have hj' : LocallyIntegrableOn j' V volume := jet_locInt (jet_L2Loc hL' hw)
  let difference := fun x => j' x - c * j (e x)
  have hd : LocallyIntegrableOn difference V volume := hj'.sub hj
  have hz := V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hd ?_
  · have hz' := ae_restrict_iff' V.isOpen.measurableSet |>.mpr hz
    filter_upwards [hz'] with x hx
    exact sub_eq_zero.mp hx
  · intro θ hθ hθc hθV
    let φ := fun x => (θ x : ℂ)
    have hφ : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp hθ
    have hφc : HasCompactSupport φ := hθc.comp_left Complex.ofReal_zero
    have hφV : tsupport φ ⊆ V := (tsupport_comp_subset Complex.ofReal_zero _).trans hθV
    let ψ := φ ∘ e.symm
    have hψ : ContDiff ℝ ∞ ψ := hφ.comp e.symm.contDiff
    have hψc : HasCompactSupport ψ := hφc.comp_homeomorph e.symm.toHomeomorph
    have hψU : tsupport ψ ⊆ U := by
      change tsupport (φ ∘ e.symm) ⊆ _
      rw [chart_tsupport]
      intro x hx
      have h := hφV hx
      change e (e.symm x) ∈ U at h
      simpa using h
    have hφψ : ψ ∘ e = φ := funext fun x => by simp [ψ]
    have ht (x : E n) : L'.appT φ x = c * L.appT ψ (e x) := by
      rw [← hφψ]
      exact magOp_appT_linearPull_test e U hg hA q hψ hψU x
    have h₁ : (∫ x, j' x * φ x) = ∫ x, w x * L'.appT φ x :=
      (Global.G11.ibp_jet_appT hL' hw hφ hφc hφV).symm
    have h₂ : (∫ x, j x * ψ x) = ∫ x, u x * L.appT ψ x :=
      (Global.G11.ibp_jet_appT hL hu hψ hψc hψU).symm
    have transfer (F : E n → ℂ) :
        (∫ x, c * F (e x)) = c * ((chartJacobian e)⁻¹ • ∫ x, F x) := by
      rw [integral_const_mul, chart_integral_univ e volume F]
    have heq : (∫ x, j' x * φ x) = ∫ x, (c * j (e x)) * φ x := by
      rw [h₁]
      calc
        _ = ∫ x, c * (u (e x) * L.appT ψ (e x)) := by
          congr 1
          funext x
          rw [ht]
          dsimp [w]
          ring
        _ = ∫ x, c * (j (e x) * ψ (e x)) := by rw [transfer (fun x => u x * L.appT ψ x), transfer (fun x => j x * ψ x), h₂]
        _ = _ := by
          congr 1
          funext x
          rw [← hφψ]
          simp only [Function.comp_apply, mul_assoc]
    have integrableMul {F : E n → ℂ} (hF : LocallyIntegrableOn F V volume) :
        Integrable (fun x => F x * φ x) := by
      have h := Global.GP.integrable_mul_cts hF hφ.continuous hφc hφV
      exact h.congr (Eventually.of_forall fun x => mul_comm _ _)
    change (∫ x, θ x • difference x) = 0
    have heq' : (fun x => θ x • difference x) =
        fun x => j' x * φ x - (c * j (e x)) * φ x := by
      funext x
      simp only [Complex.real_smul, difference, φ]
      ring
    rw [heq', integral_sub (integrableMul hj') (integrableMul hj), heq, sub_self]

end LocalCalderon.Thm21.Geom
