module

public import Proof.LocalCalderon.InteriorH2Calc
import Mathlib

/-! The mollifier identity: a very weak solution of the divergence-form equation
`-∂ᵢ(mⁱᵏ ∂ₖ v) = G + ∂ᵢ Hⁱ` has smooth mollifications satisfying the same equation up to
commutator errors that are bounded in `L²`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ComplexConjugate

variable {n : ℕ}

theorem mol_apply (κ : E n → ℝ) (g : E n → ℂ) (x : E n) :
    mol κ g x = ∫ y, (κ (x - y) : ℂ) * g y := by
  rw [mol, convolution_eq_swap]
  simp [Complex.real_smul]

theorem d1_translate {κ : E n → ℝ} {x y : E n} (hκ : DifferentiableAt ℝ κ (x - y)) (k : Fin n) :
    d1 (fun z => κ (x - z)) k y = - d1 κ k (x - y) := by
  unfold d1
  have h := (hκ.hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)).fderiv
  simp only [Function.comp_def] at h
  rw [h]; simp

theorem integrable_shift {κ : E n → ℝ} (hκc : HasCompactSupport κ) (hκ : Continuous κ)
    {g : E n → ℂ} (hg : LocallyIntegrable g volume) (x : E n) :
    Integrable (fun y => (κ (x - y) : ℂ) * g y) volume := by
  have := ((hκc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ hg x).integrable).comp_sub_left x
  simpa [Complex.real_smul] using this

theorem mol_d1_d1 {ρ : E n → ℝ} (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    {g : E n → ℂ} (hg : LocallyIntegrable g volume) (i k : Fin n) :
    d1 (d1 (mol ρ g) k) i = mol (d1 (d1 ρ k) i) g := by
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hk : ContDiff ℝ 1 (d1 ρ k) := contDiff_d1_top hρ k |>.of_le (by exact_mod_cast le_top)
  rw [conv_d1 hρc hρ1 hg k, conv_d1 (hasCompactSupport_d1 hρc k) hk hg i]

/-- The test function `y ↦ ρ(x - y)` and its first derivative. -/
def psi (ρ : E n → ℝ) (x : E n) : E n → ℂ := fun y => (ρ (x - y) : ℂ)

theorem d1_psi {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : E n) (k : Fin n) :
    d1 (psi ρ x) k = fun y => -((d1 ρ k (x - y) : ℝ) : ℂ) := by
  funext y
  have hd : DifferentiableAt ℝ ρ (x - y) := (hρ.differentiable (by simp)) _
  unfold psi
  rw [d1_ofReal (r := fun z => ρ (x - z)) (x := y) (by
    exact hd.comp y ((differentiableAt_id.const_sub x))) k, d1_translate hd]
  push_cast; ring

/-- Coefficient matrix: global, smooth, compactly supported, symmetric. -/
structure MCoef (m : E n → Matrix (Fin n) (Fin n) ℝ) : Prop where
  smooth : ∀ i k, ContDiff ℝ ∞ (fun x => m x i k)
  compact : ∀ i k, HasCompactSupport (fun x => m x i k)
  symm : ∀ x i k, m x i k = m x k i

/-- The divergence-form equation `-∂ᵢ(mⁱᵏ∂ₖ v) = G + ∂ᵢ Hⁱ`, tested against `φ`. -/
def WeakAt (m : E n → Matrix (Fin n) (Fin n) ℝ) (v G : E n → ℂ) (H : Fin n → E n → ℂ)
    (φ : E n → ℂ) : Prop :=
  -(∫ y, v y * ∑ i, ∑ k, d1 (fun z => (m z i k : ℂ) * d1 φ k z) i y) =
    (∫ y, G y * φ y) - ∫ y, ∑ i, H i y * d1 φ i y

theorem integrand_psi {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {ρ : E n → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (x y : E n) :
    ∑ i, ∑ k, d1 (fun z => (m z i k : ℂ) * d1 (psi ρ x) k z) i y =
      ∑ i, ∑ k, (-(((d1 (fun z => m z i k) i y : ℝ) : ℂ) * ((d1 ρ k (x - y) : ℝ) : ℂ)) +
        (m y i k : ℂ) * ((d1 (d1 ρ k) i (x - y) : ℝ) : ℂ)) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hmd : DifferentiableAt ℝ (fun z => m z i k) y := ((hm.smooth i k).differentiable (by simp)) y
  have hρk : ContDiff ℝ ∞ (d1 ρ k) := contDiff_d1_top hρ k
  have hdk : DifferentiableAt ℝ (d1 ρ k) (x - y) := (hρk.differentiable (by simp)) _
  have e1 : (fun z => (m z i k : ℂ) * d1 (psi ρ x) k z) =
      fun z => (m z i k : ℂ) * ((-(d1 ρ k (x - z)) : ℝ) : ℂ) := by
    rw [d1_psi hρ x k]; funext z; push_cast; rfl
  rw [e1]
  have hm' : DifferentiableAt ℝ (fun z => (m z i k : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y hmd
  have hr0 : DifferentiableAt ℝ (fun z => -(d1 ρ k (x - z))) y :=
    (hdk.comp y (differentiableAt_id.const_sub x)).neg
  have hr : DifferentiableAt ℝ (fun z => (((-(d1 ρ k (x - z))) : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y hr0
  rw [d1_mul hm' hr, d1_ofReal hmd, d1_ofReal hr0]
  have e2 : d1 (fun z => -(d1 ρ k (x - z))) i y = d1 (d1 ρ k) i (x - y) := by
    have h1 : d1 (fun z => -(d1 ρ k (x - z))) i y = -d1 (fun z => d1 ρ k (x - z)) i y := by
      unfold d1; rw [fderiv_fun_neg]; rfl
    rw [h1, d1_translate hdk]; ring
  rw [e2]
  push_cast; ring

theorem eq_conv_form {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m) {ρ : E n → ℝ}
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ) {v G : E n → ℂ} {H : Fin n → E n → ℂ}
    (hv : LocallyIntegrable v volume) (hG : LocallyIntegrable G volume)
    (hH : ∀ i, LocallyIntegrable (H i) volume) (x : E n) (h : WeakAt m v G H (psi ρ x)) :
    ∑ i, ∑ k, mol (d1 (d1 ρ k) i) (fun y => (m y i k : ℂ) * v y) x =
      ∑ i, ∑ k, mol (d1 ρ k) (fun y => ((d1 (fun z => m z i k) i y : ℝ) : ℂ) * v y) x -
        mol ρ G x - ∑ i, mol (d1 ρ i) (H i) x := by
  unfold WeakAt at h
  have hρk : ∀ k, ContDiff ℝ ∞ (d1 ρ k) := fun k => contDiff_d1_top hρ k
  have hρkc : ∀ k, HasCompactSupport (d1 ρ k) := fun k => hasCompactSupport_d1 hρc k
  have hθ : ∀ i k, ContDiff ℝ ∞ (d1 (d1 ρ k) i) := fun i k => contDiff_d1_top (hρk k) i
  have hθc : ∀ i k, HasCompactSupport (d1 (d1 ρ k) i) := fun i k => hasCompactSupport_d1 (hρkc k) i
  have hmc : ∀ i k, Continuous (fun y => (m y i k : ℂ)) := fun i k =>
    Complex.continuous_ofReal.comp (hm.smooth i k).continuous
  have hμ : ∀ i k, ContDiff ℝ ∞ (d1 (fun z => m z i k) i) := fun i k => contDiff_d1_top (hm.smooth i k) i
  have hμc : ∀ i k, Continuous (fun y => ((d1 (fun z => m z i k) i y : ℝ) : ℂ)) := fun i k =>
    Complex.continuous_ofReal.comp (hμ i k).continuous
  -- integrability of the two kinds of terms
  have I1 : ∀ i k, Integrable (fun y => ((d1 (d1 ρ k) i (x - y) : ℝ) : ℂ) * ((m y i k : ℂ) * v y)) volume :=
    fun i k => integrable_shift (hθc i k) (hθ i k).continuous ((hv.continuous_mul (hmc i k))) x
  have I2 : ∀ i k, Integrable (fun y => ((d1 ρ k (x - y) : ℝ) : ℂ) *
      (((d1 (fun z => m z i k) i y : ℝ) : ℂ) * v y)) volume :=
    fun i k => integrable_shift (hρkc k) (hρk k).continuous ((hv.continuous_mul (hμc i k))) x
  have I3 : ∀ i k, Integrable (fun y => ((d1 (d1 ρ k) i (x - y) : ℝ) : ℂ) * ((m y i k : ℂ) * v y) -
          ((d1 ρ k (x - y) : ℝ) : ℂ) * (((d1 (fun z => m z i k) i y : ℝ) : ℂ) * v y)) volume :=
    fun i k => (I1 i k).sub (I2 i k)
  have hL : ∫ y, v y * ∑ i, ∑ k, d1 (fun z => (m z i k : ℂ) * d1 (psi ρ x) k z) i y =
      ∑ i, ∑ k, (mol (d1 (d1 ρ k) i) (fun y => (m y i k : ℂ) * v y) x -
        mol (d1 ρ k) (fun y => ((d1 (fun z => m z i k) i y : ℝ) : ℂ) * v y) x) := by
    have key : ∀ y, v y * ∑ i, ∑ k, d1 (fun z => (m z i k : ℂ) * d1 (psi ρ x) k z) i y =
        ∑ i, ∑ k, (((d1 (d1 ρ k) i (x - y) : ℝ) : ℂ) * ((m y i k : ℂ) * v y) -
          ((d1 ρ k (x - y) : ℝ) : ℂ) * (((d1 (fun z => m z i k) i y : ℝ) : ℂ) * v y)) := by
      intro y
      rw [integrand_psi hm hρ x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [key]
    rw [MeasureTheory.integral_finsetSum _ (fun i _ => MeasureTheory.integrable_finsetSum _ fun k _ => I3 i k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ (fun k _ => I3 i k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_sub (I1 i k) (I2 i k), mol_apply, mol_apply]
  have hR1 : ∫ y, G y * psi ρ x y = mol ρ G x := by
    rw [mol_apply]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [psi, mul_comm]
  have hR2 : ∫ y, ∑ i, H i y * d1 (psi ρ x) i y = -∑ i, mol (d1 ρ i) (H i) x := by
    have key : ∀ y, ∑ i, H i y * d1 (psi ρ x) i y =
        -∑ i, ((d1 ρ i (x - y) : ℝ) : ℂ) * H i y := by
      intro y; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [d1_psi hρ x i]; ring
    simp_rw [key]
    rw [integral_neg, MeasureTheory.integral_finsetSum _ (fun i _ => integrable_shift (hρkc i) (hρk i).continuous (hH i) x)]
    simp_rw [mol_apply]
  rw [hL, hR1, hR2] at h
  simp only [Finset.sum_sub_distrib] at h ⊢
  linear_combination -h

theorem d1_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    {f : ι → E n → F} {x : E n} (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) (i : Fin n) :
    d1 (fun z => ∑ j ∈ s, f j z) i x = ∑ j ∈ s, d1 (f j) i x := by
  unfold d1
  rw [fderiv_fun_sum hf]; simp

/-- Flux of a function. -/
def flux (m : E n → Matrix (Fin n) (Fin n) ℝ) (w : E n → ℂ) (i : Fin n) : E n → ℂ :=
  fun z => ∑ k, (m z i k : ℂ) * d1 w k z

/-- Contracted derivative of the coefficient. -/
def nuv (m : E n → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : E n → ℝ :=
  fun x => ∑ k, d1 (fun z => m z i k) k x

/-- The Friedrichs commutator error. -/
def cm (m : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : E n → ℝ) (v : E n → ℂ) (i k : Fin n) :
    E n → ℂ :=
  fun x => d1 (mol ρ (fun y => (m y i k : ℂ) * v y)) k x - (m x i k : ℂ) * d1 (mol ρ v) k x

/-- The `L²`-bounded divergence data of the mollified equation. -/
def Hmol (m : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : E n → ℝ) (v : E n → ℂ)
    (H : Fin n → E n → ℂ) (i : Fin n) : E n → ℂ :=
  fun x => mol ρ (H i) x + ∑ k, cm m ρ v i k x - mol ρ (fun y => ((nuv m i y : ℝ) : ℂ) * v y) x

theorem mol_sum_coef {κ : E n → ℝ} (hκc : HasCompactSupport κ) (hκ : Continuous κ)
    {v : E n → ℂ} (hv : LocallyIntegrable v volume) {ι : Type*} (s : Finset ι) {c : ι → E n → ℝ}
    (hc : ∀ j, Continuous (c j)) (x : E n) :
    mol κ (fun y => ((∑ j ∈ s, c j y : ℝ) : ℂ) * v y) x =
      ∑ j ∈ s, mol κ (fun y => (c j y : ℂ) * v y) x := by
  simp_rw [mol_apply]
  have : ∀ y, (κ (x - y) : ℂ) * (((∑ j ∈ s, c j y : ℝ) : ℂ) * v y) =
      ∑ j ∈ s, (κ (x - y) : ℂ) * ((c j y : ℂ) * v y) := by
    intro y; push_cast; rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [this]
  refine MeasureTheory.integral_finsetSum _ fun j _ => ?_
  exact integrable_shift hκc hκ (hv.continuous_mul (Complex.continuous_ofReal.comp (hc j))) x

section MI
variable {m : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : E n → ℝ} {v G : E n → ℂ}
  {H : Fin n → E n → ℂ}

theorem locInt_mul {m : E n → Matrix (Fin n) (Fin n) ℝ} (hm : MCoef m)
    (hv : LocallyIntegrable v volume) (i k : Fin n) :
    LocallyIntegrable (fun y => (m y i k : ℂ) * v y) volume :=
  hv.continuous_mul (Complex.continuous_ofReal.comp (hm.smooth i k).continuous)

theorem contDiff_cm (hm : MCoef m) (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    (hv : LocallyIntegrable v volume) (i k : Fin n) : ContDiff ℝ ∞ (cm m ρ v i k) := by
  unfold cm
  have h1 := contDiff_d1_top (contDiff_mol hρc hρ (locInt_mul hm hv i k)) k
  have h2 := contDiff_d1_top (contDiff_mol hρc hρ hv) k
  exact h1.sub ((Complex.ofRealCLM.contDiff.comp (hm.smooth i k)).mul h2)

theorem identity_at (hm : MCoef m) (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    (hv : LocallyIntegrable v volume) (hG : LocallyIntegrable G volume)
    (hH : ∀ i, LocallyIntegrable (H i) volume) (x : E n) (h : WeakAt m v G H (psi ρ x)) :
    -∑ i, d1 (flux m (mol ρ v) i) i x = mol ρ G x + ∑ i, d1 (Hmol m ρ v H i) i x := by
  have E := eq_conv_form hm hρc hρ hv hG hH x h
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by exact_mod_cast le_top)
  have hρk : ∀ k, ContDiff ℝ ∞ (d1 ρ k) := fun k => contDiff_d1_top hρ k
  have hρkc : ∀ k, HasCompactSupport (d1 ρ k) := fun k => hasCompactSupport_d1 hρc k
  have hmv : ∀ i k, LocallyIntegrable (fun y => (m y i k : ℂ) * v y) volume := fun i k => locInt_mul hm hv i k
  -- flux in terms of commutators
  have hflux : ∀ i, flux m (mol ρ v) i =
      fun z => ∑ k, (d1 (mol ρ (fun y => (m y i k : ℂ) * v y)) k z - cm m ρ v i k z) := by
    intro i; funext z; unfold flux cm
    refine Finset.sum_congr rfl fun k _ => ?_; ring
  have hd1flux : ∀ i, d1 (flux m (mol ρ v) i) i x =
      ∑ k, mol (d1 (d1 ρ k) i) (fun y => (m y i k : ℂ) * v y) x - ∑ k, d1 (cm m ρ v i k) i x := by
    intro i
    rw [hflux i, d1_sum _ (fun k _ => ?_), ← Finset.sum_sub_distrib]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hA : DifferentiableAt ℝ (d1 (mol ρ fun y => (m y i k : ℂ) * v y) k) x :=
        ((contDiff_d1_top (contDiff_mol hρc hρ (hmv i k)) k).differentiable (by simp)) x
      have hB : DifferentiableAt ℝ (cm m ρ v i k) x :=
        ((contDiff_cm hm hρc hρ hv i k).differentiable (by simp)) x
      rw [d1_sub hA hB, mol_d1_d1 hρc hρ (hmv i k)]
    · exact (((contDiff_d1_top (contDiff_mol hρc hρ (hmv i k)) k).sub (contDiff_cm hm hρc hρ hv i k)).differentiable (by simp)) x
  have hd1H : ∀ i, d1 (Hmol m ρ v H i) i x =
      mol (d1 ρ i) (H i) x + ∑ k, d1 (cm m ρ v i k) i x - mol (d1 ρ i) (fun y => ((nuv m i y : ℝ) : ℂ) * v y) x := by
    intro i
    have hnu : LocallyIntegrable (fun y => ((nuv m i y : ℝ) : ℂ) * v y) volume :=
      hv.continuous_mul (Complex.continuous_ofReal.comp (by
        unfold nuv
        exact continuous_finsetSum _ fun k _ =>
          (contDiff_d1_top (hm.smooth i k) k).continuous))
    have e1 := congrFun (conv_d1 hρc hρ1 (hH i) i) x
    have e2 := congrFun (conv_d1 hρc hρ1 hnu i) x
    have dA : DifferentiableAt ℝ (mol ρ (H i)) x :=
      ((contDiff_mol hρc hρ (hH i)).differentiable (by simp)) x
    have dB : DifferentiableAt ℝ (fun z => ∑ k, cm m ρ v i k z) x :=
      ((ContDiff.sum (fun k _ => contDiff_cm hm hρc hρ hv i k)).differentiable (by simp)) x
    have dC : DifferentiableAt ℝ (mol ρ (fun y => ((nuv m i y : ℝ) : ℂ) * v y)) x :=
      ((contDiff_mol hρc hρ hnu).differentiable (by simp)) x
    unfold Hmol
    rw [d1_sub (f := fun z => mol ρ (H i) z + ∑ k, cm m ρ v i k z) (g := mol ρ (fun y => ((nuv m i y : ℝ) : ℂ) * v y)) (dA.add dB) dC, d1_add (f := mol ρ (H i)) (g := fun z => ∑ k, cm m ρ v i k z) dA dB, d1_sum _ (fun k _ => ?_)]
    · rw [e1, e2]
    · exact ((contDiff_cm hm hρc hρ hv i k).differentiable (by simp)) x
  simp_rw [hd1flux, hd1H]
  have hS : ∑ i, ∑ k, mol (d1 ρ k) (fun y => ((d1 (fun z => m z i k) i y : ℝ) : ℂ) * v y) x =
      ∑ i, mol (d1 ρ i) (fun y => ((nuv m i y : ℝ) : ℂ) * v y) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ∀ i, Continuous (d1 (fun z => m z i k) i) := fun i =>
      (contDiff_d1_top (hm.smooth i k) i).continuous
    rw [← mol_sum_coef (hρkc k) (hρk k).continuous hv Finset.univ hc x]
    congr 2
    funext y
    unfold nuv
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (fun z => m z k j) = fun z => m z j k := funext fun z => hm.symm z k j
    rw [this]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at E ⊢
  linear_combination (-1 : ℂ) * E - hS

end MI

end LocalCalderon.Thm21.IH
