module

public import Proof.LocalCalderon.GlobalG9Ibp
import Mathlib

/-! # G9, the weighted reflection and its weak derivatives

For coefficients `c j` and scalings `lam j > 0` set
`refl c lam f x = 1_{x₀>0} f x + ∑ j, c j • 1_{·₀>0} f (-lam j · x₀, x')`.
The theorem `refl_hasWeakLineDerivOn` is the first-order Seeley lemma: the reflection of a
function weakly differentiable on the half-space is weakly differentiable on the whole space,
with the reflection (different coefficients) of the derivative. Generalizes
`TauCeti.HasWeakFDerivOn.add_comp_normalReflection` (Tau Ceti, `Trace/Reflection/Basic.lean`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The weighted reflection. -/
def refl (c lam : ι → ℝ) (f : E n → F) (x : E n) : F :=
  (up : Set (E n)).indicator f x + ∑ j, c j • (up : Set (E n)).indicator f (nrm (-lam j) x)

theorem nrm_inv_nrm {s : ℝ} (hs : s ≠ 0) (x : E n) : nrm s⁻¹ (nrm s x) = x := by
  rw [nrm_nrm, inv_mul_cancel₀ hs, nrm_one]; rfl

theorem nrm_of_zero (s : ℝ) {x : E n} (hx : x 0 = 0) : nrm s x = x := by
  ext i
  by_cases hi : i = 0
  · subst hi; simp [nrm_apply_zero, hx]
  · simp [nrm_apply_ne _ _ hi]

theorem refl_of_pos {c lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) (f : E n → F) {x : E n}
    (hx : 0 < x 0) : refl c lam f x = f x := by
  have hxu : x ∈ (up : Set (E n)) := hx
  have : ∀ j, (up : Set (E n)).indicator f (nrm (-lam j) x) = 0 := by
    intro j
    refine indicator_of_notMem ?_ f
    simp only [mem_up, nrm_apply_zero, not_lt]
    nlinarith [hlam j]
  simp [refl, indicator_of_mem hxu f, this]

theorem hasCompactSupport_finset_sum' {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    {ι : Type*} (s : Finset ι) {f : ι → α → β} (h : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem locallyIntegrable_refl {c lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {f : E n → F}
    (hf : LocallyIntegrable ((up : Set (E n)).indicator f) volume) :
    LocallyIntegrable (refl c lam f) volume := by
  refine hf.add (locallyIntegrable_finsetSum _ fun j _ => ?_)
  exact (locallyIntegrable_comp_nrm (by linarith [hlam j] : -lam j ≠ 0) hf).smul (c j)

/-- Change of variables for the normal dilation. -/
theorem integral_smul_comp_nrm (a : E n → ℝ) (fI : E n → F) {s : ℝ} (hs : s ≠ 0) :
    ∫ x, a x • fI (nrm s x) = |s|⁻¹ • ∫ z, a (nrm s⁻¹ z) • fI z := by
  rw [← integral_comp_nrm hs (fun z => a (nrm s⁻¹ z) • fI z)]
  simp only [nrm_inv_nrm hs]

theorem integral_smul_refl {c lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {f : E n → F}
    (hf : LocallyIntegrable ((up : Set (E n)).indicator f) volume)
    {a : E n → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) :
    ∫ x, a x • refl c lam f x =
      (∫ x, a x • (up : Set (E n)).indicator f x) +
        ∑ j, (c j / lam j) • ∫ z, a (nrm (-lam j)⁻¹ z) • (up : Set (E n)).indicator f z := by
  obtain ⟨fI, hfI⟩ : ∃ fI : E n → F, fI = (up : Set (E n)).indicator f := ⟨_, rfl⟩
  rw [← hfI] at hf ⊢
  have hr : ∀ x, refl c lam f x = fI x + ∑ j, c j • fI (nrm (-lam j) x) := by
    intro x; simp [refl, hfI]
  have hint (j : ι) : Integrable fun x => a x • fI (nrm (-lam j) x) :=
    (locallyIntegrable_comp_nrm (by linarith [hlam j] : -lam j ≠ 0) hf)
      |>.integrable_smul_left_of_hasCompactSupport ha hac
  have h1 : Integrable fun x => a x • fI x := hf.integrable_smul_left_of_hasCompactSupport ha hac
  have e : ∀ x, a x • refl c lam f x =
      a x • fI x + ∑ j, c j • (a x • fI (nrm (-lam j) x)) := by
    intro x
    rw [hr]
    simp only [smul_add, Finset.smul_sum, smul_comm (a x) (c _)]
  simp only [e]
  have hsum : Integrable fun x => ∑ j, c j • (a x • fI (nrm (-lam j) x)) :=
    integrable_finsetSum (f := fun j x => c j • (a x • fI (nrm (-lam j) x))) _
      fun j _ => (hint j).smul (c j)
  have hsum' := integral_finsetSum (μ := (volume : Measure (E n))) Finset.univ
    (f := fun j x => c j • (a x • fI (nrm (-lam j) x))) fun j _ => (hint j).smul (c j)
  rw [integral_add h1 hsum, hsum']
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul, integral_smul_comp_nrm a fI (by linarith [hlam j] : -lam j ≠ 0), smul_smul]
  congr 1
  rw [abs_neg, abs_of_pos (hlam j), div_eq_mul_inv, mul_comm]

theorem integral_lincomb_smul {fI : E n → F} (hfI : LocallyIntegrable fI volume)
    {a0 : E n → ℝ} {a : ι → E n → ℝ} (e : ι → ℝ) (h0 : Continuous a0)
    (h0c : HasCompactSupport a0) (hc : ∀ j, Continuous (a j))
    (hcc : ∀ j, HasCompactSupport (a j)) :
    ∫ z, (a0 z + ∑ j, e j * a j z) • fI z =
      (∫ z, a0 z • fI z) + ∑ j, e j • ∫ z, a j z • fI z := by
  have h1 : Integrable fun z => a0 z • fI z := hfI.integrable_smul_left_of_hasCompactSupport h0 h0c
  have hint (j : ι) : Integrable fun z => e j • (a j z • fI z) :=
    (hfI.integrable_smul_left_of_hasCompactSupport (hc j) (hcc j)).smul (e j)
  have hsum : Integrable fun z => ∑ j, e j • (a j z • fI z) :=
    integrable_finsetSum (f := fun j z => e j • (a j z • fI z)) _ fun j _ => hint j
  have hsum' := integral_finsetSum (μ := (volume : Measure (E n))) Finset.univ
    (f := fun j z => e j • (a j z • fI z)) fun j _ => hint j
  have : ∀ z, (a0 z + ∑ j, e j * a j z) • fI z = a0 z • fI z + ∑ j, e j • (a j z • fI z) := by
    intro z
    rw [add_smul, Finset.sum_smul]
    simp only [mul_smul]
  simp only [this]
  rw [integral_add h1 hsum, hsum']
  simp only [integral_smul]

/-- **First-order Seeley lemma.** Let `f` have weak `v`-derivative `g` on the open upper
half-space, both locally integrable up to the boundary. If `v` is an eigendirection of the normal
dilations (`nrm s v = κ s • v`), the coefficients are related by `b j * κ (-lam j)⁻¹ = c j / lam j`
and `c' j = b j * lam j`, and `v` is tangential or `∑ b = -1`, then the weighted reflection
`refl c lam f` is weakly `v`-differentiable on the whole space, with derivative `refl c' lam g`. -/
theorem refl_hasWeakLineDerivOn [CompleteSpace F] {c c' b lam : ι → ℝ} (hlam : ∀ j, 0 < lam j)
    {f g : E n → F} {v : E n} (κ : ℝ → ℝ) (hdir : ∀ s, nrm s v = κ s • v)
    (hb : ∀ j, b j * κ (-lam j)⁻¹ = c j / lam j) (hb' : ∀ j, c' j = b j * lam j)
    (hbd : v 0 = 0 ∨ ∑ j, b j = -1)
    (h : HasWeakLineDerivOn volume (upO n) f g v)
    (hf : LocallyIntegrable ((up : Set (E n)).indicator f) volume)
    (hg : LocallyIntegrable ((up : Set (E n)).indicator g) volume) :
    HasWeakLineDerivOn volume (⊤ : Opens (E n)) (refl c lam f) (refl c' lam g) v := by
  refine (hasWeakLineDerivOn_iff ((locallyIntegrable_refl hlam hf).locallyIntegrableOn _)
    ((locallyIntegrable_refl hlam hg).locallyIntegrableOn _)).2 ?_
  intro φ hφ hφc _
  have hτ : ∀ j, (-lam j)⁻¹ ≠ 0 := fun j => inv_ne_zero (by linarith [hlam j])
  set τ : ι → E n →L[ℝ] E n := fun j => nrm (-lam j)⁻¹ with hτdef
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set χ : E n → ℝ := fun z => φ z + ∑ j, b j * φ (τ j z) with hχdef
  have hφτ : ∀ j, ContDiff ℝ ∞ fun z => φ (τ j z) := fun j => hφ.comp (τ j).contDiff
  have hφτc : ∀ j, HasCompactSupport fun z => φ (τ j z) := fun j =>
    hφc.comp_homeomorph (nrmE (-lam j)⁻¹ (hτ j)).toHomeomorph
  have hχ : ContDiff ℝ ∞ χ :=
    hφ.add (ContDiff.sum fun j _ => contDiff_const.mul (hφτ j))
  have hχc : HasCompactSupport χ :=
    hφc.add (hasCompactSupport_finset_sum' _ fun j _ => (hφτc j).mul_left)
  -- the derivative of `χ`
  have hdχ : ∀ z, lineDeriv ℝ χ z v =
      lineDeriv ℝ φ z v + ∑ j, (c j / lam j) * lineDeriv ℝ φ (τ j z) v := by
    intro z
    have hfd : HasFDerivAt χ (fderiv ℝ φ z + ∑ j, b j • (fderiv ℝ φ (τ j z)).comp (τ j : E n →L[ℝ] E n)) z := by
      refine (hφd z).hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ => ?_)
      exact (((hφd (τ j z)).hasFDerivAt.comp z (τ j).hasFDerivAt)).const_mul (b j)
    rw [(hfd.hasLineDerivAt v).lineDeriv]
    have e1 : ∀ j, ((b j • (fderiv ℝ φ (τ j z)).comp (τ j : E n →L[ℝ] E n)) v) =
        (c j / lam j) * lineDeriv ℝ φ (τ j z) v := by
      intro j
      have : (τ j : E n →L[ℝ] E n) v = κ (-lam j)⁻¹ • v := hdir _
      rw [show ((b j • (fderiv ℝ φ (τ j z)).comp (τ j : E n →L[ℝ] E n)) v) =
          b j * fderiv ℝ φ (τ j z) ((τ j : E n →L[ℝ] E n) v) by simp, this, map_smul,
        smul_eq_mul, (hφd _).lineDeriv_eq_fderiv, ← mul_assoc, hb j]
    have hs : (fderiv ℝ φ z + ∑ j, b j • (fderiv ℝ φ (τ j z)).comp (τ j : E n →L[ℝ] E n)) v =
        fderiv ℝ φ z v + ∑ j, ((b j • (fderiv ℝ φ (τ j z)).comp (τ j : E n →L[ℝ] E n)) v) := by
      simp
    rw [hs]
    simp only [e1]
    rw [(hφd z).lineDeriv_eq_fderiv]
  have hdcont : ∀ w : E n, Continuous fun x => lineDeriv ℝ φ x w := by
    intro w
    have : (fun x => lineDeriv ℝ φ x w) = fun x => fderiv ℝ φ x w := by
      funext x; exact (hφd x).lineDeriv_eq_fderiv
    rw [this]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdcc : ∀ w : E n, HasCompactSupport fun x => lineDeriv ℝ φ x w := by
    intro w
    have : (fun x => lineDeriv ℝ φ x w) = fun x => fderiv ℝ φ x w := by
      funext x; exact (hφd x).lineDeriv_eq_fderiv
    rw [this]
    exact hφc.fderiv_apply (𝕜 := ℝ) w
  have hτcont : ∀ j, Continuous (τ j) := fun j => (τ j).continuous
  have hL := integral_smul_refl (c := c) hlam hf (a := fun x => lineDeriv ℝ φ x v) (hdcont v) (hdcc v)
  have hχint := integral_lincomb_smul hf (a0 := fun z => lineDeriv ℝ φ z v)
    (a := fun j z => lineDeriv ℝ φ (τ j z) v) (fun j => c j / lam j) (hdcont v) (hdcc v)
    (fun j => (hdcont v).comp (hτcont j))
    (fun j => (hdcc v).comp_homeomorph (nrmE (-lam j)⁻¹ (hτ j)).toHomeomorph)
  have hbd' : v 0 = 0 ∨ ∀ x : E n, x 0 = 0 → χ x = 0 := by
    rcases hbd with h0 | hs
    · exact Or.inl h0
    · refine Or.inr fun x hx => ?_
      simp only [hχdef, hτdef, nrm_of_zero _ hx, ← Finset.sum_mul, hs]
      ring
  have hibp := ibp_up h hf hg hχ hχc hbd'
  have hR := integral_smul_refl (c := c') hlam hg (a := φ) hφ.continuous hφc
  have hχg := integral_lincomb_smul hg (a0 := φ) (a := fun j z => φ (τ j z)) b hφ.continuous hφc
    (fun j => hφ.continuous.comp (hτcont j)) hφτc
  have hcc' : ∀ j, c' j / lam j = b j := fun j => by
    rw [hb' j]; field_simp [(hlam j).ne']
  simp only [hcc'] at hR
  have e1 : (fun x => lineDeriv ℝ χ x v • (up : Set (E n)).indicator f x) =
      fun z => (lineDeriv ℝ φ z v + ∑ j, (c j / lam j) * lineDeriv ℝ φ (τ j z) v) •
        (up : Set (E n)).indicator f z := by
    funext z; rw [hdχ z]
  rw [e1] at hibp
  rw [hL]
  rw [show (∑ j, (c j / lam j) • ∫ z, lineDeriv ℝ φ (nrm (-lam j)⁻¹ z) v • (up : Set (E n)).indicator f z) = ∑ j, (c j / lam j) • ∫ z, lineDeriv ℝ φ (τ j z) v • (up : Set (E n)).indicator f z from rfl]
  rw [← hχint, hibp, hR, ← hχg]

end LocalCalderon.G9
