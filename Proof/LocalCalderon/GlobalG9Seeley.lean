module

public import Proof.LocalCalderon.GlobalG9Reflect
import Mathlib

/-! # G9, second-order Seeley reflection on the half-space

With nodes `1, 2` and coefficients `(3, -2)` (`seeleyC`, `seeleyL`), the weighted reflection of an
`H²` function on the open upper half-space is `H²` on the whole space. The tangential first
derivatives are reflected with the coefficients `(3, -2)`, the normal one with `(-3, 4)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coefficients of the second-order Seeley reflection. -/
def seeleyC : Fin 2 → ℝ := ![3, -2]

/-- Scalings of the second-order Seeley reflection. -/
def seeleyL : Fin 2 → ℝ := ![1, 2]

theorem seeleyL_pos (j : Fin 2) : 0 < seeleyL j := by
  fin_cases j <;> simp [seeleyL]

/-- The coefficients with which the derivative in direction `axis i` is reflected. -/
def cvec (i : Fin n) (c : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if i = 0 then fun j => -(c j * seeleyL j) else c

theorem sum_seeleyC : ∑ j, seeleyC j = 1 := by
  simp [seeleyC, Fin.sum_univ_two]; norm_num

theorem sum_cvec_seeleyC (i : Fin n) : ∑ j, cvec i seeleyC j = 1 := by
  by_cases hi : i = 0
  · simp [cvec, hi, seeleyC, seeleyL, Fin.sum_univ_two]; norm_num
  · have := sum_seeleyC
    simp only [Fin.sum_univ_two] at this ⊢
    simpa [cvec, hi] using this

theorem refl_axis [CompleteSpace F] (i : Fin n) {c : Fin 2 → ℝ} (hc : ∑ j, c j = 1)
    {f g : E n → F} (h : HasWeakLineDerivOn volume (upO n) f g (axis i))
    (hf : LocallyIntegrable ((up : Set (E n)).indicator f) volume)
    (hg : LocallyIntegrable ((up : Set (E n)).indicator g) volume) :
    HasWeakLineDerivOn volume (⊤ : Opens (E n)) (refl c seeleyL f) (refl (cvec i c) seeleyL g)
      (axis i) := by
  by_cases hi : i = 0
  · subst hi
    have hcv : cvec (0 : Fin n) c = fun j => -(c j * seeleyL j) := by simp [cvec]
    rw [hcv]
    refine refl_hasWeakLineDerivOn seeleyL_pos (b := fun j => -c j) (fun s => s)
      (fun s => nrm_axis_zero s) (fun j => ?_) (fun j => ?_) (Or.inr ?_) h hf hg
    · have := (seeleyL_pos j).ne'
      field_simp
    · ring
    · simp [hc]
  · have hcv : cvec i c = c := by simp [cvec, hi]
    rw [hcv]
    refine refl_hasWeakLineDerivOn seeleyL_pos (b := fun j => c j / seeleyL j) (fun _ => 1)
      (fun s => by rw [one_smul]; exact nrm_axis_ne s hi) (fun j => ?_) (fun j => ?_)
      (Or.inl ?_) h hf hg
    · simp
    · have := (seeleyL_pos j).ne'
      field_simp
    · simp [axis, Ne.symm hi]

theorem memLp_refl {c lam : ι → ℝ} [Fintype ι] (hlam : ∀ j, 0 < lam j) {f : E n → F}
    (hf : MemLp ((up : Set (E n)).indicator f) 2 volume) : MemLp (refl c lam f) 2 volume := by
  refine hf.add (memLp_finsetSum (f := fun j x => c j • (up : Set (E n)).indicator f (nrm (-lam j) x)) _ fun j _ => ?_)
  exact (memLp_comp_nrm (by linarith [hlam j] : -lam j ≠ 0) |>.2 hf).const_smul (c j)

/-- **Second-order Seeley reflection.** -/
theorem seeley_h2 [CompleteSpace F] {a : E n → F} {D : Fin n → E n → F}
    {DD : Fin n → Fin n → E n → F}
    (ha : MemLp ((up : Set (E n)).indicator a) 2 volume)
    (hD : ∀ i, MemLp ((up : Set (E n)).indicator (D i)) 2 volume)
    (hDD : ∀ i j, MemLp ((up : Set (E n)).indicator (DD i j)) 2 volume)
    (h1 : ∀ i, HasWeakLineDerivOn volume (upO n) a (D i) (axis i))
    (h2 : ∀ i j, HasWeakLineDerivOn volume (upO n) (D i) (DD i j) (axis j)) :
    (∀ i, HasWeakLineDerivOn volume (⊤ : Opens (E n)) (refl seeleyC seeleyL a)
      (refl (cvec i seeleyC) seeleyL (D i)) (axis i)) ∧
    (∀ i j, HasWeakLineDerivOn volume (⊤ : Opens (E n)) (refl (cvec i seeleyC) seeleyL (D i))
      (refl (cvec j (cvec i seeleyC)) seeleyL (DD i j)) (axis j)) ∧
    MemLp (refl seeleyC seeleyL a) 2 volume ∧
    (∀ i, MemLp (refl (cvec i seeleyC) seeleyL (D i)) 2 volume) ∧
    (∀ i j, MemLp (refl (cvec j (cvec i seeleyC)) seeleyL (DD i j)) 2 volume) := by
  have hl : ∀ {f : E n → F}, MemLp ((up : Set (E n)).indicator f) 2 volume →
      LocallyIntegrable ((up : Set (E n)).indicator f) volume :=
    fun hf => hf.locallyIntegrable (by norm_num)
  refine ⟨fun i => refl_axis i sum_seeleyC (h1 i) (hl ha) (hl (hD i)), fun i j => ?_,
    memLp_refl seeleyL_pos ha, fun i => memLp_refl seeleyL_pos (hD i),
    fun i j => memLp_refl seeleyL_pos (hDD i j)⟩
  exact refl_axis j (sum_cvec_seeleyC i) (h2 i j) (hl (hD i)) (hl (hDD i j))

end LocalCalderon.G9
