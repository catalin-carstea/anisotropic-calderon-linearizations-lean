module

public import Proof.LocalCalderon.ENodeDefs
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Filter Set
open scoped ContDiff Topology

variable {n : ℕ}

/-- Norm of the indicated Fréchet derivative, including the value in order zero. -/
def cubicJetNorm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : E n) (f : E n → F) (q : ℕ) : ℝ :=
  ‖iteratedFDeriv ℝ q f x‖

/-- Second-order coefficient bounds at a point. -/
def CubicJetBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : E n) (f : E n → F) (C : ℝ) : Prop :=
  ContDiffAt ℝ 2 f x ∧ ∀ q ≤ 2, cubicJetNorm x f q ≤ C

namespace CubicJetBound

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {x : E n} {f g : E n → A} {C D : ℝ}

theorem nonneg (h : CubicJetBound x f C) : 0 ≤ C :=
  (norm_nonneg _).trans (h.2 0 (by omega))

theorem mono (h : CubicJetBound x f C) (hCD : C ≤ D) : CubicJetBound x f D :=
  ⟨h.1, fun q hq => (h.2 q hq).trans hCD⟩

theorem const (c : A) : CubicJetBound x (fun _ => c) ‖c‖ := by
  refine ⟨contDiffAt_const, fun q hq => ?_⟩
  cases q with
  | zero => simp [cubicJetNorm]
  | succ q => simp [cubicJetNorm, iteratedFDeriv_succ_const]

theorem add (hf : CubicJetBound x f C) (hg : CubicJetBound x g D) :
    CubicJetBound x (fun y => f y + g y) (C + D) := by
  refine ⟨hf.1.add hg.1, fun q hq => ?_⟩
  have hq' : (q : ℕ∞ω) ≤ 2 := by exact_mod_cast hq
  have hEq : iteratedFDeriv ℝ q (fun y => f y + g y) x =
      iteratedFDeriv ℝ q f x + iteratedFDeriv ℝ q g x := by
    exact fun_iteratedFDeriv_add_apply (hf.1.of_le hq') (hg.1.of_le hq')
  unfold cubicJetNorm
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 q hq) (hg.2 q hq))

theorem sum {ι : Type*} (s : Finset ι) (u : ι → E n → A) (B : ι → ℝ)
    (h : ∀ i ∈ s, CubicJetBound x (u i) (B i)) :
    CubicJetBound x (fun y => ∑ i ∈ s, u i y) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (0 : A))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Local version of the product estimate, allowing the coefficient value to vanish. -/
theorem productNorm (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    {q : ℕ} (hq : q ≤ 2) :
    cubicJetNorm x (fun y => f y * g y) q ≤
      ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
        cubicJetNorm x f i * cubicJetNorm x g (q - i) := by
  obtain ⟨s, hfg, hs, hxs⟩ := mem_nhds_iff.mp
    ((hf.eventually (by simp)).and (hg.eventually (by simp)))
  have hq' : (q : ℕ∞ω) ≤ 2 := by exact_mod_cast hq
  have hh := norm_iteratedFDerivWithin_mul_le
    (fun y hy => (hfg hy).1.contDiffWithinAt)
    (fun y hy => (hfg hy).2.contDiffWithinAt) hs.uniqueDiffOn hxs hq'
  simpa only [cubicJetNorm, iteratedFDerivWithin_of_isOpen _ hs hxs] using hh

theorem mul (hf : CubicJetBound x f C) (hg : CubicJetBound x g D) :
    CubicJetBound x (fun y => f y * g y) (4 * C * D) := by
  refine ⟨hf.1.mul hg.1, fun q hq => (productNorm hf.1 hg.1 hq).trans ?_⟩
  have hb (i : ℕ) (hi : i ∈ Finset.range (q + 1)) :
      (q.choose i : ℝ) * cubicJetNorm x f i * cubicJetNorm x g (q - i) ≤
        (q.choose i : ℝ) * C * D := by
    have hi' := Finset.mem_range.mp hi
    have hfi := hf.2 i (by omega)
    have hgi := hg.2 (q - i) (by omega)
    gcongr
    · exact norm_nonneg _
    · exact mul_nonneg (Nat.cast_nonneg _) hf.nonneg
  refine (Finset.sum_le_sum hb).trans ?_
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hcases with rfl | rfl | rfl <;>
    norm_num [Finset.sum_range_succ, Nat.choose] <;>
    nlinarith [mul_nonneg hf.nonneg hg.nonneg]

end CubicJetBound

theorem cubic_norm_axis (i : Fin n) : ‖(axis i : E n)‖ = 1 := by
  simp [axis]

theorem cubic_d1_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {x : E n} {q : ℕ} (hf : ContDiffAt ℝ (q + 1) f x) (i : Fin n) :
    ContDiffAt ℝ q (d1 f i) x :=
  (ContinuousLinearMap.apply ℝ F (axis i)).contDiff.contDiffAt.comp x hf.fderiv_right_succ

theorem cubic_d1_jet_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {x : E n} {q : ℕ} (hf : ContDiffAt ℝ (q + 1) f x) (i : Fin n) :
    cubicJetNorm x (d1 f i) q ≤ cubicJetNorm x f (q + 1) := by
  change cubicJetNorm x (fun y => fderiv ℝ f y (axis i)) q ≤ cubicJetNorm x f (q + 1)
  simpa only [cubicJetNorm, cubic_norm_axis, one_mul, norm_iteratedFDeriv_fderiv] using
    (norm_iteratedFDeriv_clm_apply_const hf.fderiv_right_succ
      (c := (axis i : E n)) (le_refl (q : ℕ∞ω)))

/-- Inserting the direction of a first derivative into the last slot. -/
theorem cubic_d1_jet_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {x : E n} {q : ℕ} (hf : ContDiffAt ℝ (q + 1) f x)
    (i : Fin n) (v : Fin q → E n) :
    iteratedFDeriv ℝ q (d1 f i) x v =
      iteratedFDeriv ℝ (q + 1) f x (Fin.snoc v (axis i)) := by
  change iteratedFDeriv ℝ q ((ContinuousLinearMap.apply ℝ F (axis i)) ∘ fderiv ℝ f) x v = _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hf.fderiv_right_succ le_rfl,
    iteratedFDeriv_succ_apply_right]
  simp

end LocalCalderon.Thm21.Geom
