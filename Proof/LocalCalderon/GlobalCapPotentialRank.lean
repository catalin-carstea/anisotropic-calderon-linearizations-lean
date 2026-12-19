module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.CapPotential
open Set Polynomial

/-- The same real affine combination makes two different matrix pencils nonsingular. -/
theorem common_nonsingular {V : Type*} [AddCommGroup V] [Module ℝ V] {k l : ℕ}
    (F : V →ₗ[ℝ] Matrix (Fin k) (Fin k) ℂ)
    (G : V →ₗ[ℝ] Matrix (Fin l) (Fin l) ℂ)
    (a b : V) (ha : (F a).det ≠ 0) (hb : (G b).det ≠ 0) :
    ∃ t : ℝ, (F (a + t • (b - a))).det ≠ 0 ∧ (G (a + t • (b - a))).det ≠ 0 := by
  let pencil {d : ℕ} (L : V →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ[X] :=
    fun i j => C (L a i j) + X * C (L (b - a) i j)
  have he {d : ℕ} (L : V →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
      (pencil L).det.eval (t : ℂ) = (L (a + t • (b - a))).det := by
    change evalRingHom (t : ℂ) (pencil L).det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (C (L a i j) + X * C (L (b - a) i j)).eval (t : ℂ) = _
    simp [Complex.real_smul]
  have hp : (pencil F).det ≠ 0 := by
    intro h
    apply ha
    simpa [h] using (he F 0).symm
  have hq : (pencil G).det ≠ 0 := by
    intro h
    apply hb
    simpa [h] using (he G 1).symm
  let Z : Set ℂ := {z | (pencil F).det.IsRoot z} ∪ {z | (pencil G).det.IsRoot z}
  have hf : Z.Finite := (finite_setOfPred_isRoot hp).union (finite_setOfPred_isRoot hq)
  have ht := hf.preimage Complex.ofReal_injective.injOn
  obtain ⟨t, ht⟩ := ht.exists_notMem
  refine ⟨t, ?_, ?_⟩
  · rw [← he]
    exact fun h => ht (Or.inl h)
  · rw [← he]
    exact fun h => ht (Or.inr h)


/-- Every open box admits a nonsingular tuple when the evaluations in each open set span. -/
theorem dense_nonsingular_evaluations {X : Type*} [TopologicalSpace X] {k : ℕ}
    (f : X → Fin k → ℂ)
    (hf : ∀ W : Set X, IsOpen W → W.Nonempty → Submodule.span ℂ (f '' W) = ⊤) :
    Dense {p : Fin k → X | Matrix.det (Matrix.of fun i j => f (p i) j) ≠ 0} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨p, hp⟩ := hUne
  obtain ⟨W, hW, hsub⟩ := isOpen_pi_iff'.mp hU p hp
  let T (v : Fin k → Fin k → ℂ) := Matrix.det (fun i j => v i j)
  have aux (s : Finset (Fin k)) :
      ∃ v : Fin k → Fin k → ℂ, T v ≠ 0 ∧ ∀ i ∈ s, v i ∈ f '' W i := by
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨(1 : Matrix (Fin k) (Fin k) ℂ), ?_, by simp⟩
        change (1 : Matrix (Fin k) (Fin k) ℂ).det ≠ 0
        simp
    | insert i s hi ih =>
        obtain ⟨v, hv, hvs⟩ := ih
        let L : (Fin k → ℂ) →ₗ[ℂ] ℂ :=
          Matrix.detRowAlternating.toMultilinearMap.toLinearMap v i
        have hL (w : Fin k → ℂ) : L w = T (Function.update v i w) := rfl
        have hne : ∃ w ∈ f '' W i, L w ≠ 0 := by
          by_contra! hn
          have hle : Submodule.span ℂ (f '' W i) ≤ LinearMap.ker L :=
            Submodule.span_le.mpr fun w hw => LinearMap.mem_ker.mpr (hn w hw)
          rw [hf _ (hW i).1 ⟨p i, (hW i).2⟩] at hle
          have hz := LinearMap.mem_ker.mp (hle (Submodule.mem_top (x := v i)))
          exact hv (by simpa [hL, Function.update_eq_self] using hz)
        obtain ⟨w, hw, hn⟩ := hne
        refine ⟨Function.update v i w, by rwa [← hL], fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hw
        · have hji : j ≠ i := fun h => hi (h ▸ hj)
          simpa [Function.update_of_ne hji] using hvs j hj
  obtain ⟨v, hv, hvs⟩ := aux Finset.univ
  choose x hx hxv using fun i => hvs i (Finset.mem_univ i)
  refine ⟨x, hsub (fun i _ => hx i), ?_⟩
  change T (fun i => f (x i)) ≠ 0
  rw [show (fun i => f (x i)) = v from funext hxv]
  exact hv

/-- Both bases can be evaluated at one tuple of points. -/
theorem simultaneous_nonsingular_evaluations {X : Type*} [TopologicalSpace X] [Nonempty X] {k : ℕ}
    (f h : X → Fin k → ℂ) (hfc : Continuous f)
    (hf : ∀ W : Set X, IsOpen W → W.Nonempty → Submodule.span ℂ (f '' W) = ⊤)
    (hh : ∀ W : Set X, IsOpen W → W.Nonempty → Submodule.span ℂ (h '' W) = ⊤) :
    ∃ p : Fin k → X, Matrix.det (Matrix.of fun i j => f (p i) j) ≠ 0 ∧
      Matrix.det (Matrix.of fun i j => h (p i) j) ≠ 0 := by
  have hco : Continuous (fun p : Fin k → X => Matrix.det (Matrix.of fun i j => f (p i) j)) := by
    simp only [Matrix.det_apply, Matrix.of_apply]
    fun_prop
  have hd := (dense_nonsingular_evaluations f hf).inter_of_isOpen_left
    (dense_nonsingular_evaluations h hh) (isOpen_ne_fun hco continuous_const)
  exact hd.nonempty

end LocalCalderon.Global.CapPotential

#print axioms LocalCalderon.Global.CapPotential.common_nonsingular
#print axioms LocalCalderon.Global.CapPotential.simultaneous_nonsingular_evaluations
