module

public import Proof.LocalCalderon.CollarBGUImplicitJets
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open Filter Set
open scoped ContDiff Topology
universe u
variable {X Y T : Type u}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [TopologicalSpace T] [CompactSpace T]

/-- Postcomposition on continuous paths. -/
def pathPostcomp (f : X → Y) (p : C(T, X)) : C(T, Y) :=
  ContinuousMap.mkD (f ∘ p) 0

theorem pathPostcomp_contDiffAt {f : X → Y} {p : C(T, X)} {s : Set X}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hp : ∀ t, p t ∈ s) :
    ContDiffAt ℝ ∞ (pathPostcomp f) p :=
  ContinuousMap.contDiffAt_mkD_comp ⊤ hs hf hp 0

/-- The operator norm of each jet of postcomposition on path space is
bounded by the supremum of the corresponding jet of the field on the path. -/
theorem norm_iteratedFDeriv_pathPostcomp_le {f : X → Y} (hf : ContDiff ℝ ∞ f)
    (p : C(T, X)) (j : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ t, ‖iteratedFDeriv ℝ j f (p t)‖ ≤ A) :
    ‖iteratedFDeriv ℝ j (pathPostcomp f) p‖ ≤ A := by
  apply ContinuousMultilinearMap.opNorm_le_bound hA
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg hA (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro t
  let E := ContinuousMap.evalCLM ℝ t (M := X)
  let F := ContinuousMap.evalCLM ℝ t (M := Y)
  have hEq : F ∘ pathPostcomp f = f ∘ E := by
    funext v
    change ContinuousMap.mkD (f ∘ v) 0 t = f (v t)
    rw [ContinuousMap.mkD_of_continuous (hf.continuous.comp v.continuous)]
    rfl
  have he : iteratedFDeriv ℝ j (F ∘ pathPostcomp f) p u =
      (iteratedFDeriv ℝ j (pathPostcomp f) p u) t := by
    rw [F.iteratedFDeriv_comp_left
      (pathPostcomp_contDiffAt isOpen_univ hf.contDiffOn (fun _ => trivial)) (by simp)]
    rfl
  rw [← he, hEq, E.iteratedFDeriv_comp_right hf p (by simp)]
  change ‖iteratedFDeriv ℝ j f (p t) (fun i => u i t)‖ ≤ _
  exact ((iteratedFDeriv ℝ j f (p t)).le_opNorm _).trans
    (mul_le_mul (hb t) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (u i).norm_coe_le_norm t)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) hA)

end LocalCalderon.Thm21.Geom.BG
