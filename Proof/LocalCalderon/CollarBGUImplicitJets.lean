module

public import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open Filter Finset
open scoped ContDiff Topology
variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Estimate the highest jet in an implicit relation by isolating the
single-block term in Faà di Bruno's formula. -/
theorem norm_iteratedFDeriv_of_implicit_relation
    {f : Y → Z} {g : X → Y} {a : X → Z} {x : X} {m : ℕ} (hm : 0 < m)
    (hf : ContDiffAt ℝ ∞ f (g x)) (hg : ContDiffAt ℝ ∞ g x)
    (he : f ∘ g =ᶠ[𝓝 x] a) (L : Z →L[ℝ] Y)
    (hL : L.comp (fderiv ℝ f (g x)) = ContinuousLinearMap.id ℝ Y)
    (B C : ℕ → ℝ)
    (hB : ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ B j)
    (hC : ∀ j, 1 ≤ j → j < m → ‖iteratedFDeriv ℝ j g x‖ ≤ C j) :
    ‖iteratedFDeriv ℝ m g x‖ ≤ ‖L‖ *
      (‖iteratedFDeriv ℝ m a x‖ +
        ∑ c ∈ Finset.univ.erase (OrderedFinpartition.single m hm),
          B c.length * ∏ i : Fin c.length, C (c.partSize i)) := by
  classical
  let q := ftaylorSeries ℝ f (g x)
  let p := ftaylorSeries ℝ g x
  let c₀ := OrderedFinpartition.single m hm
  let R := ∑ c ∈ Finset.univ.erase c₀, q.compAlongOrderedFinpartition p c
  have hcomp : iteratedFDeriv ℝ m a x = q.taylorComp p m := by
    rw [← (he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds, iteratedFDeriv_comp hf hg (by simp)]
  have hsplit : q.taylorComp p m =
      (fderiv ℝ f (g x)).compContinuousMultilinearMap (p m) + R := by
    rw [FormalMultilinearSeries.taylorComp, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
    simp only [c₀, FormalMultilinearSeries.compAlongOrderedFinpartition_single, q,
      ftaylorSeries, TauCeti.continuousMultilinearCurryFin1_iteratedFDeriv_one, R]
  have hmain : p m = L.compContinuousMultilinearMap (iteratedFDeriv ℝ m a x - R) := by
    rw [hcomp, hsplit, add_sub_cancel_right]
    apply ContinuousMultilinearMap.ext
    intro v
    exact (DFunLike.congr_fun hL (p m v)).symm
  have hR : ‖R‖ ≤
      ∑ c ∈ Finset.univ.erase c₀, B c.length * ∏ i : Fin c.length, C (c.partSize i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
    have hne : c ≠ OrderedFinpartition.single m hm := (Finset.mem_erase.mp hc).1
    have hb := hB c.length (c.length_pos hm) c.length_le
    have hp i := hC (c.partSize i) (c.partSize_pos i) (c.partSize_lt_of_ne_single hm hne i)
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    apply mul_le_mul hb (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hp i))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans hb)
  change ‖p m‖ ≤ _
  rw [hmain]
  exact (L.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl hR)) (norm_nonneg _))

/-- Bounds for the positive jets of an implicit inverse depend only on the left
inverse bound and the positive derivative bounds for the two maps in the relation. -/
theorem exists_positive_implicit_jet_bounds (M : ℝ) (hM : 0 ≤ M) (B D : ℕ → ℝ)
    (hB₀ : ∀ j, 0 ≤ B j) (hD₀ : ∀ j, 0 ≤ D j) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ {f : Y → Z} {g : X → Y} {a : X → Z} {x : X},
        ContDiffAt ℝ ∞ f (g x) → ContDiffAt ℝ ∞ g x →
        f ∘ g =ᶠ[𝓝 x] a →
        ∀ L : Z →L[ℝ] Y, L.comp (fderiv ℝ f (g x)) = ContinuousLinearMap.id ℝ Y →
        ‖L‖ ≤ M →
        (∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ B j) →
        (∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j a x‖ ≤ D j) →
        ∀ j, 1 ≤ j → ‖iteratedFDeriv ℝ j g x‖ ≤ C j := by
  classical
  have H (j : ℕ) : ∃ C ≥ (0 : ℝ),
      ∀ {f : Y → Z} {g : X → Y} {a : X → Z} {x : X},
        ContDiffAt ℝ ∞ f (g x) → ContDiffAt ℝ ∞ g x →
        f ∘ g =ᶠ[𝓝 x] a →
        ∀ L : Z →L[ℝ] Y, L.comp (fderiv ℝ f (g x)) = ContinuousLinearMap.id ℝ Y →
        ‖L‖ ≤ M →
        (∀ k, 1 ≤ k → ‖iteratedFDeriv ℝ k f (g x)‖ ≤ B k) →
        (∀ k, 1 ≤ k → ‖iteratedFDeriv ℝ k a x‖ ≤ D k) →
        1 ≤ j → ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ h => (Nat.not_succ_le_zero _ h).elim⟩
      let C : ℕ → ℝ := fun k => if hk : k < j then (ih k hk).choose else 0
      have hC₀ (k : ℕ) : 0 ≤ C k := by
        by_cases hk : k < j
        · simpa only [C, dite_eq_left hk] using (ih k hk).choose_spec.1
        · simp [C, hk]
      let T := ∑ c ∈ Finset.univ.erase (OrderedFinpartition.single j hj),
        B c.length * ∏ i : Fin c.length, C (c.partSize i)
      have hT : 0 ≤ T := Finset.sum_nonneg fun c _ => mul_nonneg (hB₀ _)
        (Finset.prod_nonneg fun i _ => hC₀ (c.partSize i))
      refine ⟨M * (D j + T), mul_nonneg hM (add_nonneg (hD₀ _) hT), ?_⟩
      intro f g a x hf hg he L hL hLM hB hD _
      have hC k (hk : 1 ≤ k) (hkj : k < j) : ‖iteratedFDeriv ℝ k g x‖ ≤ C k := by
        simpa only [C, dite_eq_left hkj] using (ih k hkj).choose_spec.2 hf hg he L hL hLM hB hD hk
      refine (norm_iteratedFDeriv_of_implicit_relation hj hf hg he L hL B C
        (fun k hk _ => hB k hk) hC).trans ?_
      exact mul_le_mul hLM (add_le_add (hD j hj) le_rfl) (add_nonneg (norm_nonneg _) hT) hM
  choose C hC h using H
  refine ⟨C, hC, ?_⟩
  intro f g a x hf hg he L hL hLM hB hD j hj
  exact h j hf hg he L hL hLM hB hD hj

end LocalCalderon.Thm21.Geom.BG
