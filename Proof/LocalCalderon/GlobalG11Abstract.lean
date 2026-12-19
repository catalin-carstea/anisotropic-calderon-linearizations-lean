module

public import Mathlib

/-! # G11, step 1a: abstract a priori bound from injectivity and solvability (closed graph) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.G11

theorem abstract_bound {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H →L[ℂ] ℂ) (Λ : H → E →L[ℂ] ℂ)
    (hinj : ∀ a, (∀ b, B a b = 0) → a = 0)
    (hsurj : ∀ F, ∃ a, ∀ b, B a b = Λ b F) :
    ∃ C : ℝ, ∀ F a, (∀ b, B a b = Λ b F) → ‖a‖ ≤ C * ‖F‖ := by
  choose s hs using hsurj
  have uniq : ∀ F a, (∀ b, B a b = Λ b F) → a = s F := by
    intro F a h
    have : ∀ b, B (a - s F) b = 0 := by
      intro b; simp [h, hs F]
    exact sub_eq_zero.1 (hinj _ this)
  let S : E →ₗ[ℂ] H :=
    { toFun := s
      map_add' := fun F G => by
        symm; apply uniq; intro b
        simp [hs]
      map_smul' := fun c F => by
        symm; apply uniq; intro b
        simp [hs] }
  have hS : Continuous S := by
    refine LinearMap.continuous_of_isClosed_graph S ?_
    have : (S.graph : Set (E × H)) = ⋂ b, {p | B p.2 b = Λ b p.1} := by
      ext ⟨F, a⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h b; rw [h]; exact hs F b
      · intro h; exact uniq F a h
    rw [this]
    refine isClosed_iInter fun b => isClosed_eq ?_ ?_
    · exact (ContinuousLinearMap.apply ℂ ℂ b).continuous.comp (B.continuous.comp continuous_snd)
    · exact (Λ b).continuous.comp continuous_fst
  refine ⟨‖(⟨S, hS⟩ : E →L[ℂ] H)‖, fun F a h => ?_⟩
  rw [uniq F a h]
  exact (⟨S, hS⟩ : E →L[ℂ] H).le_opNorm F

end LocalCalderon.Global.G11
