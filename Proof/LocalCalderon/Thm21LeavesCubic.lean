module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! Leaf B.2 core of the Theorem 2.1 design: third derivatives of a conformal Killing field
vanish at the symbol level in dimension `n ≥ 3` (TeX 2826–2858). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open Set

variable {n : ℕ}

theorem exists_ne_ne_fin (hn : 3 ≤ n) (a b : Fin n) : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  by_contra h
  push_neg at h
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ {a, b} := by
    intro c _
    by_cases hca : c = a
    · simp [hca]
    · simp [h c hca]
  have := Finset.card_le_card hsub
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have h2 : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  omega

/-- B.2 core (Lemma `lem_cubic`, TeX 2826–2858) at a point with frozen Euclidean metric:
third derivatives `T k a b c = ∂ₐ∂_b∂_c Zₖ` (symmetric in `a b c`) whose image under the
principal part of `∂²𝒦_I` vanishes are zero, for `n ≥ 3`. -/
theorem lem_cubic_core (hn : 3 ≤ n) (T : Fin n → Fin n → Fin n → Fin n → ℂ)
    (hsym : ∀ k a b c, T k a b c = T k b a c ∧ T k a b c = T k a c b)
    (hK : ∀ a b i j, T j i a b + T i j a b -
      (if i = j then (2 / n : ℂ) * ∑ k, T k k a b else 0) = 0) :
    T = 0 := by
  have s12 : ∀ k a b c, T k a b c = T k b a c := fun k a b c => (hsym k a b c).1
  have s23 : ∀ k a b c, T k a b c = T k a c b := fun k a b c => (hsym k a b c).2
  have H1 : ∀ i j a b, i ≠ j → T j i a b = - T i j a b := by
    intro i j a b hij
    have := hK a b i j
    rw [if_neg hij] at this
    linear_combination this
  have hn0 : (n : ℂ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have H2 : ∀ i a b, T i i a b = (∑ k, T k k a b) / n := by
    intro i a b
    have := hK a b i i
    rw [if_pos rfl] at this
    field_simp
    field_simp at this
    linear_combination this / 2
  have H2' : ∀ i j a b, T i i a b = T j j a b := fun i j a b => by rw [H2 i, H2 j]
  have L1 : ∀ j i a b, i ≠ j → a ≠ i → a ≠ j → T j i a b = 0 := by
    intro j i a b hij hai haj
    have e1 : T j i a b = - T i a b j := by
      rw [H1 i j a b hij, s12 i j a b, s23 i a j b]
    have e2 : T i a b j = - T a i b j := H1 a i b j hai
    have e3 : T a i b j = T a j i b := by
      rw [s23 a i b j, s12 a i j b]
    have e4 : T a j i b = - T j a i b := H1 j a i b haj.symm
    have e5 : T j a i b = T j i a b := s12 j a i b
    linear_combination (e1 - e2 + e3 + e4 - e5) / 2
  have hoff : ∀ i a b, a ≠ b → T i i a b = 0 := by
    intro i a b hab
    obtain ⟨c, hca, hcb⟩ := exists_ne_ne_fin hn a b
    rw [H2' i c]
    have : T c c a b = T c a b c := by rw [s12 c c a b, s23 c a c b]
    rw [this]
    exact L1 c a b c hca.symm hab.symm hcb.symm
  have hd : ∀ a i, a ≠ i → T a a a a = - T i i i i := by
    intro a i hai
    have e1 : T i i a a = T a a a a := H2' i a a a
    have e2 : T a a i i = T i i i i := H2' a i i i
    have e3 : T i i a a = - T a a i i := by
      rw [s12 i i a a]
      have := H1 a i i a hai
      rw [this]
      congr 1
      rw [s23 a i i a, s12 a i a i]
    rw [← e1, e3, e2]
  have hd0 : ∀ a, T a a a a = 0 := by
    intro a
    obtain ⟨b, hba, _⟩ := exists_ne_ne_fin hn a a
    obtain ⟨c, hca, hcb⟩ := exists_ne_ne_fin hn a b
    have h1 := hd a b hba.symm
    have h2 := hd b c hcb.symm
    have h3 := hd a c hca.symm
    linear_combination (h1 + h3 - h2) / 2
  have hdiag : ∀ i a b, T i i a b = 0 := by
    intro i a b
    by_cases hab : a = b
    · subst hab
      rw [H2' i a, hd0]
    · exact hoff i a b hab
  funext p q r s
  simp only [Pi.zero_apply]
  by_cases hqp : q = p
  · subst hqp; exact hdiag q r s
  by_cases hrp : r = p
  · subst hrp; rw [s12 r q r s]; exact hdiag r q s
  by_cases hsp : s = p
  · subst hsp; rw [s23 s q r s, s12 s q s r]; exact hdiag s q r
  by_cases hqr : q = r
  · subst hqr
    by_cases hsq : s = q
    · subst hsq
      rw [H1 s p s s hqp, s12 s p s s, hdiag s p s]
      simp
    · rw [s23 p q q s]
      exact L1 p q s q hqp hsq hsp
  · exact L1 p q r s hqp (fun h => hqr h.symm) hrp

end LocalCalderon.Thm21
