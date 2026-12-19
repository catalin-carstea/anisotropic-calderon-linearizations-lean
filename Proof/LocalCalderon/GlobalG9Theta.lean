module

public import Proof.LocalCalderon.GlobalG9Cutoff
import Mathlib

/-! # G9, the smooth gluing weight

For an open `V` we construct `θ`, smooth on `V`, equal to `1` near `V ∩ {x₀ ≥ 0}` and vanishing near
every point of `V ∩ {x₀ < 0}` whose reflections leave `V`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n]

theorem exists_eps (V : Opens (E n)) :
    ∃ ε : E n → ℝ, Continuous ε ∧ ∀ z ∈ V, 0 < ε z ∧ Metric.ball z (ε z) ⊆ V := by
  by_cases hne : ((V : Set (E n))ᶜ).Nonempty
  · refine ⟨fun z => Metric.infDist z (V : Set (E n))ᶜ, Metric.continuous_infDist_pt _, fun z hz => ?_⟩
    refine ⟨?_, fun y hy => ?_⟩
    · exact ((isClosed_compl_iff.2 V.isOpen).notMem_iff_infDist_pos hne).1 (by simpa using hz)
    · by_contra hyV
      have := Metric.infDist_le_dist_of_mem (x := z) (show y ∈ (V : Set (E n))ᶜ from hyV)
      rw [Metric.mem_ball, dist_comm] at hy
      exact absurd hy (not_lt.2 this)
  · have : (V : Set (E n)) = univ := by
      rw [← compl_empty_iff]; exact not_nonempty_iff_eq_empty.1 hne
    exact ⟨fun _ => 1, continuous_const, fun z _ => ⟨one_pos, by rw [this]; exact subset_univ _⟩⟩

theorem norm_nrm_sub (s : ℝ) (x : E n) : ‖nrm s x - x‖ = |s - 1| * |x 0| := by
  have : nrm s x - x = ((s - 1) * x 0) • axis (0 : Fin n) := by rw [nrm_apply]; abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_mul]
  simp [axis]

theorem seeleyL_le_two (j : Fin 2) : seeleyL j ≤ 2 := by
  fin_cases j <;> simp [seeleyL]

theorem exists_theta (V : Opens (E n)) :
    ∃ θ : E n → ℝ, ContDiffOn ℝ ∞ θ V ∧
      (∀ x ∈ V, 0 ≤ x 0 → ∃ r > 0, Metric.ball x r ⊆ V ∧ ∀ z ∈ Metric.ball x r, θ z = 1) ∧
      (∀ x ∈ V, x 0 < 0 → (∀ j, nrm (-seeleyL j) x ∈ V) ∨
        ∃ r > 0, Metric.ball x r ⊆ V ∧ ∀ z ∈ Metric.ball x r, θ z = 0) := by
  obtain ⟨ε, hε, hεV⟩ := exists_eps V
  have hcoord : Continuous fun x : E n => x 0 := (EuclideanSpace.proj (0 : Fin n)).continuous
  -- the open sets `P` (where `f₁ > 0`) and `N` (where `f₂ > 0`)
  let P : Set (E n) := {z | z ∈ V ∧ -ε z / 4 < z 0}
  let N : Set (E n) := {z | z ∈ V ∧ z 0 < -ε z / 6}
  have hP : IsOpen P := V.isOpen.inter (isOpen_lt (by fun_prop) hcoord)
  have hN : IsOpen N := V.isOpen.inter (isOpen_lt hcoord (by fun_prop))
  obtain ⟨f₁, hf₁s, hf₁, hf₁r⟩ := hP.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨f₂, hf₂s, hf₂, hf₂r⟩ := hN.exists_contDiff_support_eq (n := ⊤)
  have hf₁nn : ∀ z, 0 ≤ f₁ z := fun z => (hf₁r ⟨z, rfl⟩).1
  have hf₂nn : ∀ z, 0 ≤ f₂ z := fun z => (hf₂r ⟨z, rfl⟩).1
  have hf₁pos : ∀ z, z ∈ P → 0 < f₁ z := fun z hz =>
    lt_of_le_of_ne (hf₁nn z) (Ne.symm (by rw [← Function.mem_support, hf₁s]; exact hz))
  have hf₁zero : ∀ z, z ∉ P → f₁ z = 0 := fun z hz => by
    by_contra h; exact hz (by rw [← hf₁s]; exact h)
  have hf₂pos : ∀ z, z ∈ N → 0 < f₂ z := fun z hz =>
    lt_of_le_of_ne (hf₂nn z) (Ne.symm (by rw [← Function.mem_support, hf₂s]; exact hz))
  have hf₂zero : ∀ z, z ∉ N → f₂ z = 0 := fun z hz => by
    by_contra h; exact hz (by rw [← hf₂s]; exact h)
  have hsum : ∀ z ∈ V, f₁ z + f₂ z ≠ 0 := by
    intro z hz
    by_cases hzP : -ε z / 4 < z 0
    · exact (add_pos_of_pos_of_nonneg (hf₁pos z ⟨hz, hzP⟩) (hf₂nn z)).ne'
    · have : z 0 < -ε z / 6 := by
        have := (hεV z hz).1
        push Not at hzP
        linarith
      exact (add_pos_of_nonneg_of_pos (hf₁nn z) (hf₂pos z ⟨hz, this⟩)).ne'
  refine ⟨fun z => f₁ z / (f₁ z + f₂ z), ?_, ?_, ?_⟩
  · exact (hf₁.contDiffOn).div (hf₁.add hf₂).contDiffOn hsum
  · intro x hx hx0
    let Y : Set (E n) := {z | z ∈ V ∧ -ε z / 6 < z 0}
    have hY : IsOpen Y := V.isOpen.inter (isOpen_lt (by fun_prop) hcoord)
    have hxY : x ∈ Y := ⟨hx, by have := (hεV x hx).1; linarith⟩
    obtain ⟨r, hr, hrY⟩ := Metric.isOpen_iff.1 hY x hxY
    refine ⟨r, hr, fun z hz => (hrY hz).1, fun z hz => ?_⟩
    obtain ⟨hzV, hzy⟩ := hrY hz
    have hzP : z ∈ P := ⟨hzV, by have := (hεV z hzV).1; linarith⟩
    have hzN : z ∉ N := fun h => by have := h.2; linarith
    simp only [hf₂zero z hzN, add_zero]
    exact div_self (hf₁pos z hzP).ne'
  · intro x hx hx0
    by_cases hv : -ε x / 3 < x 0
    · left
      intro j
      have hεx := hεV x hx
      refine hεx.2 ?_
      rw [Metric.mem_ball, dist_eq_norm, norm_nrm_sub, abs_of_neg hx0]
      have hj := seeleyL_le_two j
      have hj0 := seeleyL_pos j
      rw [abs_of_neg (by linarith)]
      nlinarith [hεx.1]
    · right
      push Not at hv
      let Z : Set (E n) := {z | z ∈ V ∧ z 0 < -ε z / 4}
      have hZ : IsOpen Z := V.isOpen.inter (isOpen_lt hcoord (by fun_prop))
      have hxZ : x ∈ Z := ⟨hx, by have := (hεV x hx).1; linarith⟩
      obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 hZ x hxZ
      refine ⟨r, hr, fun z hz => (hrZ hz).1, fun z hz => ?_⟩
      have hzP : z ∉ P := fun h => by have := (hrZ hz).2; have := h.2; linarith
      simp [hf₁zero z hzP]

end LocalCalderon.G9
