module

public import Proof.LocalCalderon.Thm21LeavesRadius
public import Proof.LocalCalderon.Geometry
import Mathlib

/-! Leaf D3 of the Theorem 2.1 design: the least admissible scale (TeX 897–917).
The statement of the design file is false for `p < 0` (see `scale_choice` docstring), so a
hypothesis `0 ≤ p` is added. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology

namespace LocalCalderon.Thm21

namespace ScaleChoiceAux

/-- Regularized `w`: `w₀ = t₊`. -/
def w0 (u s : ℝ) : ℝ := if s = 0 then max u 0 else wS s u

theorem rS_eq (m : ℕ) (u s : ℝ) : rS m s u = w0 u s ^ m := by
  unfold rS w0; split_ifs <;> rfl

theorem w0_bounds (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    max u 0 ≤ w0 u s ∧ w0 u s ≤ max u 0 + s * Real.log 2 := by
  rcases hs.eq_or_lt with h | h
  · subst h; simp [w0]
  have hne : s ≠ 0 := h.ne'
  simp only [w0, hne, if_false]
  refine ⟨max_le (RadiusAux.le_wS s u h) (RadiusAux.wS_pos s u h).le, ?_⟩
  unfold wS
  have h1 : 1 + Real.exp (u / s) ≤ 2 * Real.exp (max (u / s) 0) := by
    rcases le_total (u / s) 0 with h2 | h2
    · rw [max_eq_right h2]
      have := Real.exp_le_one_iff.2 h2
      simp; linarith
    · rw [max_eq_left h2]
      have := Real.one_le_exp h2
      linarith
  have h3 : Real.log (1 + Real.exp (u / s)) ≤ Real.log 2 + max (u / s) 0 := by
    calc _ ≤ Real.log (2 * Real.exp (max (u / s) 0)) :=
          Real.log_le_log (by positivity) h1
      _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have h4 : s * max (u / s) 0 = max u 0 := by
    rw [mul_max_of_nonneg _ _ h.le]; simp [mul_div_cancel₀ _ hne]
  calc s * Real.log (1 + Real.exp (u / s)) ≤ s * (Real.log 2 + max (u / s) 0) :=
        mul_le_mul_of_nonneg_left h3 h.le
    _ = _ := by rw [mul_add, h4]; ring

theorem continuousOn_w0 (u : ℝ) : ContinuousOn (w0 u) (Icc 0 1) := by
  intro s hs
  rcases hs.1.eq_or_lt with h | h
  · subst h
    have hv : w0 u 0 = max u 0 := by simp [w0]
    rw [ContinuousWithinAt, hv]
    have hlim : Tendsto (fun s : ℝ => max u 0 + s * Real.log 2) (𝓝[Icc 0 1] 0)
        (𝓝 (max u 0)) := by
      have : Tendsto (fun s : ℝ => max u 0 + s * Real.log 2) (𝓝 0) (𝓝 (max u 0 + 0 * Real.log 2)) :=
        (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact eventually_nhdsWithin_of_forall fun s hs => (w0_bounds u hs.1).1
    · exact eventually_nhdsWithin_of_forall fun s hs => (w0_bounds u hs.1).2
  · have hat : ContinuousAt (w0 u) s := by
      have hev : w0 u =ᶠ[𝓝 s] fun s => s * Real.log (1 + Real.exp (u / s)) := by
        filter_upwards [lt_mem_nhds h] with x hx
        simp [w0, hx.ne', wS]
      refine ContinuousAt.congr ?_ hev.symm
      have hs0 : s ≠ 0 := h.ne'
      have hpos : (1 + Real.exp (u / s)) ≠ 0 := by positivity
      exact continuousAt_id.mul ((ContinuousAt.log (by fun_prop (disch := exact hs0)) hpos))
    exact hat.continuousWithinAt

theorem continuousOn_rpow (m : ℕ) (p : ℝ) (hp : 0 ≤ p) (u : ℝ) :
    ContinuousOn (fun s => rS m s u ^ p) (Icc 0 1) := by
  rcases hp.eq_or_lt with h | h
  · subst h; simp only [Real.rpow_zero]; exact continuousOn_const
  · have hc : ContinuousOn (fun s => rS m s u) (Icc 0 1) := by
      simp_rw [rS_eq]; exact (continuousOn_w0 u).pow m
    exact hc.rpow_const fun _ _ => Or.inr h.le

end ScaleChoiceAux

/-- D3. (scalechoice), TeX 897–917: the least admissible `s` exists.  The hypothesis `0 ≤ p`
is needed: for `p < 0`, `m ≥ 1`, `Y = {y₀}`, `t = -1`, `Jsz = 1` every `s ∈ (0,1]` is admissible
but `s = 0` is not (`0 ^ p = 0`), so there is no least admissible scale. -/
theorem scale_choice {n : ℕ} (m : ℕ) (p : ℝ) (hp : 0 ≤ p) (Y : Set (E n)) (hY : IsCompact Y)
    (t : E n → ℝ) (ht : ContinuousOn t Y) (Jsz : E n → ℝ) (hJ : ContinuousOn Jsz Y)
    (hne : ∀ y ∈ Y, Jsz y ≤ rS m 1 (t y) ^ p) :
    ∃ s ∈ Icc (0 : ℝ) 1, (∀ y ∈ Y, Jsz y ≤ rS m s (t y) ^ p) ∧
      ∀ s' ∈ Icc (0 : ℝ) 1, (∀ y ∈ Y, Jsz y ≤ rS m s' (t y) ^ p) → s ≤ s' := by
  set A : Set ℝ := Icc 0 1 ∩ ⋂ y ∈ Y,
    (Icc (0 : ℝ) 1 ∩ (fun s => rS m s (t y) ^ p) ⁻¹' Ici (Jsz y)) with hA
  have hAc : IsClosed A :=
    isClosed_Icc.inter (isClosed_biInter fun y _ =>
      (ScaleChoiceAux.continuousOn_rpow m p hp (t y)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici)
  have hmem : ∀ s, s ∈ A ↔ s ∈ Icc (0 : ℝ) 1 ∧ ∀ y ∈ Y, Jsz y ≤ rS m s (t y) ^ p := by
    intro s
    simp only [hA, mem_inter_iff, mem_iInter, mem_preimage, mem_Ici]
    exact ⟨fun h => ⟨h.1, fun y hy => (h.2 y hy).2⟩, fun h => ⟨h.1, fun y hy => ⟨h.1, h.2 y hy⟩⟩⟩
  have h1 : (1 : ℝ) ∈ A := (hmem 1).2 ⟨⟨zero_le_one, le_rfl⟩, hne⟩
  have hbdd : BddBelow A := ⟨0, fun s hs => ((hmem s).1 hs).1.1⟩
  have hs := hAc.csInf_mem ⟨1, h1⟩ hbdd
  obtain ⟨hI, hadm⟩ := (hmem _).1 hs
  exact ⟨_, hI, hadm, fun s' hs' had => csInf_le hbdd ((hmem s').2 ⟨hs', had⟩)⟩

end LocalCalderon.Thm21
