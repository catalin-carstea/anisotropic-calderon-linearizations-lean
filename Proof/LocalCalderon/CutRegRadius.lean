module

public import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CutRegScalar
import Mathlib

/-! # Cut regularity: jets of the radius `r = r_s(t)` on the collar -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.CutReg
open LocalCalderon.Thm21 Set Filter
open scoped ContDiff Topology
variable {n : ℕ}

theorem t_le_of_mem_Y (C : Collar n) {y : E n} (hy : y ∈ C.Y) : C.t y ≤ 1 / 16 := by
  have hy' := hy
  rw [C.Y_def] at hy'
  have hψ := hy'.2.2
  rw [abs_le] at hψ
  simp only [Collar.t]
  linarith [C.t₀_pos, C.t₀_small]

theorem r_eq_comp (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) :
    C.r m s = (fun τ => wS s τ ^ m) ∘ C.t := by
  funext x; exact BG.Collar_r_eq C hs x

theorem t_contDiffOn (C : Collar n) : ContDiffOn ℝ ∞ C.t (C.Ωc : Set (E n)) :=
  C.ψ_smooth.sub contDiffOn_const

theorem r_contDiffOn (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ ∞ (C.r m s) (C.Ωc : Set (E n)) := by
  rw [r_eq_comp C hs]
  exact (contDiff_wS_pow hs m).comp_contDiffOn (t_contDiffOn C)

theorem Y_sub_Ωc (C : Collar n) : C.Y ⊆ (C.Ωc : Set (E n)) := by
  intro y hy; rw [C.Y_def] at hy; exact hy.1

theorem r_le_W0pow (C : Collar n) {m : ℕ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n}
    (hy : y ∈ C.Y) : C.r m s y ≤ BG.W0 ^ m := by
  rw [BG.Collar_r_eq C hs.1]
  exact pow_le_pow_left₀ (RadiusAux.wS_pos s _ hs.1).le (BG.wS_le_W0 hs.1 hs.2 (t_le_of_mem_Y C hy)) m

/-- Uniform bound for `m W0^(m-1)`. -/
theorem exists_mW0_bound : ∃ M : ℝ, 0 < M ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) * BG.W0 ^ (m - 1) ≤ M := by
  have hW0 := BG.W0_pos
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := BG.W0)
    (by rw [abs_of_pos hW0]; exact BG.W0_lt_one)
  obtain ⟨M₀, hM₀⟩ := ht.bddAbove_range
  refine ⟨max (M₀ / BG.W0) 1, lt_max_of_lt_right one_pos, fun m hm => ?_⟩
  have h1 : (m : ℝ) ^ 1 * BG.W0 ^ m ≤ M₀ := hM₀ ⟨m, rfl⟩
  have h2 : (m : ℝ) * BG.W0 ^ (m - 1) = (m : ℝ) ^ 1 * BG.W0 ^ m / BG.W0 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [h2]
  exact (div_le_div_of_nonneg_right h1 hW0.le).trans (le_max_left _ _)


/-- Jets of the radius: `‖D^i r(y)‖ ≤ C₁^i / r(y)^(i-1)`, uniformly. -/
theorem radius_jets (K : ℕ → ℝ) (N : ℕ) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : Collar n, C.Bounded K →
    ∀ m : ℕ, 1 ≤ m → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ C.Y, ∀ i : ℕ, 1 ≤ i → i ≤ N →
      ‖iteratedFDeriv ℝ i (C.r m s) y‖ ≤ C₁ ^ i / C.r m s y ^ (i - 1) := by
  obtain ⟨c, hc0, hc⟩ := pow_jets
  obtain ⟨M, hM, hMb⟩ := exists_mW0_bound
  let D : ℝ := 1 + ∑ i ∈ Finset.range (N + 1), |K i|
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ Finset.range (N + 1), |K i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    simp only [D]; linarith
  let A : ℝ := (N.factorial : ℝ) * (1 + ∑ i ∈ Finset.range (N + 1), c i)
  have hcs : 0 ≤ ∑ i ∈ Finset.range (N + 1), c i := Finset.sum_nonneg fun i _ => hc0 i
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
    simp only [A]; nlinarith
  refine ⟨A * D * M, by positivity, ?_⟩
  intro C hC m hm s hs y hy i hi1 hiN
  have hy' := Y_sub_Ωc C hy
  have hW0 := BG.W0_pos
  set f₀ := wS s (C.t y) with hf₀
  have hfpos : 0 < f₀ := RadiusAux.wS_pos s _ hs.1
  have hfW : f₀ ≤ BG.W0 := BG.wS_le_W0 hs.1 hs.2 (t_le_of_mem_Y C hy)
  have hf1 : f₀ ≤ 1 := hfW.trans BG.W0_lt_one.le
  have hr : C.r m s y = f₀ ^ m := BG.Collar_r_eq C hs.1 y
  have hrpos : 0 < f₀ ^ m := pow_pos hfpos m
  have hdiff : ContDiffOn ℝ ∞ C.t (C.Ωc : Set (E n)) := t_contDiffOn C
  have hopen := C.Ωc.isOpen
  -- bound on the outer derivatives
  have hCb : ∀ j, j ≤ i → ‖iteratedFDerivWithin ℝ j (fun τ => wS s τ ^ m) univ (C.t y)‖ ≤
      (∑ l ∈ Finset.range (N + 1), c l) * (m : ℝ) ^ i * f₀ ^ ((m : ℤ) - i) := by
    intro j hj
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine (hc j m s hs.1 (C.t y)).trans ?_
    have hcj : c j ≤ ∑ l ∈ Finset.range (N + 1), c l :=
      Finset.single_le_sum (fun l _ => hc0 l) (Finset.mem_range.mpr (by omega))
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hz : f₀ ^ ((m : ℤ) - j) ≤ f₀ ^ ((m : ℤ) - i) :=
      zpow_le_zpow_right_of_le_one₀ hfpos hf1 (by omega)
    have hstep : c j * (m : ℝ) ^ j * f₀ ^ ((m : ℤ) - j) ≤
        (∑ l ∈ Finset.range (N + 1), c l) * (m : ℝ) ^ i * f₀ ^ ((m : ℤ) - i) := by
      have := hc0 j
      gcongr
    exact hstep
  have hDb : ∀ j, 1 ≤ j → j ≤ i →
      ‖iteratedFDerivWithin ℝ j C.t (C.Ωc : Set (E n)) y‖ ≤ D ^ j := by
    intro j hj1 hj
    rw [iteratedFDerivWithin_of_isOpen j hopen hy']
    have : iteratedFDeriv ℝ j C.t y = iteratedFDeriv ℝ j C.ψ y :=
      iteratedFDeriv_sub_const_apply hj1 C.t₀
    rw [this]
    refine ((hC.2.2.1 j y hy').trans ?_)
    have hKj : K j ≤ D := by
      have : |K j| ≤ ∑ i ∈ Finset.range (N + 1), |K i| :=
        Finset.single_le_sum (f := fun i => |K i|) (fun l _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      simp only [D]; linarith [le_abs_self (K j)]
    exact hKj.trans (le_self_pow₀ hD1 (by omega))
  have hn : (i : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hcomp : ‖iteratedFDerivWithin ℝ i ((fun τ => wS s τ ^ m) ∘ C.t) (C.Ωc : Set (E n)) y‖ ≤
      i.factorial * ((∑ l ∈ Finset.range (N + 1), c l) * (m : ℝ) ^ i * f₀ ^ ((m : ℤ) - i)) * D ^ i :=
    norm_iteratedFDerivWithin_comp_le (contDiff_wS_pow hs.1 m).contDiffOn hdiff hn
      uniqueDiffOn_univ hopen.uniqueDiffOn (mapsTo_univ _ _) hy' hCb hDb
  have hcomp2 : ‖iteratedFDeriv ℝ i (C.r m s) y‖ ≤
      i.factorial * ((∑ l ∈ Finset.range (N + 1), c l) * (m : ℝ) ^ i * f₀ ^ ((m : ℤ) - i)) * D ^ i := by
    rw [r_eq_comp C hs.1, ← iteratedFDerivWithin_of_isOpen i hopen hy']
    exact hcomp
  refine hcomp2.trans ?_
  rw [hr]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hMk := hMb (k + 1) hm
  simp only [Nat.add_sub_cancel] at hMk
  have hfk : f₀ ^ k ≤ BG.W0 ^ k := pow_le_pow_left₀ hfpos.le hfW k
  have hexp : f₀ ^ (((k + 1 : ℕ) : ℤ) - ((i' + 1 : ℕ) : ℤ)) * (f₀ ^ (k + 1)) ^ i' = (f₀ ^ k) ^ (i' + 1) := by
    rw [← pow_mul, ← pow_mul, ← zpow_natCast f₀ (k * (i' + 1)), ← zpow_natCast f₀ ((k + 1) * i'),
      ← zpow_add₀ hfpos.ne']
    congr 1; push_cast; ring
  rw [Nat.add_sub_cancel, le_div_iff₀ (pow_pos hrpos i')]
  have hfac : (((i' + 1).factorial : ℕ) : ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_le hiN
  have hcs' : (∑ l ∈ Finset.range (N + 1), c l) ≤ 1 + ∑ l ∈ Finset.range (N + 1), c l := by linarith
  have hiA : (((i' + 1).factorial : ℕ) : ℝ) * (∑ l ∈ Finset.range (N + 1), c l) ≤ A := by
    simp only [A]
    exact mul_le_mul hfac hcs' hcs (by positivity)
  have hmk : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  have hpowM : (((k + 1 : ℕ) : ℝ) * BG.W0 ^ k) ^ (i' + 1) ≤ M ^ (i' + 1) :=
    pow_le_pow_left₀ (by positivity) hMk (i' + 1)
  calc ((i' + 1).factorial : ℝ) * ((∑ l ∈ Finset.range (N + 1), c l) * ((k + 1 : ℕ) : ℝ) ^ (i' + 1) *
        f₀ ^ (((k + 1 : ℕ) : ℤ) - ((i' + 1 : ℕ) : ℤ))) * D ^ (i' + 1) * (f₀ ^ (k + 1)) ^ i'
      = (((i' + 1).factorial : ℝ) * (∑ l ∈ Finset.range (N + 1), c l) * ((k + 1 : ℕ) : ℝ) ^ (i' + 1) *
          D ^ (i' + 1)) * (f₀ ^ (((k + 1 : ℕ) : ℤ) - ((i' + 1 : ℕ) : ℤ)) * (f₀ ^ (k + 1)) ^ i') := by ring
    _ = (((i' + 1).factorial : ℝ) * (∑ l ∈ Finset.range (N + 1), c l) * ((k + 1 : ℕ) : ℝ) ^ (i' + 1) *
          D ^ (i' + 1)) * (f₀ ^ k) ^ (i' + 1) := by rw [hexp]
    _ ≤ (((i' + 1).factorial : ℝ) * (∑ l ∈ Finset.range (N + 1), c l) * ((k + 1 : ℕ) : ℝ) ^ (i' + 1) *
          D ^ (i' + 1)) * (BG.W0 ^ k) ^ (i' + 1) := by gcongr
    _ = (((i' + 1).factorial : ℝ) * (∑ l ∈ Finset.range (N + 1), c l)) * D ^ (i' + 1) *
        (((k + 1 : ℕ) : ℝ) * BG.W0 ^ k) ^ (i' + 1) := by rw [mul_pow]; ring
    _ ≤ A * D ^ (i' + 1) * M ^ (i' + 1) := by gcongr
    _ = A * (D * M) ^ (i' + 1) := by rw [mul_pow]; ring
    _ ≤ A ^ (i' + 1) * (D * M) ^ (i' + 1) := by gcongr; exact le_self_pow₀ hA1 (by omega)
    _ = (A * D * M) ^ (i' + 1) := by rw [← mul_pow]; congr 1; simp only [A]; ring

end LocalCalderon.Thm21.Geom.CutReg
