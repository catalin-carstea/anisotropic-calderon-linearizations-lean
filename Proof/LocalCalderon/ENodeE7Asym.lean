module

public import Proof.LocalCalderon.ENodeE7Jet
import Mathlib

/-! # E7: asymptotic bookkeeping along `j → ∞`

`LO l d q` (`q = o(d)`), `S1 l q` (`q = o(1)`), `B1 l q` (`q = O(1)`), all as eventual upper bounds
along `atTop`; and a refined Leibniz bound for `jn`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff

/-- `q = o(d)`. -/
def LO {α : Type*} (l : Filter α) (d q : α → ℝ) : Prop := ∀ c > (0 : ℝ), ∀ᶠ j in l, q j ≤ c * d j
/-- `q = o(1)`. -/
def S1 {α : Type*} (l : Filter α) (q : α → ℝ) : Prop := ∀ c > (0 : ℝ), ∀ᶠ j in l, q j ≤ c
/-- `q = O(1)`. -/
def B1 {α : Type*} (l : Filter α) (q : α → ℝ) : Prop := ∃ C, ∀ᶠ j in l, q j ≤ C

variable {α : Type*} {l : Filter α} {d q q' e a b : α → ℝ}

theorem LO.mono (h : LO l d q) (h' : ∀ᶠ j in l, q' j ≤ q j) : LO l d q' := fun c hc =>
  (h c hc).and h' |>.mono fun _ hj => hj.2.trans hj.1

theorem LO.add (h : LO l d q) (h' : LO l d q') : LO l d (fun j => q j + q' j) := fun c hc => by
  filter_upwards [h (c / 2) (by positivity), h' (c / 2) (by positivity)] with j h1 h2
  linarith

theorem LO.const_mul (hd : ∀ j, 0 ≤ d j) (h : LO l d q) {A : ℝ} (hA : 0 ≤ A) :
    LO l d (fun j => A * q j) := by
  intro c hc
  filter_upwards [h (c / (A + 1)) (by positivity)] with j hj
  have h1 : A * q j ≤ A * (c / (A + 1) * d j) := mul_le_mul_of_nonneg_left hj hA
  have h2 : 0 ≤ c / (A + 1) * d j := mul_nonneg (by positivity) (hd j)
  have e : (A + 1) * (c / (A + 1) * d j) = c * d j := by field_simp
  nlinarith

theorem LO.zero (hd : ∀ j, 0 ≤ d j) : LO l d (fun _ => 0) := fun c hc =>
  Eventually.of_forall fun j => mul_nonneg hc.le (hd j)

theorem LO.sum (hd : ∀ j, 0 ≤ d j) {ι : Type*} (s : Finset ι) {Q : ι → α → ℝ}
    (h : ∀ i ∈ s, LO l d (Q i)) : LO l d (fun j => ∑ i ∈ s, Q i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LO.zero hd
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine this.mono (Eventually.of_forall fun j => ?_)
    rw [Finset.sum_insert hi]

/-- `o(1) · O(d) = o(d)` for nonnegative `O(d)` factors. -/
theorem LO.of_S1_mul (hd : ∀ j, 0 ≤ d j) (he : S1 l e) (hq0 : ∀ j, 0 ≤ q j) {C : ℝ}
    (hq : ∀ᶠ j in l, q j ≤ C * d j) : LO l d (fun j => e j * q j) := by
  intro c hc
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [he (c / max C 1) (by positivity), hq] with j h1 h2
  have h3 : q j ≤ max C 1 * d j := h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd j))
  calc e j * q j ≤ c / max C 1 * q j := mul_le_mul_of_nonneg_right h1 (hq0 j)
    _ ≤ c / max C 1 * (max C 1 * d j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = c * d j := by field_simp

/-- `o(d) · O(1) = o(d)` for nonnegative factors. -/
theorem LO.mul_B1 (hd : ∀ j, 0 ≤ d j) (h : LO l d q) (hq0 : ∀ j, 0 ≤ q j) (hb : B1 l b) :
    LO l d (fun j => q j * b j) := by
  obtain ⟨C, hC⟩ := hb
  have h' := h.const_mul hd (le_max_right C 0)
  refine h'.mono ?_
  filter_upwards [hC] with j hj
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hj.trans (le_max_left _ _)) (hq0 j)

/-- Absorption: `q ≤ a + e q` with `a = o(d)`, `e = o(1)`, `q ≥ 0` gives `q = o(d)`. -/
theorem LO.absorb (hd : ∀ j, 0 ≤ d j) (ha : LO l d a) (he : S1 l e) (hq0 : ∀ j, 0 ≤ q j)
    (h : ∀ᶠ j in l, q j ≤ a j + e j * q j) : LO l d q := by
  intro c hc
  filter_upwards [ha (c / 2) (by positivity), he (1 / 2) (by norm_num), h] with j h1 h2 h3
  have : e j * q j ≤ 1 / 2 * q j := mul_le_mul_of_nonneg_right h2 (hq0 j)
  linarith

theorem S1.add (h : S1 l q) (h' : S1 l q') : S1 l (fun j => q j + q' j) := fun c hc => by
  filter_upwards [h (c / 2) (by positivity), h' (c / 2) (by positivity)] with j h1 h2
  linarith

theorem S1.mono (h : S1 l q) (h' : ∀ᶠ j in l, q' j ≤ q j) : S1 l q' := fun c hc =>
  (h c hc).and h' |>.mono fun _ hj => hj.2.trans hj.1

theorem S1.const_mul (h : S1 l q) {A : ℝ} (hA : 0 ≤ A) : S1 l (fun j => A * q j) := by
  intro c hc
  filter_upwards [h (c / (A + 1)) (by positivity)] with j hj
  by_cases hq : 0 ≤ q j
  · have : A * q j ≤ (A + 1) * q j := by nlinarith
    have e : (A + 1) * (c / (A + 1)) = c := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hj (by linarith : (0 : ℝ) ≤ A + 1)]
  · push_neg at hq
    nlinarith

theorem S1.mul (h : S1 l q) (h' : S1 l q') (hq : ∀ j, 0 ≤ q j) : S1 l (fun j => q j * q' j) := by
  intro c hc
  filter_upwards [h 1 one_pos, h' c hc] with j h1 h2
  by_cases h0 : 0 ≤ q' j
  · nlinarith [hq j]
  · push_neg at h0; nlinarith [hq j]

theorem S1.B1 (h : S1 l q) : B1 l q := ⟨1, h 1 one_pos⟩

theorem S1.sum {ι : Type*} (s : Finset ι) {Q : ι → α → ℝ} (h : ∀ i ∈ s, S1 l (Q i)) :
    S1 l (fun j => ∑ i ∈ s, Q i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro c hc; simp [hc.le]
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine this.mono (Eventually.of_forall fun j => ?_)
    rw [Finset.sum_insert hi]

theorem B1.add (h : B1 l q) (h' : B1 l q') : B1 l (fun j => q j + q' j) := by
  obtain ⟨C, hC⟩ := h; obtain ⟨C', hC'⟩ := h'
  exact ⟨C + C', by filter_upwards [hC, hC'] with j h1 h2; linarith⟩

theorem B1.mono (h : B1 l q) (h' : ∀ᶠ j in l, q' j ≤ q j) : B1 l q' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, by filter_upwards [hC, h'] with j h1 h2; linarith⟩

theorem B1.mul (h : B1 l q) (h' : B1 l q') (hq : ∀ j, 0 ≤ q j) (hq' : ∀ j, 0 ≤ q' j) :
    B1 l (fun j => q j * q' j) := by
  obtain ⟨C, hC⟩ := h; obtain ⟨C', hC'⟩ := h'
  exact ⟨C * C', by
    filter_upwards [hC, hC'] with j h1 h2
    exact mul_le_mul h1 h2 (hq' j) ((hq j).trans h1)⟩

theorem B1.sum {ι : Type*} (s : Finset ι) {Q : ι → α → ℝ} (h : ∀ i ∈ s, B1 l (Q i)) :
    B1 l (fun j => ∑ i ∈ s, Q i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun j => by simp⟩
  | insert i s hi ih =>
    have := (h i (Finset.mem_insert_self i s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine this.mono (Eventually.of_forall fun j => ?_)
    rw [Finset.sum_insert hi]

theorem B1.const (A : ℝ) : B1 l (fun _ => A) := ⟨A, Eventually.of_forall fun _ => le_rfl⟩

/-- `O(1) · o(d) = o(d)` for nonnegative factors. -/
theorem LO.B1_mul (hd : ∀ j, 0 ≤ d j) (hb : B1 l b) (h : LO l d q) (hq0 : ∀ j, 0 ≤ q j) :
    LO l d (fun j => b j * q j) := by
  refine (h.mul_B1 hd hq0 hb).mono (Eventually.of_forall fun j => le_of_eq (mul_comm _ _))

/-- `q ≤ C e d` with `e = o(1)` and `e ≥ 0` gives `q = o(d)`. -/
theorem LO.of_le_mul (hd : ∀ j, 0 ≤ d j) (he : S1 l e) (he0 : ∀ j, 0 ≤ e j) {C : ℝ}
    (h : ∀ᶠ j in l, q j ≤ C * e j * d j) : LO l d q := by
  have := LO.of_S1_mul (q := d) hd he hd (C := 1) (Eventually.of_forall fun j => by simp)
  have h2 := this.const_mul hd (le_max_right C 0)
  refine h2.mono ?_
  filter_upwards [h] with j hj
  refine hj.trans ?_
  have : C * e j * d j ≤ max C 0 * e j * d j :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (he0 j)) (hd j)
  linarith [show max C 0 * (e j * d j) = max C 0 * e j * d j by ring]

theorem S1.mul_B1 (h : S1 l q) (hb : LocalCalderon.Thm21.Geom.E7.B1 l b) (hq : ∀ j, 0 ≤ q j) (hb0 : ∀ j, 0 ≤ b j) :
    S1 l (fun j => q j * b j) := by
  obtain ⟨C, hC⟩ := hb
  intro c hc
  filter_upwards [h (c / (max C 1)) (by positivity), hC] with j h1 h2
  have hM : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have : q j * b j ≤ c / max C 1 * max C 1 :=
    mul_le_mul h1 (h2.trans (le_max_left _ _)) (hb0 j) ((hq j).trans h1)
  rwa [div_mul_cancel₀ _ hM.ne'] at this

theorem S1.zero : S1 l (fun _ => (0 : ℝ)) := fun _ hc => Eventually.of_forall fun _ => hc.le

theorem S1.of_le (h : S1 l q) (h' : ∀ j, q' j ≤ q j) : S1 l q' :=
  h.mono (Eventually.of_forall h')

theorem B1.of_le (h : B1 l q) (h' : ∀ j, q' j ≤ q j) : B1 l q' :=
  h.mono (Eventually.of_forall h')

theorem LO.of_le (h : LO l d q) (h' : ∀ j, q' j ≤ q j) : LO l d q' :=
  h.mono (Eventually.of_forall h')

theorem S1.comp {β : Type*} {l' : Filter β} {f : β → α} (h : S1 l q) (hf : Tendsto f l' l) :
    S1 l' (fun j => q (f j)) := fun c hc => hf.eventually (h c hc)

theorem B1.comp {β : Type*} {l' : Filter β} {f : β → α} (h : B1 l q) (hf : Tendsto f l' l) :
    B1 l' (fun j => q (f j)) := by
  obtain ⟨C, hC⟩ := h; exact ⟨C, hf.eventually hC⟩

/-! ## Refined Leibniz bound -/

variable {n : ℕ}

theorem jn_mul' {k : ℕ} {O : Set (E n)} (hO : IsOpen O) {f g : E n → ℂ}
    (hf : ContDiffOn ℝ (k + 1) f O) (hg : ContDiffOn ℝ (k + 1) g O) {x : E n} (hx : x ∈ O) :
    jn (k + 1) (fun z => f z * g z) x ≤
      cst (k + 1) * (‖f x‖ * jn (k + 1) g x + jn (k + 1) f x * jn k g x) := by
  set Q := ‖f x‖ * jn (k + 1) g x + jn (k + 1) f x * jn k g x
  have hQ0 : 0 ≤ Q := by
    have := jn_nonneg (k + 1) g x; have := jn_nonneg (k + 1) f x; have := jn_nonneg k g x
    positivity
  have hb : ∀ a ∈ Finset.range (k + 1 + 1),
      ‖iteratedFDeriv ℝ a (fun z => f z * g z) x‖ ≤ 2 ^ (k + 1) * Q := by
    intro a ha
    have ha' : a ≤ k + 1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    have h := norm_iteratedFDerivWithin_mul_le hf hg hO.uniqueDiffOn hx
      (n := a) (by exact_mod_cast ha')
    rw [iteratedFDerivWithin_of_isOpen a hO hx] at h
    refine h.trans ?_
    have e : ∀ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f O x‖ *
        ‖iteratedFDerivWithin ℝ (a - i) g O x‖ ≤ (a.choose i : ℝ) * Q := by
      intro i hi
      have hi' : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [iteratedFDerivWithin_of_isOpen i hO hx, iteratedFDerivWithin_of_isOpen (a - i) hO hx,
        mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        simp only [norm_iteratedFDeriv_zero, Nat.sub_zero]
        have := mul_le_mul_of_nonneg_left (norm_le_jn ha' g x) (norm_nonneg (f x))
        have : 0 ≤ jn (k + 1) f x * jn k g x := mul_nonneg (jn_nonneg _ _ _) (jn_nonneg _ _ _)
        linarith
      · have h1 := mul_le_mul (norm_le_jn (by omega : i ≤ k + 1) f x)
          (norm_le_jn (by omega : a - i ≤ k) g x) (norm_nonneg _) (jn_nonneg _ _ _)
        have : 0 ≤ ‖f x‖ * jn (k + 1) g x := mul_nonneg (norm_nonneg _) (jn_nonneg _ _ _)
        linarith
    refine (Finset.sum_le_sum e).trans ?_
    rw [← Finset.sum_mul]
    have hs : ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) = 2 ^ a := by
      exact_mod_cast Nat.sum_range_choose a
    rw [hs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha') hQ0
  unfold cst
  calc jn (k + 1) (fun z => f z * g z) x
      ≤ ∑ a ∈ Finset.range (k + 1 + 1), 2 ^ (k + 1) * Q := Finset.sum_le_sum hb
    _ = ((↑(k + 1) : ℝ) + 1) * 2 ^ (k + 1) * Q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end LocalCalderon.Thm21.Geom.E7
