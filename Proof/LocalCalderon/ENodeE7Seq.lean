module

public import Proof.LocalCalderon.ENodeE7Unif
import Mathlib

/-! # E7: jets at a moving point, `o(d)` and `O(d)`

Fix a sequence of points `y j ∈ Ω_j` and scales `d j ≥ 0`.  `Lo k f` says that the `k`-jet of
`f j` at `y j` is `o(d)`, `Ob k f` that it is `O(d)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- The `k`-jet of `f j` at `y j` is `o(d j)`. -/
def Lo (Fs : ℕ → CaseI n) (y : ℕ → E n) (d : ℕ → ℝ) (k : ℕ) (f : ℕ → E n → ℂ) : Prop :=
  Sm Fs f ∧ LO atTop d (fun j => jn k (f j) (y j))

/-- The `k`-jet of `f j` at `y j` is `O(d j)`. -/
def Ob (Fs : ℕ → CaseI n) (y : ℕ → E n) (d : ℕ → ℝ) (k : ℕ) (f : ℕ → E n → ℂ) : Prop :=
  Sm Fs f ∧ ∃ C, ∀ᶠ j in atTop, jn k (f j) (y j) ≤ C * d j

variable {Fs : ℕ → CaseI n} {y : ℕ → E n} {d : ℕ → ℝ} {k : ℕ} {f g : ℕ → E n → ℂ}

section
variable (hy : ∀ j, y j ∈ (Fs j).S.C.Ω)
include hy

theorem Sm.at (hf : Sm Fs f) (j : ℕ) {m : ℕ} : ContDiffAt ℝ m (f j) (y j) :=
  E7.cda (Fs j).S.C.Ω.isOpen (hf j) (hy j)

theorem BB.at (hf : BB Fs f) (k : ℕ) : B1 atTop (fun j => jn k (f j) (y j)) :=
  (hf.2 k).comp (f := fun j => (j, y j)) (UF.tendsto Fs hy)

theorem SS.at (hf : SS Fs f) (k : ℕ) : S1 atTop (fun j => jn k (f j) (y j)) :=
  (hf.2 k).comp (f := fun j => (j, y j)) (UF.tendsto Fs hy)

variable (hd : ∀ j, 0 ≤ d j)
include hd

theorem Lo.add (hf : Lo Fs y d k f) (hg : Lo Fs y d k g) : Lo Fs y d k (fun j z => f j z + g j z) :=
  ⟨fun j => (hf.1 j).add (hg.1 j), (hf.2.add hg.2).of_le fun j =>
    jn_add (hf.1.at hy j) (hg.1.at hy j)⟩

theorem Lo.sub (hf : Lo Fs y d k f) (hg : Lo Fs y d k g) : Lo Fs y d k (fun j z => f j z - g j z) :=
  ⟨fun j => (hf.1 j).sub (hg.1 j), (hf.2.add hg.2).of_le fun j =>
    jn_sub (hf.1.at hy j) (hg.1.at hy j)⟩

theorem Lo.neg (hf : Lo Fs y d k f) : Lo Fs y d k (fun j z => -f j z) :=
  ⟨fun j => (hf.1 j).neg, hf.2.of_le fun j => le_of_eq (jn_neg _ _)⟩

theorem Lo.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → E n → ℂ} (h : ∀ i, Lo Fs y d k (f i)) :
    Lo Fs y d k (fun j z => ∑ i ∈ s, f i j z) :=
  ⟨fun j => ContDiffOn.sum fun i _ => (h i).1 j, (LO.sum hd s fun i _ => (h i).2).of_le fun j =>
    jn_sum s fun i _ => (h i).1.at hy j⟩

theorem Lo.congr (hf : Lo Fs y d k f) (h : ∀ j, EqOn (f j) (g j) (Fs j).S.C.Ω) :
    Lo Fs y d k g :=
  ⟨fun j => ((hf.1 j).congr fun x hx => (h j hx).symm), hf.2.of_le fun j => le_of_eq
    (jn_congr (Filter.mem_of_superset ((Fs j).S.C.Ω.isOpen.mem_nhds (hy j))
      fun x hx => (h j hx).symm))⟩

theorem Lo.mono {k' : ℕ} (hf : Lo Fs y d k f) (h : k' ≤ k) : Lo Fs y d k' f :=
  ⟨hf.1, hf.2.of_le fun j => jn_mono h _ _⟩

theorem Lo.d1 (hf : Lo Fs y d (k + 1) f) (i : Fin n) : Lo Fs y d k (fun j => d1 (f j) i) :=
  ⟨fun j => so_d1 (Fs j).S.C.Ω.isOpen (hf.1 j) i, hf.2.of_le fun j => jn_d1 (hf.1.at hy j) i⟩

theorem Lo.mul_BB (hf : Lo Fs y d k f) (hg : BB Fs g) : Lo Fs y d k (fun j z => f j z * g j z) :=
  ⟨fun j => (hf.1 j).mul (hg.1 j), ((hf.2.mul_B1 hd (fun _ => jn_nonneg _ _ _) (hg.at hy k)).const_mul
    hd (cst_pos k).le).of_le fun j => by
      have := jn_mul (k := k) (Fs j).S.C.Ω.isOpen ((hf.1 j).of_le (by exact_mod_cast le_top))
        ((hg.1 j).of_le (by exact_mod_cast le_top)) (hy j)
      linarith⟩

theorem BB.mul_Lo (hf : BB Fs f) (hg : Lo Fs y d k g) : Lo Fs y d k (fun j z => f j z * g j z) :=
  (hg.mul_BB hy hd hf).congr hy hd fun _ _ _ => mul_comm _ _

theorem Lo.toOb (hf : Lo Fs y d k f) : Ob Fs y d k f := ⟨hf.1, 1, hf.2 1 one_pos⟩

theorem Ob.add (hf : Ob Fs y d k f) (hg : Ob Fs y d k g) : Ob Fs y d k (fun j z => f j z + g j z) := by
  obtain ⟨C, hC⟩ := hf.2; obtain ⟨C', hC'⟩ := hg.2
  refine ⟨fun j => (hf.1 j).add (hg.1 j), C + C', ?_⟩
  filter_upwards [hC, hC'] with j h1 h2
  have := jn_add (k := k) (hf.1.at hy j) (hg.1.at hy j)
  linarith

theorem Ob.neg (hf : Ob Fs y d k f) : Ob Fs y d k (fun j z => -f j z) :=
  ⟨fun j => (hf.1 j).neg, hf.2.imp fun _ h => h.mono fun j hj => by rwa [jn_neg]⟩

theorem Ob.sub (hf : Ob Fs y d k f) (hg : Ob Fs y d k g) : Ob Fs y d k (fun j z => f j z - g j z) := by
  obtain ⟨C, hC⟩ := hf.2; obtain ⟨C', hC'⟩ := hg.2
  refine ⟨fun j => (hf.1 j).sub (hg.1 j), C + C', ?_⟩
  filter_upwards [hC, hC'] with j h1 h2
  have := jn_sub (k := k) (hf.1.at hy j) (hg.1.at hy j)
  linarith

theorem Ob.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → E n → ℂ} (h : ∀ i, Ob Fs y d k (f i)) :
    Ob Fs y d k (fun j z => ∑ i ∈ s, f i j z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => contDiffOn_const, 0, Eventually.of_forall fun j => by
      simp [jn_zero_fun]⟩
  | insert a s ha ih =>
    have := (h a).add hy hd ih
    refine ⟨fun j => ContDiffOn.sum fun i _ => (h i).1 j, ?_⟩
    obtain ⟨C, hC⟩ := this.2
    exact ⟨C, hC.mono fun j hj => by simpa [Finset.sum_insert ha] using hj⟩

theorem Ob.congr (hf : Ob Fs y d k f) (h : ∀ j, EqOn (f j) (g j) (Fs j).S.C.Ω) :
    Ob Fs y d k g :=
  ⟨fun j => ((hf.1 j).congr fun x hx => (h j hx).symm), hf.2.imp fun _ hC => hC.mono fun j hj =>
    (le_of_eq (jn_congr (Filter.mem_of_superset ((Fs j).S.C.Ω.isOpen.mem_nhds (hy j))
      fun x hx => (h j hx).symm))).trans hj⟩

theorem Ob.mono {k' : ℕ} (hf : Ob Fs y d k f) (h : k' ≤ k) : Ob Fs y d k' f :=
  ⟨hf.1, hf.2.imp fun _ hC => hC.mono fun j hj => (jn_mono h _ _).trans hj⟩

theorem Ob.d1 (hf : Ob Fs y d (k + 1) f) (i : Fin n) : Ob Fs y d k (fun j => d1 (f j) i) :=
  ⟨fun j => so_d1 (Fs j).S.C.Ω.isOpen (hf.1 j) i, hf.2.imp fun _ hC => hC.mono fun j hj =>
    (jn_d1 (hf.1.at hy j) i).trans hj⟩

theorem Ob.mul_BB (hf : Ob Fs y d k f) (hg : BB Fs g) : Ob Fs y d k (fun j z => f j z * g j z) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨B, hB⟩ := hg.at hy k
  refine ⟨fun j => (hf.1 j).mul (hg.1 j), cst k * max C 0 * max B 0, ?_⟩
  filter_upwards [hC, hB] with j h1 h2
  have hm := jn_mul (k := k) (Fs j).S.C.Ω.isOpen ((hf.1 j).of_le (by exact_mod_cast le_top))
    ((hg.1 j).of_le (by exact_mod_cast le_top)) (hy j)
  have h0 := jn_nonneg k (f j) (y j)
  have h0' := jn_nonneg k (g j) (y j)
  have hc := (cst_pos k).le
  calc jn k (fun z => f j z * g j z) (y j) ≤ cst k * jn k (f j) (y j) * jn k (g j) (y j) := hm
    _ ≤ cst k * (max C 0 * d j) * max B 0 :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd j))) hc)
          (h2.trans (le_max_left _ _)) h0' (mul_nonneg hc (mul_nonneg (le_max_right _ _) (hd j)))
    _ = _ := by ring

theorem BB.mul_Ob (hf : BB Fs f) (hg : Ob Fs y d k g) : Ob Fs y d k (fun j z => f j z * g j z) :=
  (hg.mul_BB hy hd hf).congr hy hd fun _ _ _ => mul_comm _ _

theorem Ob.mul_SS (hf : Ob Fs y d k f) (hg : SS Fs g) : Lo Fs y d k (fun j z => f j z * g j z) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨fun j => (hf.1 j).mul (hg.1 j), ?_⟩
  have := (LO.of_S1_mul (q := fun j => jn k (f j) (y j)) hd (hg.at hy k) (fun _ => jn_nonneg _ _ _)
    hC).const_mul hd (cst_pos k).le
  refine this.of_le fun j => ?_
  have hm := jn_mul (k := k) (Fs j).S.C.Ω.isOpen ((hf.1 j).of_le (by exact_mod_cast le_top))
    ((hg.1 j).of_le (by exact_mod_cast le_top)) (hy j)
  linarith

theorem SS.mul_Ob (hf : SS Fs f) (hg : Ob Fs y d k g) : Lo Fs y d k (fun j z => f j z * g j z) :=
  (hg.mul_SS hy hd hf).congr hy hd fun _ _ _ => mul_comm _ _

theorem Lo.im (hf : Lo Fs y d k f) : Lo Fs y d k (fun j z => ((f j z).im : ℂ)) :=
  ⟨fun j => (Complex.ofRealCLM.comp Complex.imCLM).contDiff.comp_contDiffOn (hf.1 j),
    hf.2.of_le fun j => jn_im (hf.1.at hy j)⟩

theorem Lo.re (hf : Lo Fs y d k f) : Lo Fs y d k (fun j z => ((f j z).re : ℂ)) :=
  ⟨fun j => (Complex.ofRealCLM.comp Complex.reCLM).contDiff.comp_contDiffOn (hf.1 j),
    hf.2.of_le fun j => jn_re (hf.1.at hy j)⟩

theorem Ob.im (hf : Ob Fs y d k f) : Ob Fs y d k (fun j z => ((f j z).im : ℂ)) :=
  ⟨fun j => (Complex.ofRealCLM.comp Complex.imCLM).contDiff.comp_contDiffOn (hf.1 j),
    hf.2.imp fun _ hC => hC.mono fun j hj => (jn_im (hf.1.at hy j)).trans hj⟩

theorem Ob.conj (hf : Ob Fs y d k f) : Ob Fs y d k (fun j z => (starRingEnd ℂ) (f j z)) :=
  ⟨fun j => Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hf.1 j),
    hf.2.imp fun _ hC => hC.mono fun j hj => (jn_conj (hf.1.at hy j)).trans hj⟩

theorem Lo.of_eq_zero (h : ∀ j, EqOn (f j) 0 (Fs j).S.C.Ω) : Lo Fs y d k f :=
  ⟨fun j => (contDiffOn_const (c := (0 : ℂ))).congr fun x hx => h j hx,
    (LO.zero hd).of_le fun j => le_of_eq (jn_eq_zero_of_eventually
      (Filter.mem_of_superset ((Fs j).S.C.Ω.isOpen.mem_nhds (hy j)) fun x hx => h j hx))⟩

end

theorem SS.conj (hf : SS Fs f) : SS Fs (fun j z => (starRingEnd ℂ) (f j z)) :=
  ⟨fun j => Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hf.1 j), fun k =>
    (hf.2 k).mono (by
      filter_upwards [UF.mem Fs] with p hp using jn_conj (hf.1.cda hp))⟩

theorem SS.im (hf : SS Fs f) : SS Fs (fun j z => ((f j z).im : ℂ)) :=
  ⟨fun j => (Complex.ofRealCLM.comp Complex.imCLM).contDiff.comp_contDiffOn (hf.1 j), fun k =>
    (hf.2 k).mono (by
      filter_upwards [UF.mem Fs] with p hp using jn_im (hf.1.cda hp))⟩

/-! ## Inversion with the difference on the right -/

theorem jn_inv_diff {k : ℕ} {O : Set (E n)} (hO : IsOpen O) {X W₀ W₁ : Fin n → E n → ℂ}
    (hX : ∀ i, ContDiffOn ℝ ∞ (X i) O) (hW₀ : ∀ i, ContDiffOn ℝ ∞ (W₀ i) O)
    (hW₁ : ∀ i, ContDiffOn ℝ ∞ (W₁ i) O)
    (heq : ∀ l, ∀ x ∈ O, ∑ i, X i x * d1 (W₁ l) i x = W₁ l x - W₀ l x) {x : E n} (hx : x ∈ O)
    (hsmall : cst k * ∑ l, ∑ _i : Fin n, jn (k + 1) (fun z => W₁ l z - coordC l z) x ≤ 1 / 2) :
    ∑ l, jn k (X l) x ≤ 2 * ∑ l, jn k (fun z => W₁ l z - W₀ l z) x := by
  have hc : ∀ l, ContDiffOn ℝ ∞ (fun z => coordC l z) O := fun l => (coordC l).contDiff.contDiffOn
  have hEm : ∀ l, ContDiffOn ℝ ∞ (fun z => W₁ l z - coordC l z) O := fun l => (hW₁ l).sub (hc l)
  refine jn_invert (k := k) hO hX (fun l => (hW₁ l).sub (hW₀ l))
    (fun l i => so_d1 hO (hEm l) i) (Δ := fun l z => W₁ l z - W₀ l z)
    (Em := fun l i => d1 (fun z => W₁ l z - coordC l z) i) ?_ hx ?_
  · intro l z hz
    rw [← heq l z hz]
    have e : ∀ i, d1 (W₁ l) i z = d1 (fun z => W₁ l z - coordC l z) i z + dl i l := by
      intro i
      rw [d1_sub_on hO (hW₁ l) (hc l) hz, d1_coord_g]; ring
    simp only [e, mul_add, Finset.sum_add_distrib, dl, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
      Finset.sum_le_sum fun i _ => jn_d1 (cda hO (hEm l) hx) i) (cst_pos k).le) hsmall

end LocalCalderon.Thm21.Geom.E7
