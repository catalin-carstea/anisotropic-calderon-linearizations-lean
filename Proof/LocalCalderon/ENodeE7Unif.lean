module

public import Proof.LocalCalderon.ENodeE7Symb
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # E7: jets uniformly on the charts along `j → ∞`

`UF Fs` is the filter on `ℕ × E n` of "`j` large, `x ∈ Ω_j`".  `BB` (bounded jets of every order)
and `SS` (jets of every order tending to zero) are closed under the operations building `ℰ`;
`Conv` gives `SS` for the primitive data, and `X`, `Y'` follow by inversion. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff

variable {n : ℕ} (Fs : ℕ → CaseI n)

/-- `j` large and `x ∈ Ω_j`. -/
def UF : Filter (ℕ × E n) := atTop.comap Prod.fst ⊓ 𝓟 {p | p.2 ∈ (Fs p.1).S.C.Ω}

theorem UF.of_unif {P : ℕ → E n → Prop} (h : ∀ᶠ j in atTop, ∀ x ∈ (Fs j).S.C.Ω, P j x) :
    ∀ᶠ p in UF Fs, P p.1 p.2 := by
  unfold UF
  rw [eventually_inf_principal]
  have h1 : ∀ᶠ p : ℕ × E n in atTop.comap Prod.fst, ∀ x ∈ (Fs p.1).S.C.Ω, P p.1 x := h.comap _
  filter_upwards [h1] with p hp hm using hp p.2 hm

theorem UF.mem : ∀ᶠ p in UF Fs, p.2 ∈ (Fs p.1).S.C.Ω :=
  UF.of_unif Fs (P := fun j x => x ∈ (Fs j).S.C.Ω) (Eventually.of_forall fun _ _ hx => hx)

theorem UF.to_unif {P : ℕ × E n → Prop} (h : ∀ᶠ p in UF Fs, P p) :
    ∀ᶠ j in atTop, ∀ x ∈ (Fs j).S.C.Ω, P (j, x) := by
  unfold UF at h
  rw [eventually_inf_principal, eventually_comap] at h
  filter_upwards [h] with j hj x hx using hj (j, x) rfl hx

theorem UF.tendsto {y : ℕ → E n} (hy : ∀ j, y j ∈ (Fs j).S.C.Ω) :
    Tendsto (fun j => (j, y j)) atTop (UF Fs) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 (Eventually.of_forall hy)⟩

/-- Smooth on every chart. -/
def Sm (f : ℕ → E n → ℂ) : Prop := ∀ j, ContDiffOn ℝ ∞ (f j) (Fs j).S.C.Ω

/-- Smooth, with jets of every order bounded uniformly on the charts. -/
def BB (f : ℕ → E n → ℂ) : Prop := Sm Fs f ∧ ∀ k, B1 (UF Fs) (fun p => jn k (f p.1) p.2)

/-- Smooth, with jets of every order tending to zero uniformly on the charts. -/
def SS (f : ℕ → E n → ℂ) : Prop := Sm Fs f ∧ ∀ k, S1 (UF Fs) (fun p => jn k (f p.1) p.2)

variable {Fs}

theorem cda {f : E n → ℂ} {O : Set (E n)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) {x : E n}
    (hx : x ∈ O) {k : ℕ} : ContDiffAt ℝ k f x :=
  (hf.contDiffAt (hO.mem_nhds hx)).of_le (by exact_mod_cast le_top)

theorem S1_jn_of {α : Type*} {l : Filter α} {f : α → E n → ℂ} {x : α → E n}
    (h : ∀ q : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ p in l, ‖iteratedFDeriv ℝ q (f p) (x p)‖ ≤ ε) (k : ℕ) :
    S1 l (fun p => jn k (f p) (x p)) := by
  intro c hc
  have hk : (0 : ℝ) < k + 1 := by positivity
  have : ∀ᶠ p in l, ∀ q ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ q (f p) (x p)‖ ≤ c / (k + 1) :=
    (Finset.range (k + 1)).eventually_all.2 fun q _ => h q _ (by positivity)
  filter_upwards [this] with p hp
  unfold jn
  calc _ ≤ ∑ q ∈ Finset.range (k + 1), c / (k + 1) := Finset.sum_le_sum hp
    _ = c := by simp; field_simp

/-! ## Closure properties -/

section Closure
variable {f g : ℕ → E n → ℂ}

theorem Sm.cda (hf : Sm Fs f) {p : ℕ × E n} (hp : p.2 ∈ (Fs p.1).S.C.Ω) {k : ℕ} :
    ContDiffAt ℝ k (f p.1) p.2 := E7.cda (Fs p.1).S.C.Ω.isOpen (hf p.1) hp

theorem BB.add (hf : BB Fs f) (hg : BB Fs g) : BB Fs (fun j z => f j z + g j z) :=
  ⟨fun j => (hf.1 j).add (hg.1 j), fun k => ((hf.2 k).add (hg.2 k)).mono (by
    filter_upwards [UF.mem Fs] with p hp using jn_add (hf.1.cda hp) (hg.1.cda hp))⟩

theorem BB.sub (hf : BB Fs f) (hg : BB Fs g) : BB Fs (fun j z => f j z - g j z) :=
  ⟨fun j => (hf.1 j).sub (hg.1 j), fun k => ((hf.2 k).add (hg.2 k)).mono (by
    filter_upwards [UF.mem Fs] with p hp using jn_sub (hf.1.cda hp) (hg.1.cda hp))⟩

theorem BB.neg (hf : BB Fs f) : BB Fs (fun j z => -f j z) :=
  ⟨fun j => (hf.1 j).neg, fun k => (hf.2 k).of_le fun p => le_of_eq (jn_neg _ _)⟩

theorem BB.mul (hf : BB Fs f) (hg : BB Fs g) : BB Fs (fun j z => f j z * g j z) :=
  ⟨fun j => (hf.1 j).mul (hg.1 j), fun k =>
    (((B1.const (cst k)).mul (hf.2 k) (fun _ => (cst_pos k).le) (fun _ => jn_nonneg _ _ _)).mul
      (hg.2 k) (fun _ => mul_nonneg (cst_pos k).le (jn_nonneg _ _ _))
      (fun _ => jn_nonneg _ _ _)).mono (by
    filter_upwards [UF.mem Fs] with p hp using
      jn_mul (Fs p.1).S.C.Ω.isOpen ((hf.1 p.1).of_le (by exact_mod_cast le_top))
        ((hg.1 p.1).of_le (by exact_mod_cast le_top)) hp)⟩

theorem BB.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → E n → ℂ} (h : ∀ i, BB Fs (f i)) :
    BB Fs (fun j z => ∑ i ∈ s, f i j z) :=
  ⟨fun j => ContDiffOn.sum fun i _ => (h i).1 j, fun k =>
    (B1.sum s fun i _ => (h i).2 k).mono (by
      filter_upwards [UF.mem Fs] with p hp using jn_sum s fun i _ => (h i).1.cda hp)⟩

theorem BB.d1 (hf : BB Fs f) (i : Fin n) : BB Fs (fun j => d1 (f j) i) :=
  ⟨fun j => so_d1 (Fs j).S.C.Ω.isOpen (hf.1 j) i, fun k => (hf.2 (k + 1)).mono (by
    filter_upwards [UF.mem Fs] with p hp using jn_d1 (hf.1.cda hp) i)⟩

theorem BB.const (c : ℂ) : BB Fs (fun _ _ => c) :=
  ⟨fun _ => contDiffOn_const, fun k => (B1.const ‖c‖).of_le fun p => le_of_eq (jn_const _ _ _)⟩

theorem BB.congr (hf : BB Fs f) (h : ∀ j, EqOn (f j) (g j) (Fs j).S.C.Ω) : BB Fs g :=
  ⟨fun j => ((hf.1 j).congr fun x hx => (h j hx).symm), fun k => (hf.2 k).mono (by
    filter_upwards [UF.mem Fs] with p hp
    exact le_of_eq (jn_congr (Filter.mem_of_superset ((Fs p.1).S.C.Ω.isOpen.mem_nhds hp)
      fun x hx => (h p.1 hx).symm)))⟩

theorem SS.toBB (hf : SS Fs f) : BB Fs f := ⟨hf.1, fun k => (hf.2 k).B1⟩

theorem SS.add (hf : SS Fs f) (hg : SS Fs g) : SS Fs (fun j z => f j z + g j z) :=
  ⟨fun j => (hf.1 j).add (hg.1 j), fun k => ((hf.2 k).add (hg.2 k)).mono (by
    filter_upwards [UF.mem Fs] with p hp using jn_add (hf.1.cda hp) (hg.1.cda hp))⟩

theorem SS.sub (hf : SS Fs f) (hg : SS Fs g) : SS Fs (fun j z => f j z - g j z) :=
  ⟨fun j => (hf.1 j).sub (hg.1 j), fun k => ((hf.2 k).add (hg.2 k)).mono (by
    filter_upwards [UF.mem Fs] with p hp using jn_sub (hf.1.cda hp) (hg.1.cda hp))⟩

theorem SS.neg (hf : SS Fs f) : SS Fs (fun j z => -f j z) :=
  ⟨fun j => (hf.1 j).neg, fun k => (hf.2 k).of_le fun p => le_of_eq (jn_neg _ _)⟩

theorem SS.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → E n → ℂ} (h : ∀ i, SS Fs (f i)) :
    SS Fs (fun j z => ∑ i ∈ s, f i j z) :=
  ⟨fun j => ContDiffOn.sum fun i _ => (h i).1 j, fun k =>
    (S1.sum s fun i _ => (h i).2 k).mono (by
      filter_upwards [UF.mem Fs] with p hp using jn_sum s fun i _ => (h i).1.cda hp)⟩

theorem SS.d1 (hf : SS Fs f) (i : Fin n) : SS Fs (fun j => d1 (f j) i) :=
  ⟨fun j => so_d1 (Fs j).S.C.Ω.isOpen (hf.1 j) i, fun k => (hf.2 (k + 1)).mono (by
    filter_upwards [UF.mem Fs] with p hp using jn_d1 (hf.1.cda hp) i)⟩

theorem SS.mul_BB (hf : SS Fs f) (hg : BB Fs g) : SS Fs (fun j z => f j z * g j z) :=
  ⟨fun j => (hf.1 j).mul (hg.1 j), fun k =>
    (((hf.2 k).const_mul (cst_pos k).le).mul_B1 (hg.2 k)
      (fun _ => mul_nonneg (cst_pos k).le (jn_nonneg _ _ _)) (fun _ => jn_nonneg _ _ _)).mono (by
    filter_upwards [UF.mem Fs] with p hp using
      jn_mul (Fs p.1).S.C.Ω.isOpen ((hf.1 p.1).of_le (by exact_mod_cast le_top))
        ((hg.1 p.1).of_le (by exact_mod_cast le_top)) hp)⟩

theorem SS.congr (hf : SS Fs f) (h : ∀ j, EqOn (f j) (g j) (Fs j).S.C.Ω) : SS Fs g :=
  ⟨fun j => ((hf.1 j).congr fun x hx => (h j hx).symm), fun k => (hf.2 k).mono (by
    filter_upwards [UF.mem Fs] with p hp
    exact le_of_eq (jn_congr (Filter.mem_of_superset ((Fs p.1).S.C.Ω.isOpen.mem_nhds hp)
      fun x hx => (h p.1 hx).symm)))⟩

theorem BB.mul_SS (hf : BB Fs f) (hg : SS Fs g) : SS Fs (fun j z => f j z * g j z) :=
  (hg.mul_BB hf).congr fun _ _ _ => mul_comm _ _

theorem SS.zero : SS Fs (fun _ _ => 0) :=
  ⟨fun _ => contDiffOn_const, fun k => S1.zero.of_le fun p => le_of_eq (jn_const _ _ _ |>.trans
    (by simp))⟩

end Closure

/-! ## Primitive data -/

section Prim
variable (hC : CaseI.Conv Fs)
include hC

theorem SS_Dm (a : Fin 2) (i i' : Fin n) :
    SS Fs (fun j z => (Fs j).D a z i i' - if i = i' then (1 : ℂ) else 0) :=
  ⟨fun j => ((Fs j).smooth.1 a i i').sub contDiffOn_const, fun k => S1_jn_of (fun q ε hε =>
    (UF.of_unif Fs (hC q ε hε)).mono fun p hp => hp.1 a i i') k⟩

theorem SS_bb (a : Fin 2) (i : Fin n) : SS Fs (fun j z => (Fs j).bb a z i) :=
  ⟨fun j => (Fs j).smooth.2.1 a i, fun k => S1_jn_of (fun q ε hε =>
    (UF.of_unif Fs (hC q ε hε)).mono fun p hp => hp.2.1 a i) k⟩

theorem SS_Um (a : Fin 2) (l : Fin n) : SS Fs (fun j z => (Fs j).U a l z - coordC l z) :=
  ⟨fun j => ((Fs j).smooth.2.2.1 a l).sub (coordC l).contDiff.contDiffOn, fun k =>
    S1_jn_of (fun q ε hε => (UF.of_unif Fs (hC q ε hε)).mono fun p hp => hp.2.2.1 a l) k⟩

theorem SS_Vm (a : Fin 2) (l : Fin n) : SS Fs (fun j z => (Fs j).V a l z - coordC l z) :=
  ⟨fun j => ((Fs j).smooth.2.2.2.1 a l).sub (coordC l).contDiff.contDiffOn, fun k =>
    S1_jn_of (fun q ε hε => (UF.of_unif Fs (hC q ε hε)).mono fun p hp => hp.2.2.2 a l) k⟩

theorem BB_D (a : Fin 2) (i i' : Fin n) : BB Fs (fun j z => (Fs j).D a z i i') :=
  ((SS_Dm hC a i i').toBB.add (BB.const (if i = i' then (1 : ℂ) else 0))).congr
    fun _ _ _ => by simp

end Prim

theorem BB_coord {R : ℝ} (hR : ∀ j, ∀ x ∈ (Fs j).S.C.Ω, ‖x‖ ≤ R) (l : Fin n) :
    BB Fs (fun _ z => coordC l z) :=
  ⟨fun _ => (coordC l).contDiff.contDiffOn, fun k => ⟨R + 1, by
    filter_upwards [UF.mem Fs] with p hp
    exact (jn_coord k l p.2).trans (by linarith [hR p.1 p.2 hp])⟩⟩

/-! ## The fields `X`, `Y'` by inversion -/

theorem jn_inv_of {k : ℕ} {O : Set (E n)} (hO : IsOpen O) {X W₀ W₁ : Fin n → E n → ℂ}
    (hX : ∀ i, ContDiffOn ℝ ∞ (X i) O) (hW₀ : ∀ i, ContDiffOn ℝ ∞ (W₀ i) O)
    (hW₁ : ∀ i, ContDiffOn ℝ ∞ (W₁ i) O)
    (heq : ∀ l, ∀ x ∈ O, ∑ i, X i x * d1 (W₁ l) i x = W₁ l x - W₀ l x) {x : E n} (hx : x ∈ O)
    (hsmall : cst k * ∑ l, ∑ _i : Fin n, jn (k + 1) (fun z => W₁ l z - coordC l z) x ≤ 1 / 2) :
    ∑ l, jn k (X l) x ≤
      2 * ∑ l, (jn k (fun z => W₁ l z - coordC l z) x + jn k (fun z => W₀ l z - coordC l z) x) := by
  have hc : ∀ l, ContDiffOn ℝ ∞ (fun z => coordC l z) O := fun l => (coordC l).contDiff.contDiffOn
  have hEm : ∀ l, ContDiffOn ℝ ∞ (fun z => W₁ l z - coordC l z) O := fun l => (hW₁ l).sub (hc l)
  have h := jn_invert (k := k) hO hX (fun l => (hW₁ l).sub (hW₀ l))
    (fun l i => so_d1 hO (hEm l) i) (Δ := fun l z => W₁ l z - W₀ l z)
    (Em := fun l i => d1 (fun z => W₁ l z - coordC l z) i) ?_ hx ?_
  · refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by norm_num))
    have e : (fun z => W₁ l z - W₀ l z) =
        fun z => (W₁ l z - coordC l z) - (W₀ l z - coordC l z) := by funext z; ring
    rw [e]
    exact jn_sub (cda hO (hEm l) hx) (cda hO ((hW₀ l).sub (hc l)) hx)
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

section XY
variable (hC : CaseI.Conv Fs)
include hC

theorem SS_X (l : Fin n) : SS Fs (fun j => (Fs j).X l) := by
  refine ⟨fun j => (Fs j).smooth.2.2.2.2.1 l, fun k => ?_⟩
  have hU : ∀ a, S1 (UF Fs) (fun p => ∑ l, jn (k + 1)
      (fun z => (Fs p.1).U a l z - coordC l z) p.2) := fun a =>
    S1.sum _ fun l _ => (SS_Um hC a l).2 (k + 1)
  have hsm : ∀ᶠ p in UF Fs, cst k * ∑ l, ∑ i : Fin n, jn (k + 1)
      (fun z => (Fs p.1).U 1 l z - coordC l z) p.2 ≤ 1 / 2 := by
    have := ((S1.sum (Finset.univ : Finset (Fin n)) fun _ _ => hU 1).const_mul (cst_pos k).le) (1 / 2) (by norm_num)
    filter_upwards [this] with p hp
    refine le_trans (le_of_eq ?_) hp
    rw [Finset.sum_comm]
  have hb : S1 (UF Fs) (fun p => 2 * ∑ l, (jn k (fun z => (Fs p.1).U 1 l z - coordC l z) p.2 +
      jn k (fun z => (Fs p.1).U 0 l z - coordC l z) p.2)) :=
    (S1.sum _ fun l _ => ((SS_Um hC 1 l).2 k).add ((SS_Um hC 0 l).2 k)).const_mul (by norm_num)
  refine hb.mono ?_
  filter_upwards [UF.mem Fs, hsm] with p hp hs
  refine le_trans ?_ (jn_inv_of (Fs p.1).S.C.Ω.isOpen (fun i => (Fs p.1).smooth.2.2.2.2.1 i)
    (fun i => (Fs p.1).smooth.2.2.1 0 i) (fun i => (Fs p.1).smooth.2.2.1 1 i)
    (fun l x hx => (Fs p.1).Xdef l x hx) hp hs)
  exact Finset.single_le_sum (f := fun l => jn k ((Fs p.1).X l) p.2)
    (fun _ _ => jn_nonneg _ _ _) (Finset.mem_univ l)

theorem SS_Y (l : Fin n) : SS Fs (fun j => (Fs j).Yv l) := by
  refine ⟨fun j => (Fs j).smooth.2.2.2.2.2 l, fun k => ?_⟩
  have hV : ∀ a, S1 (UF Fs) (fun p => ∑ l, jn (k + 1)
      (fun z => (Fs p.1).V a l z - coordC l z) p.2) := fun a =>
    S1.sum _ fun l _ => (SS_Vm hC a l).2 (k + 1)
  have hsm : ∀ᶠ p in UF Fs, cst k * ∑ l, ∑ i : Fin n, jn (k + 1)
      (fun z => (Fs p.1).V 0 l z - coordC l z) p.2 ≤ 1 / 2 := by
    have := ((S1.sum (Finset.univ : Finset (Fin n)) fun _ _ => hV 0).const_mul (cst_pos k).le) (1 / 2) (by norm_num)
    filter_upwards [this] with p hp
    refine le_trans (le_of_eq ?_) hp
    rw [Finset.sum_comm]
  have hb : S1 (UF Fs) (fun p => 2 * ∑ l, (jn k (fun z => (Fs p.1).V 0 l z - coordC l z) p.2 +
      jn k (fun z => (Fs p.1).V 1 l z - coordC l z) p.2)) :=
    (S1.sum _ fun l _ => ((SS_Vm hC 0 l).2 k).add ((SS_Vm hC 1 l).2 k)).const_mul (by norm_num)
  refine hb.mono ?_
  filter_upwards [UF.mem Fs, hsm] with p hp hs
  refine le_trans ?_ (jn_inv_of (Fs p.1).S.C.Ω.isOpen (X := fun i z => -(Fs p.1).Yv i z)
    (fun i => ((Fs p.1).smooth.2.2.2.2.2 i).neg)
    (fun i => (Fs p.1).smooth.2.2.2.1 1 i) (fun i => (Fs p.1).smooth.2.2.2.1 0 i)
    (W₁ := fun l => (Fs p.1).V 0 l) (W₀ := fun l => (Fs p.1).V 1 l) ?_ hp hs)
  · rw [← jn_neg]
    exact Finset.single_le_sum (f := fun l => jn k (fun z => -(Fs p.1).Yv l z) p.2)
      (fun _ _ => jn_nonneg _ _ _) (Finset.mem_univ l)
  · intro l x hx
    have := (Fs p.1).Ydef l x hx
    simp only [neg_mul, Finset.sum_neg_distrib, this]
    ring

end XY

/-! ## The operator `ℰ` has uniformly bounded jets -/

section GE
variable (hC : CaseI.Conv Fs)
include hC

theorem BB_bt (a : Fin 2) (k : Fin n) : BB Fs (fun j z => bt (Fs j) a z k) :=
  (BB.neg (BB.sum Finset.univ fun i => (BB_D hC a i k).d1 i)).add (SS_bb hC a k).toBB

theorem BB_opA {u : ℕ → E n → ℂ} (hu : BB Fs u) (a : Fin 2) :
    BB Fs (fun j => opA (Fs j) a (u j)) :=
  (BB.neg (BB.sum Finset.univ fun i => BB.sum Finset.univ fun k =>
    (BB_D hC a i k).mul ((hu.d1 k).d1 i))).add
    (BB.sum Finset.univ fun k => (BB_bt hC a k).mul (hu.d1 k))

theorem BB_T {u : ℕ → E n → ℂ} (hu : BB Fs u) : BB Fs (fun j => (Fs j).T (u j)) :=
  BB.sum Finset.univ fun i => (SS_X hC i).toBB.mul (hu.d1 i)

theorem BB_gE {u : ℕ → E n → ℂ} (hu : BB Fs u) : BB Fs (fun j => gE (Fs j) (u j)) :=
  (((BB_opA hC hu 1).sub (BB_opA hC hu 0)).add (BB_opA hC (BB_T hC hu) 0)).sub
    (BB.sum Finset.univ fun l => ((SS_Y hC l).toBB.mul (BB_opA hC hu 1)).d1 l)

end GE

section Poly
variable {R : ℝ} (hR : ∀ j, ∀ x ∈ (Fs j).S.C.Ω, ‖x‖ ≤ R)
include hR

theorem BB_p1 (c : Fin n) : BB Fs (fun _ => p1 c) := BB_coord hR c

theorem BB_p2 (a b : Fin n) : BB Fs (fun _ => p2 a b) := (BB_coord hR a).mul (BB_coord hR b)

theorem BB_p3 (c : Fin n) : BB Fs (fun _ => p3 c) :=
  ((BB_coord hR c).mul (BB_coord hR c)).mul (BB_coord hR c)

end Poly

end LocalCalderon.Thm21.Geom.E7
