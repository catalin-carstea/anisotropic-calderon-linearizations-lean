module

public import Proof.LocalCalderon.GreenBdSmoothJet
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB.SM

open MeasureTheory TopologicalSpace Metric Set Filter
open scoped ContDiff

variable {n : ℕ}

/-- A coefficient times either a jet component or a first derivative of one. -/
structure Term (n : ℕ) where
  coef : E n → ℂ
  m : ℕ
  p : Fin m → Fin n
  dir : Option (Fin n)

def Term.eval (w : E n → ℂ) (t : Term n) (z : E n) : ℂ :=
  match t.dir with
  | none => t.coef z * jet w t.m t.p z
  | some i => t.coef z * jet w (t.m + 1) (Fin.cons i t.p) z

/-- The order of the jet component occurring in a term. -/
def Term.top (t : Term n) : ℕ :=
  match t.dir with
  | none => t.m
  | some _ => t.m + 1

/-- The directional derivative of a term. -/
def Term.d (a : Fin n) (t : Term n) : List (Term n) :=
  [⟨fun z => fderiv ℝ t.coef z (axis a), t.m, t.p, t.dir⟩, ⟨t.coef, t.m + 1, Fin.cons a t.p, t.dir⟩]

def evalSum (w : E n → ℂ) (ts : List (Term n)) (z : E n) : ℂ :=
  (ts.map fun t => t.eval w z).sum

theorem Term.top_d (a : Fin n) (t : Term n) : ∀ t' ∈ t.d a, t'.top ≤ t.top + 1 := by
  intro t' ht'
  simp only [Term.d, List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl <;> cases hd : t.dir <;> simp [Term.top, hd]

theorem term_fderiv {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S) (hw : ContDiffOn ℝ ∞ w S)
    {z : E n} (hz : z ∈ S) (t : Term n) (hc : DifferentiableAt ℝ t.coef z) (a : Fin n) :
    fderiv ℝ (fun y => t.eval w y) z (axis a) = evalSum w (t.d a) z := by
  have hwz : ContDiffAt ℝ ∞ w z := hw.contDiffAt (hS.mem_nhds hz)
  cases hd : t.dir with
  | none =>
    have h1 := hc.hasFDerivAt.mul (jet_hasFDerivAt (cd_nat hwz (t.m + 1)) t.p)
    have : (fun y => t.eval w y) = t.coef * jet w t.m t.p := by
      funext y; simp [Term.eval, hd]
    rw [this, h1.fderiv]
    have h2 := jet_fderiv_apply (cd_nat hwz (t.m + 1)) t.p a
    rw [(jet_hasFDerivAt (cd_nat hwz (t.m + 1)) t.p).fderiv] at h2
    have e : ∀ (c d : ℂ) (L M : E n →L[ℝ] ℂ), (c • L + d • M) (axis a) =
        c * L (axis a) + d * M (axis a) := fun c d L M => by simp
    rw [e, h2]
    simp only [evalSum, Term.d, Term.eval, hd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    ring
  | some i =>
    have hj := jet_hasFDerivAt (cd_nat hwz (t.m + 1 + 1)) (Fin.cons i t.p)
    have h1 := hc.hasFDerivAt.mul hj
    have : (fun y => t.eval w y) = t.coef * jet w (t.m + 1) (Fin.cons i t.p) := by
      funext y; simp [Term.eval, hd]
    rw [this, h1.fderiv]
    have h2 := jet_fderiv_apply (cd_nat hwz (t.m + 1 + 1)) (Fin.cons i t.p) a
    rw [hj.fderiv] at h2
    have e : ∀ (c d : ℂ) (L M : E n →L[ℝ] ℂ), (c • L + d • M) (axis a) =
        c * L (axis a) + d * M (axis a) := fun c d L M => by simp
    rw [e, h2]
    simp only [evalSum, Term.d, Term.eval, hd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have hsw : jet w (t.m + 1 + 1) (Fin.cons a (Fin.cons i t.p)) z =
        jet w (t.m + 1 + 1) (Fin.cons i (Fin.cons a t.p)) z := jet_swap hS hw hz t.m t.p a i
    rw [hsw]
    ring

theorem evalSum_nil (w : E n → ℂ) (z : E n) : evalSum w [] z = 0 := by simp [evalSum]

theorem evalSum_cons (w : E n → ℂ) (t : Term n) (ts : List (Term n)) (z : E n) :
    evalSum w (t :: ts) z = t.eval w z + evalSum w ts z := by simp [evalSum]

theorem evalSum_append (w : E n → ℂ) (ts us : List (Term n)) (z : E n) :
    evalSum w (ts ++ us) z = evalSum w ts z + evalSum w us z := by simp [evalSum]

theorem term_differentiableAt {w : E n → ℂ} {z : E n} (hwz : ContDiffAt ℝ ∞ w z) (t : Term n)
    (hc : DifferentiableAt ℝ t.coef z) : DifferentiableAt ℝ (fun y => t.eval w y) z := by
  cases hd : t.dir with
  | none =>
    have : (fun y => t.eval w y) = t.coef * jet w t.m t.p := by
      funext y; simp [Term.eval, hd]
    rw [this]
    exact hc.mul ((contDiffAt_jet hwz _ _).differentiableAt (by simp))
  | some i =>
    have : (fun y => t.eval w y) = t.coef * jet w (t.m + 1) (Fin.cons i t.p) := by
      funext y; simp [Term.eval, hd]
    rw [this]
    exact hc.mul ((contDiffAt_jet hwz _ _).differentiableAt (by simp))

theorem evalSum_differentiableAt {w : E n → ℂ} {z : E n} (hwz : ContDiffAt ℝ ∞ w z)
    (ts : List (Term n)) (hcs : ∀ t ∈ ts, DifferentiableAt ℝ t.coef z) :
    DifferentiableAt ℝ (fun y => evalSum w ts y) z := by
  induction ts with
  | nil => simp [evalSum]
  | cons t ts ih =>
    have : (fun y => evalSum w (t :: ts) y) = fun y => t.eval w y + evalSum w ts y := by
      funext y; exact evalSum_cons w t ts y
    rw [this]
    exact (term_differentiableAt hwz t (hcs t (by simp))).add
      (ih fun u hu => hcs u (by simp [hu]))

theorem evalSum_fderiv {w : E n → ℂ} {S : Set (E n)} (hS : IsOpen S) (hw : ContDiffOn ℝ ∞ w S)
    {z : E n} (hz : z ∈ S) (a : Fin n) (ts : List (Term n))
    (hcs : ∀ t ∈ ts, DifferentiableAt ℝ t.coef z) :
    fderiv ℝ (fun y => evalSum w ts y) z (axis a) = evalSum w (ts.flatMap (Term.d a)) z := by
  have hwz : ContDiffAt ℝ ∞ w z := hw.contDiffAt (hS.mem_nhds hz)
  induction ts with
  | nil => simp [evalSum]
  | cons t ts ih =>
    have hfun : (fun y => evalSum w (t :: ts) y) = fun y => t.eval w y + evalSum w ts y := by
      funext y; exact evalSum_cons w t ts y
    have h1 := term_differentiableAt hwz t (hcs t (by simp))
    have h2 := evalSum_differentiableAt hwz ts fun u hu => hcs u (by simp [hu])
    rw [hfun, fderiv_fun_add h1 h2]
    rw [show ∀ (L M : E n →L[ℝ] ℂ), (L + M) (axis a) = L (axis a) + M (axis a) from
      fun L M => rfl]
    rw [term_fderiv hS hw hz t (hcs t (by simp)) a, ih fun u hu => hcs u (by simp [hu]),
      List.flatMap_cons, evalSum_append]

/-- Smoothness on `S` together with bounds on the derivatives of order at most `N`. -/
def Good (S : Set (E n)) (N : ℕ) (K : ℝ) (f : E n → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f S ∧ ∀ j ≤ N, ∀ z ∈ S, ‖iteratedFDeriv ℝ j f z‖ ≤ K

theorem Good.mono {S : Set (E n)} {N M : ℕ} {K : ℝ} {f : E n → ℂ} (h : Good S N K f)
    (hM : M ≤ N) : Good S M K f := ⟨h.1, fun j hj z hz => h.2 j (hj.trans hM) z hz⟩

theorem Good.neg {S : Set (E n)} {N : ℕ} {K : ℝ} {f : E n → ℂ} (h : Good S N K f) :
    Good S N K (fun z => -f z) := by
  refine ⟨h.1.neg, fun j hj z hz => ?_⟩
  have : iteratedFDeriv ℝ j (fun z => -f z) z = -iteratedFDeriv ℝ j f z :=
    iteratedFDeriv_neg_apply
  rw [this, norm_neg]
  exact h.2 j hj z hz

theorem Good.fderiv_axis {S : Set (E n)} (hS : IsOpen S) {N : ℕ} {K : ℝ} {f : E n → ℂ}
    (h : Good S (N + 1) K f) (a : Fin n) :
    Good S N K (fun z => fderiv ℝ f z (axis a)) := by
  refine ⟨(h.1.fderiv_of_isOpen hS (m := ∞) (by simp)).clm_apply contDiffOn_const, ?_⟩
  intro j hj z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := (h.1.fderiv_of_isOpen hS (m := ∞) (by simp)).contDiffAt
    (hS.mem_nhds hz)
  have e : (fun z => fderiv ℝ f z (axis a)) =
      (ContinuousLinearMap.apply ℝ ℂ (axis a : E n)) ∘ (fderiv ℝ f) := rfl
  rw [e]
  have hdj : ContDiffAt ℝ (j : ℕ) (fderiv ℝ f) z := hd.of_le (by exact_mod_cast le_top)
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hdj le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have h1 : ‖ContinuousLinearMap.apply ℝ ℂ (axis a : E n)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    have : ‖(ContinuousLinearMap.apply ℝ ℂ (axis a : E n)) L‖ ≤ ‖L‖ * ‖(axis a : E n)‖ :=
      L.le_opNorm _
    simpa [axis] using this
  calc _ ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) f z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ K := by rw [one_mul]; exact h.2 (j + 1) (by omega) z hz

theorem evalSum_flatMap {α : Type*} (w : E n → ℂ) (l : List α) (f : α → List (Term n)) (z : E n) :
    evalSum w (l.flatMap f) z = (l.map fun x => evalSum w (f x) z).sum := by
  induction l with
  | nil => simp [evalSum_nil]
  | cons x l ih => simp [List.flatMap_cons, evalSum_append, ih]

theorem sum_finRange {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm

theorem clm_sum_apply {ι : Type*} (s : Finset ι) (f : ι → E n →L[ℝ] ℂ) (v : E n) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  simpa using map_sum (ContinuousLinearMap.apply ℝ ℂ v) f s

theorem length_flatMap_d (a : Fin n) (ts : List (Term n)) :
    (ts.flatMap (Term.d a)).length = 2 * ts.length := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [List.flatMap_cons, Term.d, ih]; omega

theorem length_first {α : Type*} (f : Fin n → Fin n → α) :
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => f i j).length = n * n := by
  simp [List.length_flatMap, List.length_map, List.length_finRange]

/-- Bound on the number of terms. -/
def Mlen (n : ℕ) : ℕ → ℕ
  | 0 => n + 1
  | L + 1 => n * n + 2 * Mlen n L

theorem lift {S : Set (E n)} (hS : IsOpen S) {w : E n → ℂ} (hw : ContDiffOn ℝ ∞ w S)
    {m : E n → Matrix (Fin n) (Fin n) ℝ} {b : E n → Fin n → ℂ} {c : E n → ℂ} {N : ℕ} {K : ℝ}
    (hm : ∀ i j, Good S N K (fun z => (m z i j : ℂ))) (hb : ∀ i, Good S N K (fun z => b z i))
    (hc : Good S N K c)
    (heq : ∀ z ∈ S, ∑ i, ∑ j, (m z i j : ℂ) * jet w 2 ![i, j] z =
      ∑ i, b z i * jet w 1 ![i] z + c z * w z) :
    ∀ L ≤ N, ∀ p : Fin L → Fin n, ∃ ts : List (Term n),
      (∀ z ∈ S, ∑ i, ∑ j, (m z i j : ℂ) * jet w (L + 2) (Fin.cons i (Fin.cons j p)) z =
        evalSum w ts z) ∧
      (∀ t ∈ ts, Good S (N - L) K t.coef ∧ t.top ≤ L + 1) ∧ ts.length ≤ Mlen n L := by
  intro L
  induction L with
  | zero =>
    intro _ p
    refine ⟨(List.finRange n).map (fun i => (⟨fun z => b z i, 0, p, some i⟩ : Term n)) ++
      [⟨c, 0, p, none⟩], ?_, ?_, ?_⟩
    · intro z hz
      have hp2 : ∀ i j, (Fin.cons i (Fin.cons j p) : Fin (0 + 2) → Fin n) = ![i, j] := by
        intro i j; funext k; fin_cases k <;> rfl
      have hp1 : ∀ i, (Fin.cons i p : Fin (0 + 1) → Fin n) = ![i] := by
        intro i; funext k; fin_cases k; rfl
      simp only [hp2]
      rw [heq z hz, evalSum_append, evalSum_cons, evalSum_nil, add_zero]
      have h0 : jet w 0 p z = w z := by simp [jet]
      simp only [evalSum, List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, Term.eval, Function.comp_def, hp1, h0]
      rw [sum_finRange]
    · intro t ht
      simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨i, _, rfl⟩ | rfl
      · exact ⟨by simpa using hb i, by simp [Term.top]⟩
      · exact ⟨by simpa using hc, by simp [Term.top]⟩
    · simp [Mlen]
  | succ L ih =>
    intro hL p
    obtain ⟨a, p', rfl⟩ : ∃ a p', p = Fin.cons a p' :=
      ⟨p 0, Fin.tail p, (Fin.cons_self_tail p).symm⟩
    have hLN : L ≤ N := Nat.le_of_succ_le hL
    obtain ⟨ts', hE', hG', hlen'⟩ := ih hLN p'
    refine ⟨(List.finRange n).flatMap (fun i => (List.finRange n).map fun j =>
      (⟨fun z => -(fderiv ℝ (fun y => (m y i j : ℂ)) z (axis a)), L + 1, Fin.cons j p',
        some i⟩ : Term n)) ++ ts'.flatMap (Term.d a), ?_, ?_, ?_⟩
    · intro z hz
      have hdiffm : ∀ i j, DifferentiableAt ℝ (fun y => (m y i j : ℂ)) z := fun i j =>
        ((hm i j).1.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
      let T : Fin n → Fin n → Term n := fun i j =>
        ⟨fun y => (m y i j : ℂ), L + 2, Fin.cons i (Fin.cons j p'), none⟩
      have hTd : ∀ i j, DifferentiableAt ℝ (fun y => (T i j).eval w y) z := fun i j =>
        term_differentiableAt (hw.contDiffAt (hS.mem_nhds hz)) (T i j) (hdiffm i j)
      have hT : ∀ i j, fderiv ℝ (fun y => (T i j).eval w y) z (axis a) =
          evalSum w ((T i j).d a) z := fun i j => term_fderiv hS hw hz (T i j) (hdiffm i j) a
      have hD : fderiv ℝ (fun y => ∑ i, ∑ j, (T i j).eval w y) z (axis a) =
          ∑ i, ∑ j, evalSum w ((T i j).d a) z := by
        rw [fderiv_fun_sum (fun i _ => DifferentiableAt.fun_sum fun j _ => hTd i j)]
        rw [clm_sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fderiv_fun_sum (fun j _ => hTd i j), clm_sum_apply]
        exact Finset.sum_congr rfl fun j _ => hT i j
      have hev : (fun y => ∑ i, ∑ j, (T i j).eval w y) =ᶠ[nhds z] fun y => evalSum w ts' y :=
        Filter.eventuallyEq_of_mem (hS.mem_nhds hz) fun y hy => hE' y hy
      have hR : fderiv ℝ (fun y => evalSum w ts' y) z (axis a) =
          evalSum w (ts'.flatMap (Term.d a)) z :=
        evalSum_fderiv hS hw hz a ts' fun t ht =>
          (((hG' t ht).1.1).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
      have key : ∑ i, ∑ j, evalSum w ((T i j).d a) z = evalSum w (ts'.flatMap (Term.d a)) z := by
        rw [← hD, hev.fderiv_eq, hR]
      have hswap : ∀ i j, jet w (L + 1 + 2) (Fin.cons i (Fin.cons j (Fin.cons a p'))) z =
          jet w (L + 2 + 1) (Fin.cons a (Fin.cons i (Fin.cons j p'))) z := by
        intro i j
        have h1 : jet w (L + 1 + 2) (Fin.cons a (Fin.cons i (Fin.cons j p'))) z =
            jet w (L + 1 + 2) (Fin.cons i (Fin.cons a (Fin.cons j p'))) z :=
          jet_swap hS hw hz (L + 1) (Fin.cons j p') a i
        have h2 : jet w (L + 3) (Fin.cons i (Fin.cons a (Fin.cons j p'))) z =
            jet w (L + 3) (Fin.cons i (Fin.cons j (Fin.cons a p'))) z :=
          jet_swap_deep hS hw hz L p' i a j
        exact (h2.symm.trans h1.symm)
      have hfirst : evalSum w ((List.finRange n).flatMap (fun i => (List.finRange n).map fun j =>
          (⟨fun z => -(fderiv ℝ (fun y => (m y i j : ℂ)) z (axis a)), L + 1, Fin.cons j p',
            some i⟩ : Term n))) z =
          ∑ i, ∑ j, -(fderiv ℝ (fun y => (m y i j : ℂ)) z (axis a)) *
            jet w (L + 1 + 1) (Fin.cons i (Fin.cons j p')) z := by
        rw [evalSum_flatMap, sum_finRange]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold evalSum
        rw [List.map_map, sum_finRange]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Term.eval]
      rw [evalSum_append, hfirst, ← key]
      simp only [Term.d, evalSum, T, Term.eval, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Finset.sum_add_distrib, hswap, neg_mul, Finset.sum_neg_distrib]
      ring
    · intro t ht
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at ht
      rcases ht with ⟨i, _, j, _, rfl⟩ | ⟨t0, ht0, ht⟩
      · refine ⟨?_, by simp [Term.top]⟩
        have h1 : Good S (N - (L + 1) + 1) K (fun z => (m z i j : ℂ)) :=
          (hm i j).mono (by omega)
        exact (h1.fderiv_axis hS a).neg
      · obtain ⟨hg0, htop0⟩ := hG' t0 ht0
        refine ⟨?_, (Term.top_d a t0 t ht).trans (by omega)⟩
        simp only [Term.d, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · have h1 : Good S (N - (L + 1) + 1) K t0.coef := hg0.mono (by omega)
          exact h1.fderiv_axis hS a
        · exact hg0.mono (by omega)
    · rw [List.length_append, length_first, length_flatMap_d]
      simp only [Mlen]
      omega

theorem norm_jet_le (w : E n → ℂ) (m : ℕ) (p : Fin m → Fin n) (z : E n) :
    ‖jet w m p z‖ ≤ ‖iteratedFDeriv ℝ m w z‖ := by
  unfold jet
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have : ∏ j, ‖(axis (p j) : E n)‖ = 1 := by simp [axis]
  rw [this, mul_one]

theorem norm_eval_le (w : E n → ℂ) (t : Term n) (z : E n) {K : ℝ} (hK : ‖t.coef z‖ ≤ K) :
    ‖t.eval w z‖ ≤ K * ‖iteratedFDeriv ℝ t.top w z‖ := by
  cases hd : t.dir with
  | none =>
    have htop : t.top = t.m := by simp [Term.top, hd]
    rw [htop]
    simp only [Term.eval, hd]
    rw [norm_mul]
    exact mul_le_mul hK (norm_jet_le w _ _ z) (norm_nonneg _) ((norm_nonneg _).trans hK)
  | some i =>
    have htop : t.top = t.m + 1 := by simp [Term.top, hd]
    rw [htop]
    simp only [Term.eval, hd]
    rw [norm_mul]
    exact mul_le_mul hK (norm_jet_le w _ _ z) (norm_nonneg _) ((norm_nonneg _).trans hK)

theorem norm_evalSum_le (w : E n → ℂ) (z : E n) {K : ℝ} (hK0 : 0 ≤ K) {T : ℕ}
    (ts : List (Term n)) (h : ∀ t ∈ ts, ‖t.coef z‖ ≤ K ∧ t.top ≤ T) :
    ‖evalSum w ts z‖ ≤ ts.length * K * ∑ j ∈ Finset.range (T + 1), ‖iteratedFDeriv ℝ j w z‖ := by
  induction ts with
  | nil => simp [evalSum]
  | cons t ts ih =>
    rw [evalSum_cons]
    obtain ⟨h1, h2⟩ := h t (by simp)
    have h3 := ih fun u hu => h u (by simp [hu])
    have h4 : ‖t.eval w z‖ ≤ K * ∑ j ∈ Finset.range (T + 1), ‖iteratedFDeriv ℝ j w z‖ := by
      refine (norm_eval_le w t z h1).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j w z‖)
        (fun j _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h2))
    calc _ ≤ ‖t.eval w z‖ + ‖evalSum w ts z‖ := norm_add_le _ _
      _ ≤ _ := by
        have : ((t :: ts).length : ℝ) * K * ∑ j ∈ Finset.range (T + 1), ‖iteratedFDeriv ℝ j w z‖ =
          K * ∑ j ∈ Finset.range (T + 1), ‖iteratedFDeriv ℝ j w z‖ +
            (ts.length : ℝ) * K * ∑ j ∈ Finset.range (T + 1), ‖iteratedFDeriv ℝ j w z‖ := by
          simp only [List.length_cons]; push_cast; ring
        rw [this]
        exact add_le_add h4 h3

end LocalCalderon.Thm21.GB.SM
