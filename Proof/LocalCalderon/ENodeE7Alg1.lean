module

public import Proof.LocalCalderon.ENodeE7Seq
public import Proof.LocalCalderon.ENodeE7Symb
import Mathlib

/-! # E7 algebra, part 1: the cubic and quadratic coefficients of `ℰ`

At the contact points `y j`, given `|j³X| + |j³Y'| = O(d)`, `|j²X| = o(d)` and `|j³ ℰ(x^ν)| = o(d)`
for `|ν| ≤ 3`, we get `|j³(Y' - X)| = o(d)` (TeX (fielddiff)) and, for symmetric `D`,
`|j²(C + ∂X + (∂X)ᵀ - (div X) I)| = o(d)` (TeX (second)). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- `C = D₂ - D₁`. -/
def Cm (F : CaseI n) (a b : Fin n) (x : E n) : ℂ := F.D 1 x a b - F.D 0 x a b

/-- `div X`. -/
def divX (F : CaseI n) (x : E n) : ℂ := ∑ l, d1 (F.X l) l x

/-- `∂_b X_a + ∂_a X_b`. -/
def Kx (F : CaseI n) (a b : Fin n) (x : E n) : ℂ := d1 (F.X a) b x + d1 (F.X b) a x

/-- `C + ∂X + (∂X)ᵀ - (div X) I`. -/
def Ex (F : CaseI n) (a b : Fin n) (x : E n) : ℂ := Cm F a b x + Kx F a b x - dl a b * divX F x

theorem dl_comm (a b : Fin n) : dl a b = dl b a := by
  unfold dl; by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

variable {Fs : ℕ → CaseI n} {y : ℕ → E n} {d : ℕ → ℝ}

section
variable (hC : CaseI.Conv Fs) {R : ℝ} (hR : ∀ j, ∀ x ∈ (Fs j).S.C.Ω, ‖x‖ ≤ R)
  (hy : ∀ j, y j ∈ (Fs j).S.C.Ω) (hd : ∀ j, 0 ≤ d j)
include hC hR hy hd

theorem BB_U (a : Fin 2) (l : Fin n) : BB Fs (fun j => (Fs j).U a l) :=
  ((SS_Um hC a l).toBB.add (BB_coord hR l)).congr fun _ _ _ => by simp

theorem BB_V (a : Fin 2) (l : Fin n) : BB Fs (fun j => (Fs j).V a l) :=
  ((SS_Vm hC a l).toBB.add (BB_coord hR l)).congr fun _ _ _ => by simp

theorem SS_Cm (a b : Fin n) : SS Fs (fun j => Cm (Fs j) a b) :=
  ((SS_Dm hC 1 a b).sub (SS_Dm hC 0 a b)).congr fun _ _ _ => by simp [Cm]

omit hC hR in
theorem Lo_Yv {hX : ∀ l, Lo Fs y d 2 (fun j => (Fs j).X l)}
    (hYX : ∀ c, Lo Fs y d 3 (fun j z => (Fs j).Yv c z - (Fs j).X c z)) (l : Fin n)
    (hYs : Sm Fs (fun j => (Fs j).Yv l)) : Lo Fs y d 2 (fun j => (Fs j).Yv l) :=
  (((hYX l).mono hy hd (by norm_num)).add hy hd (hX l)).congr hy hd fun _ _ _ => by simp

/-- (fielddiff): `|j³(Y' - X)| = o(d)`. -/
theorem lo_YX (hX3 : ∀ l, Ob Fs y d 3 (fun j => (Fs j).X l))
    (hY3 : ∀ l, Ob Fs y d 3 (fun j => (Fs j).Yv l))
    (hT1 : ∀ c, Lo Fs y d 3 (fun j => gE (Fs j) (p1 c)))
    (hT2 : ∀ a b, Lo Fs y d 3 (fun j => gE (Fs j) (p2 a b)))
    (hT3 : ∀ c, Lo Fs y d 3 (fun j => gE (Fs j) (p3 c))) (c : Fin n) :
    Lo Fs y d 3 (fun j z => (Fs j).Yv c z - (Fs j).X c z) := by
  have b3 : BB Fs (fun _ z => 3 * coordC c z) := (BB.const 3).mul (BB_coord hR c)
  have b3' : BB Fs (fun _ z => 3 * coordC c z ^ 2) :=
    ((BB.const 3).mul ((BB_coord hR c).mul (BB_coord hR c))).congr fun _ _ _ => by ring
  have h1 : Lo Fs y d 3 (fun j z => gE (Fs j) (p3 c) z - 3 * coordC c z * gE (Fs j) (p2 c c) z +
      3 * coordC c z ^ 2 * gE (Fs j) (p1 c) z) :=
    ((hT3 c).sub hy hd (b3.mul_Lo hy hd (hT2 c c))).add hy hd (b3'.mul_Lo hy hd (hT1 c))
  have h2 : Lo Fs y d 3 (fun j z => (1 / 6 : ℂ) * (6 * (-((Fs j).D 0 z c c * (Fs j).X c z) +
      (Fs j).D 1 z c c * (Fs j).Yv c z))) :=
    (BB.const (1 / 6 : ℂ)).mul_Lo hy hd (h1.congr hy hd fun j x hx => H3_eq hx c)
  have h3 : Lo Fs y d 3 (fun j z => ((Fs j).D 0 z c c - dl c c) * (Fs j).X c z) :=
    (SS_Dm hC 0 c c).mul_Ob hy hd (hX3 c)
  have h4 : Lo Fs y d 3 (fun j z => ((Fs j).D 1 z c c - dl c c) * (Fs j).Yv c z) :=
    (SS_Dm hC 1 c c).mul_Ob hy hd (hY3 c)
  refine ((h2.add hy hd h3).sub hy hd h4).congr hy hd fun j x _ => ?_
  simp only [dl, ite_true]
  ring

/-- (second) for symmetric `D`. -/
theorem lo_Ex (hsym : ∀ j a, ∀ x ∈ (Fs j).S.C.Ω, ∀ i k, (Fs j).D a x i k = (Fs j).D a x k i)
    (hX3 : ∀ l, Ob Fs y d 3 (fun j => (Fs j).X l))
    (hY3 : ∀ l, Ob Fs y d 3 (fun j => (Fs j).Yv l))
    (hX2 : ∀ l, Lo Fs y d 2 (fun j => (Fs j).X l))
    (hYX : ∀ c, Lo Fs y d 3 (fun j z => (Fs j).Yv c z - (Fs j).X c z))
    (hT1 : ∀ c, Lo Fs y d 3 (fun j => gE (Fs j) (p1 c)))
    (hT2 : ∀ a b, Lo Fs y d 3 (fun j => gE (Fs j) (p2 a b))) (a b : Fin n) :
    Lo Fs y d 2 (fun j => Ex (Fs j) a b) := by
  have hO : ∀ j, IsOpen ((Fs j).S.C.Ω : Set (E n)) := fun j => (Fs j).S.C.Ω.isOpen
  have hXs : ∀ l, Sm Fs (fun j => (Fs j).X l) := fun l => (hX3 l).1
  have hYs : ∀ l, Sm Fs (fun j => (Fs j).Yv l) := fun l => (hY3 l).1
  have hY2 : ∀ l, Lo Fs y d 2 (fun j => (Fs j).Yv l) := fun l =>
    Lo_Yv (hX := hX2) hy hd hYX l (hYs l)
  -- the symbol `H2R`
  have hH : Lo Fs y d 2 (fun j z => H2R (Fs j) z a b) := by
    have ba : BB Fs (fun _ z => coordC b z) := BB_coord hR b
    have aa : BB Fs (fun _ z => -coordC a z) := (BB_coord hR a).neg
    have h1 : Lo Fs y d 3 (fun j z => gE (Fs j) (p2 a b) z - coordC b z * gE (Fs j) (p1 a) z +
        (-coordC a z) * gE (Fs j) (p1 b) z) :=
      ((hT2 a b).sub hy hd (ba.mul_Lo hy hd (hT1 a))).add hy hd (aa.mul_Lo hy hd (hT1 b))
    exact (h1.congr hy hd fun j x hx => H2_eq hx a b).mono hy hd (by norm_num)
  -- the error terms
  have eX : ∀ (p q r : Fin n), Lo Fs y d 2
      (fun j z => ((Fs j).D 0 z p q - dl p q) * d1 ((Fs j).X r) q z) := fun p q r =>
    (SS_Dm hC 0 p q).mul_Ob hy hd ((hX3 r).d1 hy hd q)
  have eX' : ∀ (p q r : Fin n), Lo Fs y d 2
      (fun j z => ((Fs j).D 0 z q p - dl q p) * d1 ((Fs j).X r) q z) := fun p q r =>
    (SS_Dm hC 0 q p).mul_Ob hy hd ((hX3 r).d1 hy hd q)
  have eS : ∀ p r, Lo Fs y d 2 (fun j z => ∑ q, ((Fs j).D 0 z p q - dl p q) * d1 ((Fs j).X r) q z +
      ∑ q, ((Fs j).D 0 z q p - dl q p) * d1 ((Fs j).X r) q z) := fun p r =>
    (Lo.sum hy hd Finset.univ fun q => eX p q r).add hy hd (Lo.sum hy hd Finset.univ fun q => eX' p q r)
  have eB : Lo Fs y d 2 (fun j z => bt (Fs j) 0 z b * (Fs j).X a z + bt (Fs j) 0 z a * (Fs j).X b z) :=
    ((BB_bt hC 0 b).mul_Lo hy hd (hX2 a)).add hy hd ((BB_bt hC 0 a).mul_Lo hy hd (hX2 b))
  have hdivY : Ob Fs y d 2 (fun j z => ∑ l, d1 ((Fs j).Yv l) l z) :=
    Ob.sum hy hd Finset.univ fun l => (hY3 l).d1 hy hd l
  have eY1 : Lo Fs y d 2 (fun j z => (∑ l, d1 ((Fs j).Yv l) l z) *
      (((Fs j).D 1 z b a - dl b a) + ((Fs j).D 1 z a b - dl a b))) :=
    hdivY.mul_SS hy hd ((SS_Dm hC 1 b a).add (SS_Dm hC 1 a b))
  have eY2 : Lo Fs y d 2 (fun j z => (2 * dl a b) *
      (∑ l, d1 ((Fs j).Yv l) l z - ∑ l, d1 ((Fs j).X l) l z)) := by
    refine (BB.const (2 * dl a b)).mul_Lo hy hd ?_
    refine (Lo.sum hy hd Finset.univ fun l => (hYX l).d1 hy hd l).congr hy hd fun j x hx => ?_
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ =>
      d1_sub_on (hO j) ((hYs l) j) ((hXs l) j) hx l
  have eY3 : Lo Fs y d 2 (fun j z => ∑ l, (Fs j).Yv l z *
      (d1 (fun w => (Fs j).D 1 w b a) l z + d1 (fun w => (Fs j).D 1 w a b) l z)) :=
    Lo.sum hy hd Finset.univ fun l => (hY2 l).mul_BB hy hd
      (((BB_D hC 1 b a).d1 l).add ((BB_D hC 1 a b).d1 l))
  have eY4 : Lo Fs y d 2 (fun j z => (Fs j).Yv b z * bt (Fs j) 1 z a +
      (Fs j).Yv a z * bt (Fs j) 1 z b) :=
    ((hY2 b).mul_BB hy hd (BB_bt hC 1 a)).add hy hd ((hY2 a).mul_BB hy hd (BB_bt hC 1 b))
  have hall := ((((((eS b a).add hy hd (eS a b)).neg hy hd).add hy hd eB).add hy hd
    ((eY1.add hy hd eY2).add hy hd eY3)).sub hy hd eY4).sub hy hd hH
  refine ((BB.const (1 / 2 : ℂ)).mul_Lo hy hd hall).congr hy hd fun j x hx => ?_
  have hs1 := hsym j 1 x hx a b
  have hs0 := hsym j 0 x hx a b
  simp only [H2R, Ex, Cm, Kx, divX, dl, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hs1, hs0]
  by_cases hab : a = b
  · subst hab; simp only [ite_true]; ring
  · simp only [if_neg hab, if_neg (Ne.symm hab)]; ring

end

end LocalCalderon.Thm21.Geom.E7
