module

public import Proof.LocalCalderon.ENodeE7Alg1
public import Proof.LocalCalderon.LemCubic
public import Proof.LocalCalderon.ENodeE7Contact
import Mathlib

/-! # E7 algebra, part 2: the conformal Killing form and the contradiction

The matrices `D_j / tr D_j` are real, so the trace-free part of `Im C` is negligible; by (second)
this is `𝒦_I(Im X)` (TeX 1405–1418).  `lem_cubic` with `g = I` then bounds `j³ Im X`, and
`Re X = Σ Im Xᵢ ∂ᵢ Im U₂` because `U₂ - U₁` is purely imaginary.  Hence `|j³X| = o(d)`, and all
terms of `J(y)` are `o(d)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology
open scoped ContDiff ComplexConjugate

variable {n : ℕ}

/-- `tr C`. -/
def trC (F : CaseI n) (x : E n) : ℂ := ∑ i, Cm F i i x

/-- `tr D_a`. -/
def trD (F : CaseI n) (a : Fin 2) (x : E n) : ℂ := ∑ i, F.D a x i i

/-- `n C + I conj(tr C)`; its imaginary part is the trace-free part of `Im C`. -/
def Gm (F : CaseI n) (a b : Fin n) (x : E n) : ℂ := n * Cm F a b x + dl a b * conj (trC F x)

/-- The error in `Im Gm = 0`. -/
def Er (F : CaseI n) (a b : Fin n) (x : E n) : ℂ :=
  (F.D 0 x a b - dl a b) * conj (trC F x) + Cm F a b x * conj (trD F 0 x - n) +
    Cm F a b x * conj (trC F x)

theorem realD (F : CaseI n) (a : Fin 2) {x : E n} (hx : x ∈ F.S.C.Ω) (i k : Fin n) :
    (F.D a x i k * conj (trD F a x)).im = 0 := by
  obtain ⟨om, Mr, h⟩ := F.real a
  unfold trD
  simp only [h x hx, cplx, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have e : om x * ((Mr x i k : ℝ) : ℂ) * conj (∑ i', om x * ((Mr x i' i' : ℝ) : ℂ)) =
      ((Complex.normSq (om x) * Mr x i k * ∑ i', Mr x i' i' : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, map_mul, ← Complex.ofReal_sum, Complex.conj_ofReal]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [e, Complex.ofReal_im]

theorem Gm_im (F : CaseI n) {x : E n} (hx : x ∈ F.S.C.Ω) (a b : Fin n) :
    ((Gm F a b x).im : ℂ) = -((Er F a b x).im : ℂ) := by
  have e : Gm F a b x = (F.D 1 x a b * conj (trD F 1 x) - F.D 0 x a b * conj (trD F 0 x)) -
      Er F a b x := by
    have ht : trD F 1 x = trD F 0 x + trC F x := by
      simp only [trD, trC, Cm, Finset.sum_sub_distrib]; ring
    have hD : F.D 1 x a b = F.D 0 x a b + Cm F a b x := by simp only [Cm]; ring
    rw [ht, hD]
    simp only [Gm, Er, map_add, map_sub, map_natCast]
    ring
  rw [e, Complex.sub_im, Complex.sub_im, realD F 1 hx, realD F 0 hx]
  push_cast; ring

theorem trE_eq (F : CaseI n) (x : E n) :
    ∑ i, Ex F i i x = trC F x + (2 - n) * divX F x := by
  simp only [Ex, Kx, trC, divX, dl, ite_true, one_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem d1_im {f : E n → ℂ} {x : E n} (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    d1 (fun z => ((f z).im : ℂ)) i x = ((d1 f i x).im : ℂ) := by
  have h := ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp x hf.hasFDerivAt)
  unfold d1
  rw [show (fun z => ((f z).im : ℂ)) = (Complex.ofRealCLM.comp Complex.imCLM) ∘ f from rfl,
    h.fderiv]
  rfl

/-- `𝒦_I Z` for the Euclidean metric. -/
theorem confK_one (Z : Fin n → E n → ℂ) (a b : Fin n) (x : E n) :
    confKilling (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) Z a b x =
      d1 (Z b) a x + d1 (Z a) b x - (2 / n : ℂ) * (∑ k, d1 (Z k) k x) * dl a b := by
  simp only [confKilling, d1_const_g, Matrix.one_apply, apply_ite (fun t : ℝ => (t : ℂ)),
    Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, zero_add,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    add_zero, dl]

theorem confK_eq (F : CaseI n) {x : E n} (hx : x ∈ F.S.C.Ω) (hn : (n : ℂ) ≠ 0) (a b : Fin n) :
    confKilling (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun k z => ((F.X k z).im : ℂ)) a b x =
      (1 / n : ℂ) * ((((n : ℂ) * Ex F a b x + dl a b * conj (∑ i, Ex F i i x)).im : ℂ) -
        ((Gm F a b x).im : ℂ)) := by
  have hd : ∀ k i, d1 (fun z => ((F.X k z).im : ℂ)) i x = ((d1 (F.X k) i x).im : ℂ) := fun k i =>
    d1_im (dAt F.S.C.Ω.isOpen (F.smooth.2.2.2.2.1 k) hx) i
  rw [confK_one, trE_eq]
  simp only [hd]
  field_simp
  simp only [Gm, Ex, Kx, divX, dl]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, one_mul, map_add, map_mul, map_sub, map_natCast, map_ofNat]
    apply Complex.ext <;> simp [Complex.mul_im, Complex.mul_re] <;> ring
  · simp only [hab, if_false, zero_mul, add_zero, mul_zero, sub_zero]
    apply Complex.ext <;> simp [Complex.mul_im, Complex.mul_re] <;> ring

theorem d1_re {f : E n → ℂ} {x : E n} (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    d1 (fun z => ((f z).re : ℂ)) i x = ((d1 f i x).re : ℂ) := by
  have h := ((Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp x hf.hasFDerivAt)
  unfold d1
  rw [show (fun z => ((f z).re : ℂ)) = (Complex.ofRealCLM.comp Complex.reCLM) ∘ f from rfl,
    h.fderiv]
  rfl

theorem re_d1_zero {O : Set (E n)} (hO : IsOpen O) {f : E n → ℂ} {x : E n} (hx : x ∈ O)
    (hf : DifferentiableAt ℝ f x) (h0 : ∀ z ∈ O, (f z).re = 0) (i : Fin n) :
    (d1 f i x).re = 0 := by
  have h1 := d1_re hf i
  rw [d1_congr_on hO (g := fun _ => (0 : ℂ)) (fun z hz => by simp [h0 z hz]) hx i,
    d1_const_g] at h1
  have h2 : ((d1 f i x).re : ℂ) = 0 := h1.symm
  exact_mod_cast h2

/-- `Re X_l = Σᵢ Im Xᵢ ∂ᵢ Im U₂ₗ`, since `U₂ - U₁` is purely imaginary. -/
theorem reX_eq (F : CaseI n) {x : E n} (hx : x ∈ F.S.C.Ω) (l : Fin n) :
    ((F.X l x).re : ℂ) = ∑ i, ((F.X i x).im : ℂ) *
      ((d1 (fun z => F.U 1 l z - coordC l z) i x).im : ℂ) := by
  have hO := F.S.C.Ω.isOpen
  have hU := F.smooth.2.2.1 1 l
  have hc : ContDiffOn ℝ ∞ (fun z => coordC l z) F.S.C.Ω := (coordC l).contDiff.contDiffOn
  have hw0 : ∀ i, (d1 (fun z => F.U 1 l z - coordC l z) i x).re = 0 := fun i =>
    re_d1_zero hO hx (dAt hO (hU.sub hc) hx) (fun z hz => by
      simp [F.re 1 l z hz, coordC_apply]) i
  have e : ∀ i, d1 (F.U 1 l) i x = d1 (fun z => F.U 1 l z - coordC l z) i x + dl i l := by
    intro i
    rw [d1_sub_on hO hU hc hx, d1_coord_g]; ring
  have hX := F.Xdef l x hx
  simp only [e, mul_add, Finset.sum_add_distrib, dl, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hX
  have hre := congrArg Complex.re hX
  rw [Complex.add_re, Complex.sub_re, F.re 1 l x hx, F.re 0 l x hx, Complex.re_sum] at hre
  simp only [Complex.mul_re, hw0, mul_zero, zero_sub, Finset.sum_neg_distrib, sub_self] at hre
  have h3 : (F.X l x).re = ∑ i, (F.X i x).im * (d1 (fun z => F.U 1 l z - coordC l z) i x).im := by
    linarith
  rw [h3]; push_cast; rfl

variable {Fs : ℕ → CaseI n} {y : ℕ → E n} {d : ℕ → ℝ} {k : ℕ} {f : ℕ → E n → ℂ}

theorem Lo.conj (hy : ∀ j, y j ∈ (Fs j).S.C.Ω) (hf : Lo Fs y d k f) :
    Lo Fs y d k (fun j z => (starRingEnd ℂ) (f j z)) :=
  ⟨fun j => Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hf.1 j),
    hf.2.of_le fun j => jn_conj (hf.1.at hy j)⟩

theorem jn_three (f : E n → ℂ) (x : E n) :
    jn 3 f x = jn 2 f x + ‖iteratedFDeriv ℝ 3 f x‖ := by
  unfold jn; rw [Finset.sum_range_succ]

section
variable (hn : 3 ≤ n) (hC : CaseI.Conv Fs) {R : ℝ} (hR : ∀ j, ∀ x ∈ (Fs j).S.C.Ω, ‖x‖ ≤ R)
  (hy : ∀ j, y j ∈ (Fs j).S.C.Ω) (hd : ∀ j, 0 ≤ d j)
  (hsym : ∀ j a, ∀ x ∈ (Fs j).S.C.Ω, ∀ i k, (Fs j).D a x i k = (Fs j).D a x k i)
  (hX3 : ∀ l, Ob Fs y d 3 (fun j => (Fs j).X l))
  (hY3 : ∀ l, Ob Fs y d 3 (fun j => (Fs j).Yv l))
  (hX2 : ∀ l, Lo Fs y d 2 (fun j => (Fs j).X l))
  (hT1 : ∀ c, Lo Fs y d 3 (fun j => gE (Fs j) (p1 c)))
  (hT2 : ∀ a b, Lo Fs y d 3 (fun j => gE (Fs j) (p2 a b)))
  (hT3 : ∀ c, Lo Fs y d 3 (fun j => gE (Fs j) (p3 c)))
include hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3

theorem lo_Ex' (a b : Fin n) : Lo Fs y d 2 (fun j => Ex (Fs j) a b) :=
  lo_Ex hC hR hy hd hsym hX3 hY3 hX2 (lo_YX hC hR hy hd hX3 hY3 hT1 hT2 hT3) hT1 hT2 a b

theorem ob_Kx (a b : Fin n) : Ob Fs y d 2 (fun j => Kx (Fs j) a b) :=
  ((hX3 a).d1 hy hd b).add hy hd ((hX3 b).d1 hy hd a)

theorem ob_divX : Ob Fs y d 2 (fun j => divX (Fs j)) :=
  Ob.sum hy hd Finset.univ fun l => (hX3 l).d1 hy hd l

theorem ob_Cm (a b : Fin n) : Ob Fs y d 2 (fun j => Cm (Fs j) a b) :=
  ((((lo_Ex' hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3 a b).toOb hy hd).sub hy hd
    (ob_Kx hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3 a b)).add hy hd
    ((BB.const (dl a b)).mul_Ob hy hd (ob_divX hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3))).congr
    hy hd fun j x _ => by simp only [Ex]; ring

theorem lo_ImG (a b : Fin n) : Lo Fs y d 2 (fun j z => ((Gm (Fs j) a b z).im : ℂ)) := by
  have htr : Ob Fs y d 2 (fun j z => (starRingEnd ℂ) (trC (Fs j) z)) :=
    (Ob.sum hy hd Finset.univ fun i =>
      ob_Cm hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3 i i).conj hy hd
  have t1 : Lo Fs y d 2 (fun j z => ((Fs j).D 0 z a b - dl a b) *
      (starRingEnd ℂ) (trC (Fs j) z)) := (SS_Dm hC 0 a b).mul_Ob hy hd htr
  have hsD : SS Fs (fun j z => (starRingEnd ℂ) (trD (Fs j) 0 z - n)) :=
    ((SS.sum Finset.univ fun i => SS_Dm hC 0 i i).conj).congr fun j x _ => by
      simp only [trD, Finset.sum_sub_distrib, ite_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
  have t2 : Lo Fs y d 2 (fun j z => Cm (Fs j) a b z * (starRingEnd ℂ) (trD (Fs j) 0 z - n)) :=
    (ob_Cm hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3 a b).mul_SS hy hd hsD
  have t3 : Lo Fs y d 2 (fun j z => Cm (Fs j) a b z * (starRingEnd ℂ) (trC (Fs j) z)) :=
    (SS_Cm hC hR hy hd a b).mul_Ob hy hd htr
  refine ((((t1.add hy hd t2).add hy hd t3).im hy hd).neg hy hd).congr hy hd fun j x hx => ?_
  rw [Gm_im (Fs j) hx a b]
  rfl

theorem lo_confK (a b : Fin n) : Lo Fs y d 2 (fun j =>
    confKilling (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun k z => (((Fs j).X k z).im : ℂ)) a b) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hE := lo_Ex' hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3
  have h1 : Lo Fs y d 2 (fun j z => (n : ℂ) * Ex (Fs j) a b z +
      dl a b * (starRingEnd ℂ) (∑ i, Ex (Fs j) i i z)) :=
    ((BB.const (n : ℂ)).mul_Lo hy hd (hE a b)).add hy hd ((BB.const (dl a b)).mul_Lo hy hd
      ((Lo.sum hy hd Finset.univ fun i => hE i i).conj hy))
  refine ((BB.const (1 / n : ℂ)).mul_Lo hy hd ((h1.im hy hd).sub hy hd
    (lo_ImG hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3 a b))).congr hy hd fun j x hx => ?_
  exact (confK_eq (Fs j) hx hn0 a b).symm

theorem lo_ImX (l : Fin n) : Lo Fs y d 3 (fun j z => (((Fs j).X l z).im : ℂ)) := by
  obtain ⟨Ccub, hcub⟩ := lem_cubic (n := n) hn (fun _ => 1) one_pos
  have hZ2 : ∀ k, Lo Fs y d 2 (fun j z => (((Fs j).X k z).im : ℂ)) := fun k => (hX2 k).im hy hd
  have hK := lo_confK hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3
  refine ⟨(hZ2 l).1, ?_⟩
  have hsum : LO atTop d (fun j => jn 2 (fun z => (((Fs j).X l z).im : ℂ)) (y j) +
      max Ccub 0 * ((∑ a, ∑ b, jn 2 (confKilling (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun k z => (((Fs j).X k z).im : ℂ)) a b) (y j)) +
        ∑ k, jn 2 (fun z => (((Fs j).X k z).im : ℂ)) (y j))) :=
    (hZ2 l).2.add (LO.const_mul hd ((LO.sum hd Finset.univ fun a _ => LO.sum hd Finset.univ
      fun b _ => (hK a b).2).add (LO.sum hd Finset.univ fun k _ => (hZ2 k).2)) (le_max_right _ _))
  refine hsum.of_le fun j => ?_
  rw [jn_three]
  gcongr
  have hc := hcub (fun _ => 1) (fun k z => (((Fs j).X k z).im : ℂ)) (y j)
    (fun _ _ => contDiffAt_const) (fun k => ((hZ2 k).1.at hy j))
    (fun i i' q _ => by
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq
        rw [norm_iteratedFDeriv_zero, Matrix.one_apply]
        split_ifs <;> simp
      · rw [iteratedFDeriv_const_of_ne hq.ne']; simp)
    (fun v => by
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, inv_one]
      rw [EuclideanSpace.norm_sq_eq]; simp [sq])
  have hl : ‖iteratedFDeriv ℝ 3 (fun z => (((Fs j).X l z).im : ℂ)) (y j)‖ ≤
      ∑ k, ‖iteratedFDeriv ℝ 3 (fun z => (((Fs j).X k z).im : ℂ)) (y j)‖ :=
    Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ 3
      (fun z => (((Fs j).X k z).im : ℂ)) (y j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  refine hl.trans (hc.trans ?_)
  have hA : (∑ a, ∑ b, ‖iteratedFDeriv ℝ 2 (confKilling (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun k z => (((Fs j).X k z).im : ℂ)) a b) (y j)‖) +
      ∑ k, ∑ q ∈ Finset.range 3, ‖iteratedFDeriv ℝ q (fun z => (((Fs j).X k z).im : ℂ)) (y j)‖ ≤
      (∑ a, ∑ b, jn 2 (confKilling (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
        (fun k z => (((Fs j).X k z).im : ℂ)) a b) (y j)) +
        ∑ k, jn 2 (fun z => (((Fs j).X k z).im : ℂ)) (y j) := by
    gcongr with a _ b _ k _
    · exact norm_le_jn le_rfl _ _
    · exact le_rfl
  have hA0 : 0 ≤ (∑ a, ∑ b, ‖iteratedFDeriv ℝ 2 (confKilling
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun k z => (((Fs j).X k z).im : ℂ)) a b) (y j)‖) +
      ∑ k, ∑ q ∈ Finset.range 3, ‖iteratedFDeriv ℝ q (fun z => (((Fs j).X k z).im : ℂ)) (y j)‖ :=
    by positivity
  calc Ccub * _ ≤ max Ccub 0 * _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hA0
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (le_max_right _ _)

theorem lo_X (l : Fin n) : Lo Fs y d 3 (fun j => (Fs j).X l) := by
  have hre : Lo Fs y d 3 (fun j z => (((Fs j).X l z).re : ℂ)) :=
    (Lo.sum hy hd Finset.univ fun i => ((hX3 i).im hy hd).mul_SS hy hd
      ((SS_Um hC 1 l).d1 i).im).congr hy hd fun j x hx => (reX_eq (Fs j) hx l).symm
  refine (hre.add hy hd ((BB.const Complex.I).mul_Lo hy hd
    (lo_ImX hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3 l))).congr hy hd fun j x _ => ?_
  conv_rhs => rw [← Complex.re_add_im ((Fs j).X l x)]
  ring

/-- `J(y) = o(d)`. -/
theorem lo_Jr : LO atTop d (fun j => (Fs j).Jr (y j)) := by
  have hX := lo_X hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3
  have hYX := lo_YX hC hR hy hd hX3 hY3 hT1 hT2 hT3
  have hY : ∀ l, Lo Fs y d 3 (fun j => (Fs j).Yv l) := fun l =>
    ((hYX l).add hy hd (hX l)).congr hy hd fun _ _ _ => by simp
  have hO : ∀ j, IsOpen ((Fs j).S.C.Ω : Set (E n)) := fun j => (Fs j).S.C.Ω.isOpen
  have hCm : ∀ a b, Lo Fs y d 1 (fun j => Cm (Fs j) a b) := fun a b => by
    have hK : Lo Fs y d 2 (fun j => Kx (Fs j) a b) := ((hX a).d1 hy hd b).add hy hd ((hX b).d1 hy hd a)
    have hdv : Lo Fs y d 2 (fun j => divX (Fs j)) := Lo.sum hy hd Finset.univ fun l => (hX l).d1 hy hd l
    refine ((((lo_Ex' hn hC hR hy hd hsym hX3 hY3 hX2 hT1 hT2 hT3 a b).sub hy hd hK).add hy hd
      ((BB.const (dl a b)).mul_Lo hy hd hdv)).mono hy hd (by norm_num)).congr hy hd
      fun j x _ => by simp only [Ex]; ring
  have hU : ∀ l, Lo Fs y d 3 (fun j z => (Fs j).U 1 l z - (Fs j).U 0 l z) := fun l =>
    (Lo.sum hy hd Finset.univ fun i => (hX i).mul_BB hy hd ((BB_U hC hR hy hd 1 l).d1 i)).congr
      hy hd fun j x hx => (Fs j).Xdef l x hx
  have hV : ∀ l, Lo Fs y d 3 (fun j z => (Fs j).V 1 l z - (Fs j).V 0 l z) := fun l =>
    (Lo.sum hy hd Finset.univ fun i => (hY i).mul_BB hy hd ((BB_V hC hR hy hd 0 l).d1 i)).congr
      hy hd fun j x hx => (Fs j).Ydef l x hx
  have h := (LO.sum hd Finset.univ fun i _ => LO.sum hd Finset.univ fun k _ => (hCm i k).2).add
    (LO.sum hd Finset.univ fun l _ => (hU l).2.add (hV l).2)
  refine h.of_le fun j => le_of_eq ?_
  rw [Jr_eq]
  rfl

end

end LocalCalderon.Thm21.Geom.E7
