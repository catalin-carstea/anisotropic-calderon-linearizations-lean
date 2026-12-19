module
public import Proof.LocalCalderon.Sobolev

/-! Integrator-owned vocabulary and statements of Theorem 2.1 (`thm_local`, TeX 572–629).
Taken from the design study `design/thm21/` (DESIGN.md). Workers must not edit this file.
Conventions: coordinates `E n`, product `P n = E n × E n` with Lebesgue measure; operators
`-aⁱᵏ∂ᵢ∂ₖ + bⁱ∂ᵢ + c` with complex coefficients; kernels act in the second variable;
equations on the product are tested against `C_c^∞` functions (`A_{1,x}H = 0` is
`∫ H (A₁ᵀ)_x φ = 0`, `A_{2,y}ᵀ H = B_yᵀ G` is `∫ H (A₂)_y φ = ∫ G (B)_y φ`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
set_option linter.unusedVariables false
variable {n : ℕ}

/-! ## Calculus vocabulary -/

/-- `∂ᵢ u`. -/
def d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E n → F) (i : Fin n)
    (x : E n) : F :=
  fderiv ℝ u x (axis i)

/-- `∂ᵢ∂ₖ u`. -/
def d2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : E n → F) (i k : Fin n)
    (x : E n) : F :=
  fderiv ℝ (fun z => fderiv ℝ u z (axis k)) x (axis i)

/-- Real matrix viewed as complex. -/
def cplx (m : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ := m.map (fun t : ℝ => (t : ℂ))

/-- `J = √det g`. -/
def Jg (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) : ℝ := Real.sqrt (g x).det

/-- `D(g) = √det g · g⁻¹` (TeX 588). -/
def Dg (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  Jg g x • (g x)⁻¹

/-! ## Operators -/

/-- Second-order operator `-aⁱᵏ∂ᵢ∂ₖ + bⁱ∂ᵢ + c` with complex coefficients. -/
structure Op (n : ℕ) where
  a : E n → Matrix (Fin n) (Fin n) ℂ
  b : E n → Fin n → ℂ
  c : E n → ℂ

namespace Op

/-- Action on a Sobolev jet (same shape as `ndOp`, complex principal part). -/
def jet (L : Op n) (u : E n → ℂ) (Du : E n → E n →L[ℝ] ℂ)
    (D2u : E n → E n →L[ℝ] E n →L[ℝ] ℂ) (x : E n) : ℂ :=
  -(∑ i, ∑ k, L.a x i k * D2u x (axis i) (axis k)) + ∑ i, L.b x i * Du x (axis i) +
    L.c x * u x

/-- Action on a (smooth) function. -/
def app (L : Op n) (u : E n → ℂ) : E n → ℂ :=
  L.jet u (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u))

/-- Formal transpose for `dx`: `-∂ᵢ∂ₖ(aⁱᵏ v) - ∂ᵢ(bⁱ v) + c v`. -/
def appT (L : Op n) (v : E n → ℂ) (x : E n) : ℂ :=
  -(∑ i, ∑ k, d2 (fun z => L.a z i k * v z) i k x) - ∑ i, d1 (fun z => L.b z i * v z) i x +
    L.c x * v x

/-- Smooth principal and first-order coefficients, `L^∞_loc` potential, and principal part a
smooth nonvanishing complex multiple of a real smooth elliptic matrix.  After division by
that multiple the operator is `-Δ_g + Z + Q` (TeX 624–640). -/
def Admissible (L : Op n) (Ω : Set (E n)) : Prop :=
  (∀ i k, ContDiffOn ℝ ∞ (fun x => L.a x i k) Ω) ∧ (∀ i, ContDiffOn ℝ ∞ (fun x => L.b x i) Ω) ∧
  LInfLoc Ω L.c ∧
  ∃ (κ : E n → ℂ) (m : E n → Matrix (Fin n) (Fin n) ℝ),
    ContDiffOn ℝ ∞ κ Ω ∧ (∀ x ∈ Ω, κ x ≠ 0) ∧ SmoothElliptic Ω m ∧
    ∀ x ∈ Ω, L.a x = κ x • cplx (m x)

end Op

/-- Divergence form `-∂ᵢ(D(g)ⁱᵏ ∂ₖ)` (case (ii)). -/
def divOp (g : E n → Matrix (Fin n) (Fin n) ℝ) : Op n where
  a x := cplx (Dg g x)
  b x k := -(∑ i, d1 (fun z => ((Dg g z i k : ℝ) : ℂ)) i x)
  c _ := 0

/-- Balanced form `-∂ᵢ(Dⁱᵏ∂ₖ) + bⁱ∂ᵢ` (TeX (balanced), 604–607). -/
def balancedOp (D : E n → Matrix (Fin n) (Fin n) ℂ) (b : E n → Fin n → ℂ) : Op n where
  a := D
  b x k := -(∑ i, d1 (fun z => D z i k) i x) + b x k
  c _ := 0

/-- `J · P_{g,A,q}` with `P_{g,A,q}u = -J⁻¹(∂ⱼ+iAⱼ)(J gʲᵏ(∂ₖ+iAₖ)u) + q u` (TeX (Schrodinger),
108–114), expanded into nondivergence form.  `magOp_app_eq` checks the expansion. -/
def magOp (g : E n → Matrix (Fin n) (Fin n) ℝ) (A : E n → Fin n → ℂ) (q : E n → ℂ) :
    Op n where
  a x := cplx (Dg g x)
  b x k := -(∑ j, d1 (fun z => ((Dg g z j k : ℝ) : ℂ)) j x) -
    2 * Complex.I * ∑ j, (Dg g x j k : ℂ) * A x j
  c x := -(Complex.I * ∑ j, ∑ k, d1 (fun z => (Dg g z j k : ℂ) * A z k) j x) +
    (∑ j, ∑ k, (Dg g x j k : ℂ) * A x j * A x k) + (Jg g x : ℂ) * q x

/-! ## The product, the cross, weak equations -/

/-- The product of the two coordinate spaces. -/
abbrev P (n : ℕ) := E n × E n

/-- Off the diagonal. -/
def offDiag : Set (P n) := (Set.diagonal (E n))ᶜ

/-- The exterior side `W = U ∩ {ρ < 0}` (TeX 581–582). -/
def side (U : Set (E n)) (ρ : E n → ℝ) : Set (E n) := {x | x ∈ U ∧ ρ x < 0}

/-- The punctured cross `((W × U) ∪ (U × W)) ∖ diag` (TeX 583, 597). -/
def cross (U W : Set (E n)) : Set (P n) := ((W ×ˢ U) ∪ (U ×ˢ W)) ∩ offDiag

def TestOn (X : Set (P n)) (φ : P n → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ X

def L2LocOn (X : Set (P n)) (H : P n → ℂ) : Prop :=
  ∀ K ⊆ X, IsCompact K → MemLp H 2 (volume.restrict K)

/-- Apply an operator on functions of `x` to the first variable. -/
def inX (T : (E n → ℂ) → E n → ℂ) (φ : P n → ℂ) : P n → ℂ := fun p => T (fun x => φ (x, p.2)) p.1

/-- Apply an operator on functions of `y` to the second variable. -/
def inY (T : (E n → ℂ) → E n → ℂ) (φ : P n → ℂ) : P n → ℂ := fun p => T (fun y => φ (p.1, y)) p.2

/-- `F ∈ L²_loc(X)` with `T₁ᵀ_x F = 0` and `T₂ᵀ_y F = 0` in distributions, where `T₁, T₂` are
the operators applied to the test function.  For the mixed kernels `T₁ = A₁ᵀ`, `T₂ = A₂`. -/
def WeakJoint (T₁ T₂ : (E n → ℂ) → E n → ℂ) (X : Set (P n)) (F : P n → ℂ) : Prop :=
  L2LocOn X F ∧ ∀ φ, TestOn X φ →
    (∫ p, F p * inX T₁ φ p = 0) ∧ (∫ p, F p * inY T₂ φ p = 0)

/-- (H_eq), TeX 600–602: `A_{1,x}H = 0`, `A_{2,y}ᵀ H = B_yᵀ G` on `X`, with `B` acting on test
functions of `y`. -/
def WeakMixed (L₁ L₂ : Op n) (B : (E n → ℂ) → E n → ℂ) (X : Set (P n)) (G H : P n → ℂ) :
    Prop :=
  L2LocOn X H ∧ ∀ φ, TestOn X φ →
    (∫ p, H p * inX L₁.appT φ p = 0) ∧ (∫ p, H p * inY L₂.app φ p = ∫ p, G p * inY B φ p)

/-! ## The Green kernel -/

/-- Integration against a kernel over `U` in the second variable. -/
def kernelOp (U : Set (E n)) (G : P n → ℂ) (f : E n → ℂ) (x : E n) : ℂ :=
  ∫ y in U, G (x, y) * f y

/-- The operator-level properties of a two-sided Green kernel stated at TeX 591–594:
`L²` bounded on compact subsets, `A₁G = I` on compactly supported `L²` inputs (weakly),
`GA₁ = I` on `H²_c`.  `Greenbounds` (TeX 665) is derived (`greenBounds`). -/
structure GreenKernel (L : Op n) (U : Opens (E n)) (G : P n → ℂ) : Prop where
  bounded : ∀ K ⊆ (U : Set (E n)), IsCompact K → ∃ C : ℝ, ∀ f : E n → ℂ, MemLp f 2 volume →
    (∀ y, y ∉ K → f y = 0) →
    (∀ᵐ x ∂(volume.restrict K), Integrable (fun y => G (x, y) * f y) (volume.restrict U)) ∧
    eLpNorm (kernelOp U G f) 2 (volume.restrict K) ≤ ENNReal.ofReal C * eLpNorm f 2 volume
  right_inv : ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f → tsupport f ⊆ U →
    ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, kernelOp U G f x * L.appT φ x = ∫ x, f x * φ x
  left_inv : ∀ u Du D2u, H2Loc U u Du D2u → HasCompactSupport u → tsupport u ⊆ U →
    kernelOp U G (L.jet u Du D2u) =ᵐ[volume.restrict U] u
  /-- `G ∈ L²_loc` off the diagonal (reader thm21-statements, correction 1): rules out
  Bochner integrals of `G` defaulting to `0`; callers obtain it from the kernel bounds. -/
  offDiag_l2 : L2LocOn (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) G

/-! ## Theorem 2.1 -/

/-- Local Euclidean data shared by the three cases: `U ∋ 0` open, `W = U ∩ {ρ<0}` with
`ρ(0) = 0`, `dρ(0) ≠ 0`. -/
structure Interface (n : ℕ) where
  U : Opens (E n)
  ρ : E n → ℝ
  zero_mem : (0 : E n) ∈ U
  smooth : ContDiff ℝ ∞ ρ
  at_zero : ρ 0 = 0
  regular : fderiv ℝ ρ 0 ≠ 0

namespace Interface
variable (I : Interface n)
def W : Set (E n) := side I.U I.ρ
def X : Set (P n) := cross (I.U : Set (E n)) I.W
/-- `H` vanishes for `y ∈ W` (TeX 597). -/
def Vanishes (H : P n → ℂ) : Prop := H =ᵐ[volume.restrict ((I.U ×ˢ I.W) ∩ offDiag)] 0
end Interface

/-- `u ∈ L²_loc(Ω)` solves `L u = f` in distributions on `Ω` (tested against `C_c^∞(Ω)`
through the formal transpose). -/
def VeryWeakSol (L : Op n) (Ω : Set (E n)) (u f : E n → ℂ) : Prop :=
  L2Loc Ω u ∧ ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, u x * L.appT φ x = ∫ x, f x * φ x

/-- A3 (DESIGN.md): interior `H²` regularity, with a local estimate, for `L²` distributional
solutions of admissible operators. -/
def InteriorH2 (n : ℕ) : Prop :=
  ∀ (L : Op n) (Ω : Opens (E n)), L.Admissible Ω → ∀ u f : E n → ℂ, L2Loc (Ω : Set (E n)) f →
    VeryWeakSol L Ω u f →
    (∃ Du D2u, H2Loc Ω u Du D2u ∧ ∀ᵐ x ∂(volume.restrict (Ω : Set (E n))), L.jet u Du D2u x = f x)

/-- A3 estimate: on `K ⋐ K'` the `H²` norm is controlled by `f` and `u` in `L²(K')`. -/
def InteriorH2Estimate (n : ℕ) : Prop :=
  ∀ (L : Op n) (Ω : Opens (E n)), L.Admissible Ω → ∀ K K' : Set (E n), IsCompact K →
    IsCompact K' → K' ⊆ Ω → K ⊆ interior K' → ∃ C : ℝ, ∀ u f Du D2u, L2Loc (Ω : Set (E n)) f →
      VeryWeakSol L Ω u f → H2Loc Ω u Du D2u →
      eLpNorm D2u 2 (volume.restrict K) + eLpNorm Du 2 (volume.restrict K) ≤
        ENNReal.ofReal C * (eLpNorm f 2 (volume.restrict K') + eLpNorm u 2 (volume.restrict K'))

/-! Riemannian vocabulary in coordinates (lower-index metric `g`). -/

def christoffel (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ k l *
    (d1 (fun z => g z j l) i x + d1 (fun z => g z i l) j x - d1 (fun z => g z i j) l x)

def gInner (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, g x i j * v i * w j

/-- Covariant Hessian `Hess_g ψ (v, w)`. -/
def covHess (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) (v w : Fin n → ℝ) :
    ℝ :=
  ∑ i, ∑ j, (d2 ψ i j x - ∑ k, christoffel g x k i j * d1 ψ k x) * v i * w j

/-- `∇_g ψ`. -/
def gradVec (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) : Fin n → ℝ :=
  fun k => ∑ l, (g x)⁻¹ k l * d1 ψ l x

/-- (strict), TeX 2421–2423. -/
def StrictAt (g : E n → Matrix (Fin n) (Fin n) ℝ) (ψ : E n → ℝ) (x : E n) : Prop :=
  fderiv ℝ ψ x ≠ 0 ∧
    let N := Real.sqrt (gInner g x (gradVec g ψ x) (gradVec g ψ x))
    let e := N⁻¹ • gradVec g ψ x
    ∀ v : Fin n → ℝ, gInner g x v e = 0 → gInner g x v v = 1 →
      0 < covHess g ψ x e e + covHess g ψ x v v

/-- `L²` solutions of `Tᵀ w = 0` on `Ω` (tested by `T`). -/
def L2Sol (T : (E n → ℂ) → E n → ℂ) (Ω : Set (E n)) (w : E n → ℂ) : Prop :=
  MemLp w 2 (volume.restrict Ω) ∧ ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ω → ∫ x in Ω, w x * T φ x = 0

/-- (interpolation), TeX 2492–2495. -/
def Interp (T : (E n → ℂ) → E n → ℂ) (Ω S O : Set (E n)) (σ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ w, L2Sol T Ω w →
    (eLpNorm w 2 (volume.restrict O)).toReal ≤
      C * (eLpNorm w 2 (volume.restrict S)).toReal ^ σ *
        (eLpNorm w 2 (volume.restrict Ω)).toReal ^ (1 - σ)

/-- Unit coordinate directions in the product. -/
def ex (i : Fin n) : P n := (axis i, 0)
def ey (i : Fin n) : P n := (0, axis i)

/-- (mixedtest), TeX 691–699, at `p`, for metrics `g₁, g₂` (lower indices). -/
def MixedTest (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ) (ρ : P n → ℝ) (p : P n) : Prop :=
  let ρx : Fin n → ℝ := fun i => fderiv ℝ ρ p (ex i)
  let ρy : Fin n → ℝ := fun i => fderiv ℝ ρ p (ey i)
  let hxx : Fin n → Fin n → ℝ := fun i j =>
    fderiv ℝ (fun q => fderiv ℝ ρ q (ex j)) p (ex i) - ∑ k, christoffel g₁ p.1 k i j * ρx k
  let hyy : Fin n → Fin n → ℝ := fun i j =>
    fderiv ℝ (fun q => fderiv ℝ ρ q (ey j)) p (ey i) - ∑ k, christoffel g₂ p.2 k i j * ρy k
  let hxy : Fin n → Fin n → ℝ := fun i j => fderiv ℝ (fun q => fderiv ℝ ρ q (ey j)) p (ex i)
  let Q : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u v =>
    (∑ i, ∑ j, hxx i j * u i * u j) + 2 * (∑ i, ∑ j, hxy i j * u i * v j) +
      ∑ i, ∑ j, hyy i j * v i * v j
  let gr₁ : Fin n → ℝ := fun k => ∑ l, (g₁ p.1)⁻¹ k l * ρx l
  let gr₂ : Fin n → ℝ := fun k => ∑ l, (g₂ p.2)⁻¹ k l * ρy l
  let a₁ := (gInner g₁ p.1 gr₁ gr₁)⁻¹ • gr₁
  let a₂ := (gInner g₂ p.2 gr₂ gr₂)⁻¹ • gr₂
  (∃ i, ρx i ≠ 0) ∧ (∃ i, ρy i ≠ 0) ∧
    ∀ v₁ v₂ : Fin n → ℝ, gInner g₁ p.1 v₁ a₁ = 0 → gInner g₂ p.2 v₂ a₂ = 0 →
      gInner g₁ p.1 v₁ v₁ = gInner g₁ p.1 a₁ a₁ → gInner g₂ p.2 v₂ v₂ = gInner g₂ p.2 a₂ a₂ →
      0 < Q a₁ (-a₂) + Q v₁ v₂


/-- Principal matrix `ωⱼ D(gⱼ)` of case (i). -/
def Dbal (om : E n → ℂ) (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    Matrix (Fin n) (Fin n) ℂ :=
  om x • cplx (Dg g x)

/-- Statement of Theorem 2.1 case `thm21_i` (see `design/thm21/Thm21.lean` for the TeX map). -/
def Thm21I (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (I : Interface n)
      (g : Fin 2 → E n → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ j, SmoothElliptic I.U (g j))
      (om : Fin 2 → E n → ℂ) (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
      (hom1 : ∀ j, ∀ x ∈ I.U, ‖om j x‖ = 1) (hom0 : ∀ j, om j 0 = 1)
      (b : Fin 2 → E n → Fin n → ℂ) (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
      (hdivb : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => b j z i) i x = 0)
      (hW : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)
      -- frames (TeX (frames), 613–617)
      (Uf Vf : Fin 2 → Fin n → E n → ℂ)
      (hUs : ∀ j l, ContDiffOn ℝ ∞ (Uf j l) I.U) (hVs : ∀ j l, ContDiffOn ℝ ∞ (Vf j l) I.U)
      (hUeq : ∀ j l, ∀ x ∈ I.U, (balancedOp (Dbal (om j) (g j)) (b j)).app (Uf j l) x = 0)
      (hVeq : ∀ j l, ∀ x ∈ I.U, (balancedOp (Dbal (om j) (g j)) (b j)).appT (Vf j l) x = 0)
      (hUW : ∀ l, ∀ x ∈ I.W, Uf 0 l x = Uf 1 l x) (hVW : ∀ l, ∀ x ∈ I.W, Vf 0 l x = Vf 1 l x)
      (hRe : ∀ j l, ∀ x ∈ I.U, (Uf j l x).re = x l)
      (hU0 : ∀ j l, Uf j l 0 = 0 ∧ ∀ k, d1 (Uf j l) k 0 = if l = k then 1 else 0)
      (hV0 : ∀ j l, Vf j l 0 = 0 ∧ ∀ k, d1 (Vf j l) k 0 = if l = k then 1 else 0)
      -- kernels
      (G H : P n → ℂ) (hG : GreenKernel (balancedOp (Dbal (om 0) (g 0)) (b 0)) I.U G)
      (hH : WeakMixed (balancedOp (Dbal (om 0) (g 0)) (b 0)) (balancedOp (Dbal (om 1) (g 1)) (b 1))
        (fun φ => (balancedOp (Dbal (om 1) (g 1)) (b 1)).app φ -
          (balancedOp (Dbal (om 0) (g 0)) (b 0)).app φ) I.X G H)
      (hvan : I.Vanishes H)
      (hbound : ∃ C : ℝ, ∃ V ∈ 𝓝 (0 : E n),
        ∀ᵐ p ∂(volume.restrict (I.X ∩ V ×ˢ V)), ‖H p‖ ≤ C * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n)),
    ∃ V ∈ 𝓝 (0 : E n), ∀ x ∈ V, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x

/-- Statement of Theorem 2.1 case `thm21_ii` (see `design/thm21/Thm21.lean` for the TeX map). -/
def Thm21II (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (I : Interface n)
      (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : SmoothElliptic I.U g)
      (hharm : ∀ k, ∀ x ∈ I.U, ∑ i, d1 (fun z => Dg g z i k) i x = 0)
      (C : E n → Matrix (Fin n) (Fin n) ℂ) (hCs : ∀ᵐ x ∂(volume.restrict (I.U : Set (E n))), (C x).transpose = C x)
      (hC2 : ∀ i k, L2Loc (I.U : Set (E n)) (fun x => C x i k))
      (hCW : ∀ i k, (fun x => C x i k) =ᵐ[volume.restrict I.W] 0)
      (hdiv : ∀ k, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I.U →
        ∑ i, ∫ x, C x i k * d1 φ i x = 0)
      (G H : P n → ℂ) (hG : GreenKernel (divOp g) I.U G)
      (hH : WeakMixed (divOp g) (divOp g) (fun φ y => -(∑ i, ∑ k, C y i k * d2 φ i k y)) I.X G H)
      (hvan : I.Vanishes H),
    ∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => C x i k) =ᵐ[volume.restrict V] 0

/-- Statement of Theorem 2.1 case `thm21_iii` (see `design/thm21/Thm21.lean` for the TeX map). -/
def Thm21III (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (I : Interface n)
      (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : SmoothElliptic I.U g)
      (A : Fin 2 → E n → Fin n → ℂ) (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
      (q : Fin 2 → E n → ℂ) (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
      (f : E n → ℂ) (hf : L2Loc (I.U : Set (E n)) f) (hfW : f =ᵐ[volume.restrict I.W] 0)
      (G H : P n → ℂ) (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
      (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
        (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
      (hvan : I.Vanishes H),
    ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0

end LocalCalderon.Thm21
