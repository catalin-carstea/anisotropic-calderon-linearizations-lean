module
public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.Thm21LeavesRadius
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic

/-! # Collar geometry of Theorem 2.1: shared definitions (TeX 764–1050, 1426–1727)

Shared definitions for the collar geometry of Thm 2.1, extracted from the reviewed design
`design/collar/Collar.lean` (statements read in `readings/collar-statements.md`).  The
statements themselves live in the owners' modules; `GMetric.riem` and the bridges live in
`CollarBridge`.  Nodes:

* **D1** `collar_exists` — §3.1 setup (TeX 764–834): dilation, convexification, collar
  `Y`, `Y₀`, `χ`, `R`, with all constants uniform in the dilation.
* **D2′** `radius_bounds` — (radius_bounds), TeX 850–854.
* **D4** `curvature`, `short_dist`, `short_jets`, `index_frame_exists`, `index_bound`,
  `metric_error` — §3.4, TeX 919–1003.
* **D5** `prop_spheres` — Proposition 3.2, TeX 1005–1050.
* **F1** `prop_energy` — Proposition 5.1, TeX 1449–1458 (smooth form; see DESIGN.md).
* **F2** `prop_trace_uniform`, `prop_trace_fixed` — Proposition 4.2 (TeX 1170–1180) as
  proved in §6 (TeX 1611–1727), conditional on the named §5 inputs.

Conventions.  Everything is in the (dilated) coordinates `E n`.  Metrics are lower-index
matrix fields `E n → Matrix (Fin n) (Fin n) ℝ`, as in `Thm21Defs` (`gInner`, `christoffel`,
`covHess`).  Distances are coordinate intrinsic distances `cdist g Ω` (infimum of `g`-lengths
of `C¹` curves in the chart `Ω`).  The bridge to Tau Ceti's intrinsic Riemannian objects is
§1 (`GMetric.*`).  Integrals that are followed by an infix operator are parenthesized; all
size statements are `lintegral`/`ENNReal` statements so that no junk value of a Bochner
integral or of `toReal` can make them trivial. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

/-! ## §0 Coordinate Riemannian vocabulary -/

/-- Metric field on a chart, lower indices. -/
abbrev MetricField (n : ℕ) := E n → Matrix (Fin n) (Fin n) ℝ

/-- `g_x(U, V)` for vectors of `E n`. -/
def gIn (g : MetricField n) (x U V : E n) : ℝ := gInner g x (fun i => U i) (fun i => V i)

/-- `|U|_{g(x)}`. -/
def gNorm (g : MetricField n) (x U : E n) : ℝ := Real.sqrt (gIn g x U U)

/-- Christoffel contraction `Γ(x)(U, V) = Γᵏᵢⱼ Uⁱ Vʲ ∂ₖ`. -/
def chr (g : MetricField n) (x U V : E n) : E n :=
  ∑ k, (∑ i, ∑ j, christoffel g x k i j * U i * V j) • axis k

/-- Coordinate Riemann tensor `R(X,Y)Z = Rˡᵢⱼₖ Xⁱ Yʲ Zᵏ ∂ₗ` with
`Rˡᵢⱼₖ = ∂ᵢΓˡⱼₖ − ∂ⱼΓˡᵢₖ + ΓˡᵢₘΓᵐⱼₖ − ΓˡⱼₘΓᵐᵢₖ` (convention `R(X,Y) = [∇_X,∇_Y] − ∇_[X,Y]`). -/
def riem (g : MetricField n) (x X Y Z : E n) : E n :=
  ∑ l, (∑ i, ∑ j, ∑ k,
    (d1 (fun z => christoffel g z l j k) i x - d1 (fun z => christoffel g z l i k) j x +
      ∑ m, (christoffel g x l i m * christoffel g x m j k -
        christoffel g x l j m * christoffel g x m i k)) * X i * Y j * Z k) • axis l

/-- Sectional curvature of the plane spanned by `X, Y` (assumed independent by callers). -/
def sec (g : MetricField n) (x X Y : E n) : ℝ :=
  gIn g x (riem g x X Y Y) X / (gIn g x X X * gIn g x Y Y - gIn g x X Y ^ 2)

/-- `g`-length of a curve on `[0,1]`. -/
def curveLen (g : MetricField n) (c : ℝ → E n) : ℝ :=
  ∫ t in (0 : ℝ)..1, gNorm g (c t) (deriv c t)

/-- `c` is a `g`-geodesic on `[0,1]`: `C²` at each `t ∈ [0,1]` and `c'' + Γ(c)(c', c') = 0`. -/
def IsGeod (g : MetricField n) (c : ℝ → E n) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c t ∧
    deriv (deriv c) t + chr g (c t) (deriv c t) (deriv c t) = 0

/-- `Z` is `g`-parallel along `c` on `[0,1]`. -/
def IsPar (g : MetricField n) (c Z : ℝ → E n) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Z t ∧ deriv Z t + chr g (c t) (deriv c t) (Z t) = 0

/-- `C¹` curves from `x` to `y` on `[0,1]` staying in `Ω`. -/
def Adm (Ω : Set (E n)) (x y : E n) : Set (ℝ → E n) :=
  {c | ContDiff ℝ 1 c ∧ c 0 = x ∧ c 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ Ω}

/-- Intrinsic (extended) distance of `(Ω, g)`: `⊤` when `x, y` cannot be joined in `Ω`.
Every region below is cut out by comparisons of `cedist` with finite values, so the real
distance `cdist` is only read where it is finite. -/
def cedist (g : MetricField n) (Ω : Set (E n)) (x y : E n) : ℝ≥0∞ :=
  ⨅ c ∈ Adm Ω x y, ENNReal.ofReal (curveLen g c)

/-- Real intrinsic distance (read only where `cedist < ⊤`). -/
def cdist (g : MetricField n) (Ω : Set (E n)) (x y : E n) : ℝ := (cedist g Ω x y).toReal

open Classical in
/-- Signed `g`-distance to the boundary of `W` inside `Ω`, negative in `W` (TeX 745–746,
`ψ₀`). -/
def sdist (g : MetricField n) (Ω W : Set (E n)) (x : E n) : ℝ :=
  (if x ∈ W then -1 else 1) * (⨅ z ∈ frontier W ∩ Ω, cedist g Ω x z).toReal

/-- `exp_y` is a normal chart of radius `ρ` at `y`: smooth and injective on the `g(y)`-ball,
radial curves are geodesics in `Ω`, minimizing, and reach every point at distance `< ρ`. -/
def NormalBall (g : MetricField n) (Ω : Set (E n)) (y : E n) (ex : E n → E n) (ρ : ℝ) : Prop :=
  let B := {v : E n | gIn g y v v < ρ ^ 2}
  ContDiffOn ℝ ∞ ex B ∧ ex 0 = y ∧ InjOn ex B ∧
    (∀ v ∈ B, IsGeod g (fun t => ex (t • v)) ∧ ∀ t ∈ Icc (0 : ℝ) 1, ex (t • v) ∈ Ω) ∧
    (∀ v ∈ B, cedist g Ω y (ex v) = ENNReal.ofReal (gNorm g y v)) ∧
    ∀ x, cedist g Ω y x < ENNReal.ofReal ρ → ∃ v ∈ B, ex v = x

/-- Hessian for the product metric `g₁ ⊕ g₂` on `P n` at `p`, on the vector `(U, V)`. -/
def prodHess (g₁ g₂ : MetricField n) (f : P n → ℝ) (p : P n) (U V : E n) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ f q (U, V)) p (U, V) -
    fderiv ℝ f p (chr g₁ p.1 U U, chr g₂ p.2 V V)

/-- Norm of a `(2,0)`-tensor `Dⁱʲ` given the lower metric matrix `h` (`|D|²_h = hᵢₐhⱼᵦDⁱʲDᵃᵇ`). -/
def tn2 (h : Matrix (Fin n) (Fin n) ℝ) (D : Fin n → Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ a, ∑ b, h i a * h j b * D i j * D a b)

/-- Norm of a three-index array `Tᵢⱼₖ` against the quadratic forms `A, B, C` on the three
slots: `|T|² = Aᵢᵢ' Bⱼⱼ' Cₖₖ' Tᵢⱼₖ Tᵢ'ⱼ'ₖ'`.  With `A = h⁻¹, B = C = h` this is the norm of
`∇_i Dʲᵏ`; with `A = h, B = C = h⁻¹` that of a connection difference `Sⁱⱼₖ`. -/
def tn3 (A B C : Matrix (Fin n) (Fin n) ℝ) (T : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ∑ k, ∑ i', ∑ j', ∑ k', A i i' * B j j' * C k k' * T i j k * T i' j' k')

/-! ## §1 Bridge to Tau Ceti

Statements are coordinate statements because every consumer (`MixedTest`, `StrictAt`,
`prop_germ`, `carleman_strict`) is.  Proofs of D4 should nevertheless use Tau Ceti's intrinsic
Hessian, distance, second variation and Jacobi comparison.  The bridge is a global smooth
positive-definite matrix field (a chart metric is extended by `χ g + (1 - χ) I`), which induces
a unique `ContMDiffRiemannianMetric` on the model space; on `WithMetric` of it the Tau Ceti
Hessian is `covHess` and the Tau Ceti distance is `cdist` on balls whose doubled ball stays in
the chart. -/

/-- A smooth positive-definite matrix field on all of `E n`. -/
structure GMetric (n : ℕ) where
  g : MetricField n
  smooth : ∀ i k, ContDiff ℝ ∞ (fun x => g x i k)
  symm : ∀ x, (g x).transpose = g x
  posDef : ∀ x, (g x).PosDef










/-! ## §2 The collar (TeX 764–834) -/

/-- The objects fixed in §3.1, in dilated coordinates.  `gm 0, gm 1` are the dilated metrics
`g_{j,λ}` (lower indices) on the chart `Ω`; `gam j = e^{-2φ} gm j` with `φ = ε x^{vert}`
(convexification, TeX 786–789); `g := gam 0`; `ψ` is the signed `g`-distance to the supporting
surface `x^n = -δ₀|x'|²`, smooth on the collar `Ωc`, with (convex) (TeX 803–809); `zp` are
the tangential collar coordinates `z'` (normal transport); `Y`, `½Y = Yh`, `Y₀`, `χ`, `R`
as in TeX 810–826; `ex y` is the `g`-exponential map at `y`.  The last fields are the two facts
about the original chart used in the proof of `prop_spheres` (TeX 1027–1036), written in
dilated coordinates: positive depth `≤ Cdepth`, and `d_{g₁} ≥ c₀ d_g`, plus the ray property
(short rays from nonexterior centers that enter `W` stay in `W`). -/
structure Collar (n : ℕ) where
  Ω : Opens (E n)
  gm : Fin 2 → MetricField n
  vert : Fin n
  ε : ℝ
  W : Set (E n)
  Ωc : Opens (E n)
  ψ : E n → ℝ
  zp : E n → E n
  t₀ : ℝ
  R₀ : ℝ
  R : ℝ
  cstar : ℝ
  c₀ : ℝ
  Cdepth : ℝ
  Y : Set (E n)
  Yh : Set (E n)
  Y₀ : Set (E n)
  χ : E n → ℝ
  ex : E n → E n → E n
  ε_pos : 0 < ε
  gm_smooth : ∀ j i k, ContDiffOn ℝ ∞ (fun x => gm j x i k) Ω
  gm_posDef : ∀ j, ∀ x ∈ Ω, (gm j x).PosDef
  W_open : IsOpen W
  W_sub : W ⊆ Ω
  Ωc_sub : (Ωc : Set (E n)) ⊆ Ω
  ψ_smooth : ContDiffOn ℝ ∞ ψ Ωc
  zp_smooth : ContDiffOn ℝ ∞ zp Ωc
  /-- (convex), first half: `|dψ|_g = 1`. -/
  eikonal : ∀ x ∈ Ωc,
    gInner (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) x
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) ψ x)
      (gradVec (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) ψ x) = 1
  /-- (convex), second half: `Hess_g ψ ≤ -c_*(g - dψ ⊗ dψ)`. -/
  convex : ∀ x ∈ Ωc, ∀ v : Fin n → ℝ,
    covHess (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) ψ x v v ≤
      -cstar * (gInner (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) x v v -
        (∑ i, d1 ψ i x * v i) ^ 2)
  cstar_pos : 0 < cstar
  t₀_pos : 0 < t₀
  /-- `|t| < 1/16` on `Y` (TeX 841). -/
  t₀_small : t₀ < 1 / 64
  R₀_pos : 0 < R₀
  R_pos : 0 < R
  Y_def : Y = {x | x ∈ Ωc ∧ ‖zp x‖ ≤ R₀ ∧ |ψ x| ≤ 3 * t₀}
  Yh_def : Yh = {x | x ∈ Ωc ∧ ‖zp x‖ ≤ R₀ / 2 ∧ |ψ x| ≤ 3 * t₀ / 2}
  Y_compact : IsCompact Y
  zero_mem : (0 : E n) ∈ Yh
  /-- `Y ∖ ½Y ⊂ W ∪ {t > t₀/2}` (TeX 817). -/
  outer : Y \ Yh ⊆ W ∪ {x | t₀ / 2 < ψ x - t₀}
  Y₀_open : IsOpen Y₀
  Y₀_conn : IsConnected Y₀
  Yh_sub : Yh ⊆ Y₀
  Y₀_sub : closure Y₀ ⊆ interior Y
  χ_smooth : ContDiff ℝ ∞ χ
  χ_supp : tsupport χ ⊆ interior Y
  χ_range : ∀ x, χ x ∈ Icc (0 : ℝ) 1
  χ_one : ∃ N, IsOpen N ∧ closure Y₀ ⊆ N ∧ ∀ x ∈ N, χ x = 1
  /-- The `g`-`2R`-neighbourhood of `Y` lies in a compact subset of the collar `Ωc`, where
  `|t| < 1/16` (reader correction 1: `ψ`, hence `r`, `h`, is only meaningful on `Ωc`). -/
  near_collar : ∃ Kc, IsCompact Kc ∧ Kc ⊆ Ωc ∧ ∀ y ∈ Y, ∀ x,
    cedist (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) Ω y x < ENNReal.ofReal (2 * R) →
      x ∈ Kc ∧ |ψ x - t₀| < 1 / 16
  /-- `2R`-neighbourhood of `Y₀` lies in `{χ = 1}`. -/
  near_one : ∀ y ∈ Y₀, ∀ x,
    cedist (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) Ω y x < ENNReal.ofReal (2 * R) →
      χ x = 1
  /-- A ball in `Y₀ ∩ W` whose `2R`-neighbourhood lies in `W`. -/
  near_W : ∃ b : E n, ∃ ρb > (0 : ℝ), Metric.ball b ρb ⊆ Y₀ ∩ W ∧
    ∀ y ∈ Metric.ball b ρb, ∀ x,
      cedist (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) Ω y x < ENNReal.ofReal (2 * R) →
        x ∈ W
  /-- `2R` is below a common normal radius. -/
  normal : ∀ y ∈ Y, NormalBall (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) Ω y (ex y) (2 * R)
  /-- Rays from nonexterior centers that enter `W` stay in `W` (TeX 1036–1041). -/
  rays : ∀ y ∈ Y, y ∉ W → ∀ v : E n,
    gIn (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) y v v = 1 →
      ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ < 2 * R → ex y (τ₁ • v) ∈ W → ex y (τ₂ • v) ∈ W
  c₀_pos : 0 < c₀
  /-- Positive depth of centers bounded (TeX 1027–1028, dilated: `C₀λ / λ`). -/
  depth : ∀ y ∈ Y, sdist (gm 0) Ω W y ≤ Cdepth
  /-- `d_{g₁} ≥ c₀ d_g` at separation `≤ 2R` (TeX 1028–1029, dilated). -/
  compare : ∀ y ∈ Y, ∀ x,
    cedist (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) Ω y x ≤ ENNReal.ofReal (2 * R) →
      ENNReal.ofReal c₀ * cedist (fun z => Real.exp (-2 * (ε * z vert)) • gm 0 z) Ω y x ≤
        cedist (gm 0) Ω y x

namespace Collar
variable (C : Collar n)

/-- `γⱼ = e^{-2φ} gⱼ`, `φ = ε x^{vert}` (convexification). -/
def gam (j : Fin 2) : MetricField n := fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm j z

/-- The auxiliary metric `g = γ₁`. -/
def g : MetricField n := C.gam 0

/-- `t = ψ - t₀`. -/
def t (x : E n) : ℝ := C.ψ x - C.t₀

/-- `r = r_s(t)` (radius), TeX 836–839, with `r₀ = t₊^m` (TeX 893). -/
def r (m : ℕ) (s : ℝ) (x : E n) : ℝ := rS m s (C.t x)

/-- `ϱ = log r`. -/
def vr (m : ℕ) (s : ℝ) (x : E n) : ℝ := Real.log (C.r m s x)

/-- `β = ∂_t ϱ = m (1 - e^{-w/s}) / w` (TeX 844–845), for `s > 0`. -/
def β (m : ℕ) (s : ℝ) (x : E n) : ℝ :=
  m * (Real.exp (C.t x / s) / (1 + Real.exp (C.t x / s))) / wS s (C.t x)

/-- `hⱼ = r^{-2} γⱼ`. -/
def h (m : ℕ) (s : ℝ) (j : Fin 2) : MetricField n := fun x => (C.r m s x ^ 2)⁻¹ • C.gam j x

/-- `d = d_g` (extended), with arguments `(x, y)`. -/
def ed (x y : E n) : ℝ≥0∞ := cedist C.g C.Ω x y

/-- `d = d_g`. -/
def d (x y : E n) : ℝ := cdist C.g C.Ω x y

/-- `ℓ = d_h(x, y)` as a function on the product: intrinsic distance of `h` in the collar
`Ωc`, where `ψ` (hence `r`, `h`) is constrained (reader correction 1). -/
def ell (m : ℕ) (s : ℝ) (p : P n) : ℝ := cdist (C.h m s 0) C.Ωc p.1 p.2

/-- The collar band `{x ∈ Ωc, |t x| < 1/16}` on which (radius_bounds), (curvature) hold. -/
def Band : Set (E n) := {x | x ∈ C.Ωc ∧ |C.t x| < 1 / 16}

/-- `z = r^{1/18}` (TeX 932). -/
def z (m : ℕ) (s : ℝ) (y : E n) : ℝ := C.r m s y ^ (1 / 18 : ℝ)

/-- `δ = r(y) β(y)`. -/
def δ (m : ℕ) (s : ℝ) (y : E n) : ℝ := C.r m s y * C.β m s y

/-- `ψ₀`: dilated signed `g₁`-distance to the interface, negative in `W` (TeX 745–746). -/
def psi0 : E n → ℝ := sdist (C.gm 0) C.Ω C.W

/-- `d_* = (t₀/2)^m / 4` (TeX 1011). -/
def dstar (m : ℕ) : ℝ := (C.t₀ / 2) ^ m / 4

/-- Uniform bounds (all constants of §3–§6 may depend on `K` only): derivatives of the
metrics, of `ψ`, `zp` and `χ`; ellipticity; boundedness of the chart; and the scalar
choices.  D1 produces a family of collars with one `K` for all small dilations. -/
def Bounded (K : ℕ → ℝ) : Prop :=
  (∀ k j i l, ∀ x ∈ C.Ω, ‖iteratedFDeriv ℝ k (fun z => C.gm j z i l) x‖ ≤ K k) ∧
  (∀ j, ∀ x ∈ C.Ω, ∀ v : E n, (K 0)⁻¹ * ‖v‖ ^ 2 ≤ gIn (C.gm j) x v v) ∧
  (∀ k, ∀ x ∈ C.Ωc, ‖iteratedFDeriv ℝ k C.ψ x‖ ≤ K k) ∧
  (∀ k, ∀ x ∈ C.Ωc, ‖iteratedFDeriv ℝ k C.zp x‖ ≤ K k) ∧
  (∀ k x, ‖iteratedFDeriv ℝ k C.χ x‖ ≤ K k) ∧
  (C.Ω : Set (E n)) ⊆ Metric.ball 0 (K 0) ∧
  C.ε ≤ K 0 ∧ (K 0)⁻¹ ≤ C.cstar ∧ (K 0)⁻¹ ≤ C.c₀ ∧ C.Cdepth ≤ K 0 ∧
  (K 0)⁻¹ ≤ C.R ∧ (K 0)⁻¹ ≤ C.t₀ ∧ (K 0)⁻¹ ≤ C.R₀

/-- (metricbound), TeX 873–875: `|j¹(γ₂⁻¹ - γ₁⁻¹)| ≤ C₀ r_s²` in `Y` (entrywise, coordinate
jets). -/
def MetricBound (C₀ : ℝ) (m : ℕ) (s : ℝ) : Prop :=
  ∀ y ∈ C.Y, ∀ i k,
    |((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) i k| ≤ C₀ * C.r m s y ^ 2 ∧
      ‖fderiv ℝ (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) i k) y‖ ≤ C₀ * C.r m s y ^ 2

/-- The pair region of (short)/(index): `y ∈ Y`, `0 < d_g(x, y) ≤ 10 z(y)` (TeX 930–931). -/
def Near (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p.2 ∈ C.Y ∧ p.1 ≠ p.2 ∧ C.ed p.1 p.2 ≤ ENNReal.ofReal (10 * C.z m s p.2)}

end Collar

/-! ## §3 D1: existence of the collar, uniformly in the dilation -/



/-! ## §4 D4: the conformal distance (TeX 919–1003) -/





/-- Laplacian `Δ_g f = g^{ij} Hess_g f(∂ᵢ, ∂ⱼ)`. -/
def lap (g : MetricField n) (f : E n → ℝ) (x : E n) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * covHess g f x (Pi.single i 1) (Pi.single j 1)




/-- `∇_k Dⁱʲ = ∂ₖDⁱʲ + Γⁱₖₗ Dˡʲ + Γʲₖₗ Dⁱˡ` for a `(2,0)`-tensor field `D`. -/
def covD2 (g : MetricField n) (D : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    Fin n → Fin n → Fin n → ℝ :=
  fun k i j => d1 (fun z => D z i j) k x +
    ∑ l, (christoffel g x i k l * D x l j + christoffel g x j k l * D x i l)


/-! ## §5 D5: `prop_spheres` (TeX 1005–1050) -/

/-- The data of a case of Theorem 2.1 after dilation, on a collar.  `src` is the inhomogeneous
term `B_yᵀ G` as a function (from `Greenbounds` and the coefficients of `B`), needed to subtract
the inhomogeneous solution (C7) as in §2.3. -/
structure Setting (n : ℕ) where
  C : Collar n
  L₁ : Op n
  L₂ : Op n
  κ : Fin 2 → E n → ℂ
  B : (E n → ℂ) → E n → ℂ
  G : P n → ℂ
  H : P n → ℂ
  src : P n → ℂ
  adm₁ : L₁.Admissible C.Ω
  adm₂ : L₂.Admissible C.Ω
  pr₁ : ∀ x ∈ C.Ω, L₁.a x = κ 0 x • cplx (C.gm 0 x)⁻¹
  pr₂ : ∀ x ∈ C.Ω, L₂.a x = κ 1 x • cplx (C.gm 1 x)⁻¹
  green : GreenKernel L₁ C.Ω G
  src_l2 : L2LocOn (((C.Ω : Set (E n)) ×ˢ (C.Ω : Set (E n))) ∩ offDiag) src
  src_eq : ∀ φ, TestOn (((C.Ω : Set (E n)) ×ˢ (C.Ω : Set (E n))) ∩ offDiag) φ →
    ∫ p, G p * inY B φ p = ∫ p, src p * φ p
  src_joint : ∀ φ, TestOn (((C.Ω : Set (E n)) ×ˢ (C.Ω : Set (E n))) ∩ offDiag) φ →
    ∫ p, src p * inX L₁.appT φ p = 0
  mixed : WeakMixed L₁ L₂ B (cross (C.Ω : Set (E n)) C.W) G H

namespace Setting
variable (S : Setting n)

/-- `H` extends from the cross to an open neighbourhood of `Z` off the diagonal. -/
def ExtendsTo (Z : Set (P n)) : Prop :=
  ∃ N : Set (P n), IsOpen N ∧ Z ⊆ N ∧ N ⊆ offDiag ∧
    N ⊆ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)) ∧
    ∃ H' : P n → ℂ, WeakMixed S.L₁ S.L₂ S.B (cross (S.C.Ω : Set (E n)) S.C.W ∪ N) S.G H' ∧
      H' =ᵐ[volume.restrict (cross (S.C.Ω : Set (E n)) S.C.W)] S.H

/-- The cone (cone), TeX 752–754, in dilated coordinates inside the chart. -/
def cone (A : ℝ) : Set (P n) :=
  {p | p.1 ∈ S.C.Ω ∧ p.2 ∈ S.C.Ω ∧ p.1 ≠ p.2 ∧ cedist (S.C.gm 0) S.C.Ω p.1 p.2 < ⊤ ∧
    S.C.psi0 p.2 < A * cdist (S.C.gm 0) S.C.Ω p.1 p.2}

/-- The region (spheres), TeX 1012–1014. -/
def spheres (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p.2 ∈ S.C.Y ∧
    ENNReal.ofReal (min (S.C.dstar m) (2 * S.C.r m s p.2 / 3)) ≤ S.C.ed p.1 p.2 ∧
    S.C.ed p.1 p.2 ≤ ENNReal.ofReal (2 * S.C.R)}

end Setting


/-! ## §6 F1: `prop_energy` (TeX 1426–1458) -/

namespace Collar
variable (C : Collar n)

/-- `Ω_s = {y ∈ Y°, ℓ > 1, d < 4z}` (TeX 1434–1436). -/
def Ωs (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p.2 ∈ interior C.Y ∧ p.1 ∈ C.Ω ∧ 1 < C.ell m s p ∧
    C.ed p.1 p.2 < ENNReal.ofReal (4 * C.z m s p.2)}

/-- `W₀ = ℓ^k`, `k = n - 1/2`. -/
def W₀ (m : ℕ) (s : ℝ) (p : P n) : ℝ := C.ell m s p ^ ((n : ℝ) - 1 / 2)

/-- Normalized operators `Lⱼ` with leading term `-Δ_{gⱼ}` and uniformly bounded lower
order coefficients (TeX 1443–1446). -/
def NormOp (j : Fin 2) (Kc : ℝ) (L : Op n) : Prop :=
  ∀ x ∈ C.Ω, L.a x = cplx (C.gm j x)⁻¹ ∧ (∀ i, ‖L.b x i‖ ≤ Kc) ∧ ‖L.c x‖ ≤ Kc

end Collar


/-! ## §7 F2: the annulus estimate (TeX 1160–1180, 1611–1727) -/

namespace Collar
variable (C : Collar n)

/-- `M(y)² = r^{-2} ∫_{2r<d<3r} |H(x,y)|² dx` (TeX 1158–1160), as an extended real. -/
def M2 (m : ℕ) (s : ℝ) (H : P n → ℂ) (y : E n) : ℝ≥0∞ :=
  ENNReal.ofReal ((C.r m s y ^ 2)⁻¹) *
    ∫⁻ x in {x | ENNReal.ofReal (2 * C.r m s y) < C.ed x y ∧
      C.ed x y < ENNReal.ofReal (3 * C.r m s y)}, ‖H (x, y)‖ₑ ^ 2

/-- `A_s² = 1 + ∫_{Adom} r^{θ-n}(J² + |a|²)` (A_def), TeX 1161–1168: `θ = 0`, `Adom = Y`,
`a = 0` in (i), (ii); `θ = 1/4`, `Adom = supp χ`, `J = |f|` in (iii). -/
def As2 (m : ℕ) (s θ : ℝ) (Adom : Set (E n)) (J a : E n → ℂ) : ℝ≥0∞ :=
  1 + ∫⁻ y in Adom, ENNReal.ofReal (C.r m s y ^ (θ - n)) * (‖J y‖ₑ ^ 2 + ‖a y‖ₑ ^ 2)

/-- The open tube on which `prop_spheres` provides `H` (from (spheres), interior version). -/
def Tube (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p.2 ∈ interior C.Y ∧ p.1 ∈ C.Ω ∧
    ENNReal.ofReal (min (C.dstar m) (2 * C.r m s p.2 / 3)) < C.ed p.1 p.2 ∧
    C.ed p.1 p.2 < ENNReal.ofReal (2 * C.R)}

/-- Hypotheses of §6 on `H` for one `s`: (a) `H ∈ H²` near the tube with weak jets `DH, D2H`
and `L_{1,x}H = 0`, `L_{2,y}H = F₀` weakly; (b) `|F₀| ≤ C_F d^{-σ} |J(y)|` (Greenbounds);
(c) the intermediate-annulus bound `|H| ≤ C_H z^{-n}(|a(y)| + r^{n/2} M(y))` on
`z/2 < d < 3z` (one_value, TeX 1666–1700, from §5); (d) `H = 0` for exterior centers and the
`H¹` bound `C_prep` on `supp dχ` (Lemma 3.1). -/
def TraceHyp (m : ℕ) (s σ CF CH Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J a : E n → ℂ) : Prop :=
  (∃ O : Opens (P n), C.Tube m s ⊆ O ∧
    (∀ Q ⊆ (O : Set (P n)), IsCompact Q → MemLp H 2 (volume.restrict Q) ∧
      MemLp DH 2 (volume.restrict Q) ∧ MemLp D2H 2 (volume.restrict Q)) ∧
    TauCeti.HasWeakFDerivOn volume O H DH ∧ TauCeti.HasWeakFDerivOn volume O DH D2H) ∧
  (∀ φ, TestOn (C.Tube m s) φ →
    (∫ p, H p * inX L₁.appT φ p = 0) ∧ (∫ p, H p * inY L₂.appT φ p) = ∫ p, F₀ p * φ p) ∧
  (∀ᵐ p ∂(volume.restrict (C.Tube m s)),
    ‖F₀ p‖ ≤ CF * C.d p.1 p.2 ^ (-σ) * ‖J p.2‖) ∧
  (∀ᵐ p ∂(volume.restrict {p : P n | p.2 ∈ C.Y ∧
      ENNReal.ofReal (C.z m s p.2 / 2) < C.ed p.1 p.2 ∧
      C.ed p.1 p.2 < ENNReal.ofReal (3 * C.z m s p.2)}),
    ‖H p‖ₑ ≤ ENNReal.ofReal (CH * C.z m s p.2 ^ (-(n : ℝ))) *
      (‖a p.2‖ₑ + ENNReal.ofReal (C.r m s p.2 ^ ((n : ℝ) / 2)) * C.M2 m s H p.2 ^ (1 / 2 : ℝ))) ∧
  (H =ᵐ[volume.restrict {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ C.W}] 0) ∧
  (∫⁻ p in {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ C.χ) ∧ p.2 ∉ C.W},
      ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2) ≤ ENNReal.ofReal Cprep

end Collar

/-- `α = 1` for `n ≥ 3`, `α = 1/2` for `n = 2` (TeX 664); same as `alpha` in
`design/thm21/Thm21.lean`, which is not yet in `Thm21Defs`. -/
def alphaN (n : ℕ) : ℝ := if 3 ≤ n then 1 else 1 / 2

/-- The two exponent regimes of §6: (i), (ii) `σ = n`, `θ = 0`; (iii) `σ = n - 2α`, `θ = 1/4`. -/
def Regime (n : ℕ) (σ θ : ℝ) : Prop :=
  (σ = n ∧ θ = 0) ∨ (σ = n - 2 * alphaN n ∧ θ = 1 / 4)




end LocalCalderon.Thm21.Geom
