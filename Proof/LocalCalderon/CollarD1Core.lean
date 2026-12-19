module

public import Proof.LocalCalderon.CollarDefs
import Mathlib

/-! # D1 construction: the `Core` structure (`Collar` without the `R`-dependent fields) -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace Bundle
open scoped ContDiff Topology ENNReal Manifold Matrix
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

namespace Construct

/-- `Collar` without the `R`-dependent fields. -/
structure Core (n : ℕ) where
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
  cstar : ℝ
  Y : Set (E n)
  Yh : Set (E n)
  Y₀ : Set (E n)
  χ : E n → ℝ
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

namespace Core
variable (c : Core n)

/-- The auxiliary metric `g = γ₁`. -/
def g : MetricField n := fun z => Real.exp (-2 * (c.ε * z c.vert)) • c.gm 0 z

/-- Bounds of `Collar.Bounded` not involving `R, c₀, Cdepth`. -/
def Bd (K : ℕ → ℝ) : Prop :=
  (∀ k j i l, ∀ x ∈ c.Ω, ‖iteratedFDeriv ℝ k (fun z => c.gm j z i l) x‖ ≤ K k) ∧
  (∀ j, ∀ x ∈ c.Ω, ∀ v : E n, (K 0)⁻¹ * ‖v‖ ^ 2 ≤ gIn (c.gm j) x v v) ∧
  (∀ k, ∀ x ∈ c.Ωc, ‖iteratedFDeriv ℝ k c.ψ x‖ ≤ K k) ∧
  (∀ k, ∀ x ∈ c.Ωc, ‖iteratedFDeriv ℝ k c.zp x‖ ≤ K k) ∧
  (∀ k x, ‖iteratedFDeriv ℝ k c.χ x‖ ≤ K k) ∧
  (c.Ω : Set (E n)) ⊆ Metric.ball 0 (K 0) ∧
  c.ε ≤ K 0 ∧ (K 0)⁻¹ ≤ c.cstar ∧ (K 0)⁻¹ ≤ c.t₀ ∧ (K 0)⁻¹ ≤ c.R₀

/-- Uniform Euclidean margins (replace the `R`-dependent fields `near_collar`, `near_one`,
`near_W`): the `δ`-thickening of `Y` lies in the collar where `|ψ - t₀| < 1/16`, that of `Y₀` lies
in `{χ = 1}`, and some ball in `Y₀ ∩ W` has its `δ`-thickening in `W`. -/
def Marg (δ : ℝ) : Prop :=
  Metric.thickening δ c.Y ⊆ (c.Ωc : Set (E n)) ∧
  (∀ x ∈ Metric.thickening δ c.Y, |c.ψ x - c.t₀| < 1 / 16) ∧
  (∀ x ∈ Metric.thickening δ c.Y₀, c.χ x = 1) ∧
  ∃ b : E n, ∃ ρb > (0 : ℝ), Metric.ball b ρb ⊆ c.Y₀ ∩ c.W ∧
    Metric.thickening δ (Metric.ball b ρb) ⊆ c.W

/-- `c` is the dilation by `lam` of `g₁, g₂, I` on the fixed ball `ball 0 ρ₀`. -/
def Of (I : Interface n) (g₁ g₂ : MetricField n) (ρ₀ lam : ℝ) : Prop :=
  (c.Ω : Set (E n)) = Metric.ball 0 ρ₀ ∧
  (∀ x ∈ c.Ω, lam • x ∈ I.U ∧ c.gm 0 x = g₁ (lam • x) ∧ c.gm 1 x = g₂ (lam • x)) ∧
  c.W = {x | x ∈ c.Ω ∧ lam • x ∈ I.W}

/-- Promote a `Core` to a `Collar` by the `R`-dependent data. -/
def toCollar (R c₀ Cdepth : ℝ) (ex : E n → E n → E n) (hR : 0 < R) (hc₀ : 0 < c₀)
    (hnc : ∃ Kc, IsCompact Kc ∧ Kc ⊆ (c.Ωc : Set (E n)) ∧ ∀ y ∈ c.Y, ∀ x,
      cedist c.g c.Ω y x < ENNReal.ofReal (2 * R) → x ∈ Kc ∧ |c.ψ x - c.t₀| < 1 / 16)
    (hno : ∀ y ∈ c.Y₀, ∀ x, cedist c.g c.Ω y x < ENNReal.ofReal (2 * R) → c.χ x = 1)
    (hnw : ∃ b : E n, ∃ ρb > (0 : ℝ), Metric.ball b ρb ⊆ c.Y₀ ∩ c.W ∧
      ∀ y ∈ Metric.ball b ρb, ∀ x, cedist c.g c.Ω y x < ENNReal.ofReal (2 * R) → x ∈ c.W)
    (hnormal : ∀ y ∈ c.Y, NormalBall c.g c.Ω y (ex y) (2 * R))
    (hrays : ∀ y ∈ c.Y, y ∉ c.W → ∀ v : E n, gIn c.g y v v = 1 →
      ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ ≤ τ₂ → τ₂ < 2 * R → ex y (τ₁ • v) ∈ c.W → ex y (τ₂ • v) ∈ c.W)
    (hdepth : ∀ y ∈ c.Y, sdist (c.gm 0) c.Ω c.W y ≤ Cdepth)
    (hcomp : ∀ y ∈ c.Y, ∀ x, cedist c.g c.Ω y x ≤ ENNReal.ofReal (2 * R) →
      ENNReal.ofReal c₀ * cedist c.g c.Ω y x ≤ cedist (c.gm 0) c.Ω y x) : Collar n where
  Ω := c.Ω
  gm := c.gm
  vert := c.vert
  ε := c.ε
  W := c.W
  Ωc := c.Ωc
  ψ := c.ψ
  zp := c.zp
  t₀ := c.t₀
  R₀ := c.R₀
  R := R
  cstar := c.cstar
  c₀ := c₀
  Cdepth := Cdepth
  Y := c.Y
  Yh := c.Yh
  Y₀ := c.Y₀
  χ := c.χ
  ex := ex
  ε_pos := c.ε_pos
  gm_smooth := c.gm_smooth
  gm_posDef := c.gm_posDef
  W_open := c.W_open
  W_sub := c.W_sub
  Ωc_sub := c.Ωc_sub
  ψ_smooth := c.ψ_smooth
  zp_smooth := c.zp_smooth
  eikonal := c.eikonal
  convex := c.convex
  cstar_pos := c.cstar_pos
  t₀_pos := c.t₀_pos
  t₀_small := c.t₀_small
  R₀_pos := c.R₀_pos
  R_pos := hR
  Y_def := c.Y_def
  Yh_def := c.Yh_def
  Y_compact := c.Y_compact
  zero_mem := c.zero_mem
  outer := c.outer
  Y₀_open := c.Y₀_open
  Y₀_conn := c.Y₀_conn
  Yh_sub := c.Yh_sub
  Y₀_sub := c.Y₀_sub
  χ_smooth := c.χ_smooth
  χ_supp := c.χ_supp
  χ_range := c.χ_range
  χ_one := c.χ_one
  near_collar := hnc
  near_one := hno
  near_W := hnw
  normal := hnormal
  rays := hrays
  c₀_pos := hc₀
  depth := hdepth
  compare := hcomp

end Core

theorem Core.Bd.mono {c : Core n} {K K' : ℕ → ℝ} (h : c.Bd K) (hK0 : 0 < K 0)
    (hle : ∀ k, K k ≤ K' k) : c.Bd K' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hinv : (K' 0)⁻¹ ≤ (K 0)⁻¹ := inv_anti₀ hK0 (hle 0)
  refine ⟨fun k j i l x hx => (h1 k j i l x hx).trans (hle k), fun j x hx v => ?_,
    fun k x hx => (h3 k x hx).trans (hle k), fun k x hx => (h4 k x hx).trans (hle k),
    fun k x => (h5 k x).trans (hle k), fun x hx => ?_, h7.trans (hle 0), hinv.trans h8,
    hinv.trans h9, hinv.trans h10⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hinv (by positivity)) (h2 j x hx v)
  · exact Metric.ball_subset_ball (hle 0) (h6 hx)

theorem Core.toCollar_bounded (c : Core n) {K : ℕ → ℝ} (h : c.Bd K) (R c₀ Cdepth : ℝ)
    (ex : E n → E n → E n) (hR : 0 < R) (hc₀ : 0 < c₀) hnc hno hnw hnormal hrays hdepth hcomp
    (h1 : (K 0)⁻¹ ≤ c₀) (h2 : Cdepth ≤ K 0) (h3 : (K 0)⁻¹ ≤ R) :
    (c.toCollar R c₀ Cdepth ex hR hc₀ hnc hno hnw hnormal hrays hdepth hcomp).Bounded K := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, h1, h2, h3, a9, a10⟩

end Construct
end LocalCalderon.Thm21.Geom
