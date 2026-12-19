module
public import Proof.LocalCalderon.CollarDefs
public import Proof.LocalCalderon.ProductUCP
public import Proof.LocalCalderon.ScaleChoice

/-! # Definitions and node statements (as `Prop`s) for C6, C8 and the §4 E-nodes

Extracted by the integrator from `design/enodes/ENodes.lean` (reviewed: readings/enodes-statements.md,
follow-up Pass with qualifications).  All theorems removed; definitions verbatim.

(original header follows)

Design study only (`design/enodes/DESIGN.md`).  Every node proof is `sorry`.  The glue lemmas
`Collar.traceHyp_of_rest`, `Collar.traceC_of_rep`, `Setting.extAt_of_unionExt`,
`Setting.extAt_of_extendsTo`, `chain_s` and the three skeletons `thm21I_of_nodes`,
`thm21II_of_nodes`, `thm21III_of_nodes` are proved.  They take the node statements as
hypotheses; their only remaining `sorry` dependencies are the three small helpers
`Collar.midP_measurableSet`, `Collar.traceC_congr_a`, `Collar.metricBound_of_eq`.

TeX line numbers refer to
`source/source/Anisotropic_Calderon_Problem_and_Its_Linearization_12_17_2026.tex`
(labels: `lem_preparation` 749, `uniontube` 1046, `errors` 1057, `inner` 1078, `mass` 1119,
`lem_tests` 1208, `rem_band` 2593; some numbers quoted in the brief are up to 35 lines higher).

* **C6** `band_gluing` — Remark A.3 (`rem_band`), TeX 2593–2621.
* **C8** `lem_preparation`, `lem_preparation_bounds` — Lemma 3.1, TeX 749–760, proof 2623–2717.
* **E1** `errors` — (errors), (commutators), TeX 1050–1068.
* **E2** `lemma_inner` — Lemma 4.1 (`inner`), TeX 1070–1116.
* **E3** `moments_iii`, `moments_ii`, `moments_i` — (mass), (affine_moment),
  (electric_mom), TeX 1118–1147.
* **E4a** `one_value_rep`, `Collar.traceC_of_rep` — the line-up with F2b and F2 (TeX 1666–1700
  read against §4): E1–E3 conclusions are turned into exactly the hypotheses of
  `intermediate_bound` and the bound (c) of `TraceHyp`.
* **E5** `lemma_tests` — Lemma 4.3 (`lem_tests`), TeX 1184–1275, through (effective).
* **E6** `linearized_ii`, `linearized_iii` — TeX 1277–1311.
* **E7** `contact` — TeX 1327–1420.
* **B.2** `lem_cubic` — the estimate of Lemma `lem_cubic` (TeX 2839–2866), used by E7.
* **D1b** `collar_std` and `van_of_dilation` — the sources of `Setting.Std` (collar facts and
  the vanishing of `H` for exterior centres).
* **T** per-case glue `SetupIStmt`, `SetupIIStmt`, `SetupIIIStmt` and the checked skeletons.

External nodes that exist only as design statements (`design/collar/Collar.lean`) are restated
verbatim as `…Stmt` propositions in §1, so that the skeletons are checked against their exact
shape (F2b and F2 `fixed` in their revised form, DESIGN.md §0). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
set_option linter.unusedVariables false
variable {n : ℕ}

/-! ## §1 External design statements, restated -/

/-- D5 `prop_spheres` (design/collar/Collar.lean), verbatim. -/
def PropSpheresStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (C₀ : ℝ),
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.C.Bounded K →
      S.C.MetricBound C₀ m s →
      (∃ A : ℝ, 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A ∧ S.ExtendsTo (S.cone A)) →
      S.ExtendsTo (S.spheres m s)

/-- F2b `intermediate_bound` (design/collar/Collar.lean, revised after the enodes reading),
verbatim: `m₀` before the constants (case (iii), `n = 2`: `CG` depends on the dilation, which is
chosen after `m`), `C_H` independent of `m`, and `0 < Cv` (for `Cv = 0` the statement is false). -/
def IntermediateBoundStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ),
    ∃ m₀ : ℕ, ∀ (CG Cv Cc : ℝ), 0 < Cv → ∃ CH : ℝ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K →
      ∀ (H G R₁ : P n → ℂ) (v a : E n → ℂ),
      (∀ x ∈ C.Ω, ∀ w ∈ C.Ω, x ≠ w → DifferentiableAt ℝ (fun w' => G (x, w')) w ∧
        ‖G (x, w)‖ + ‖x - w‖ * ‖fderiv ℝ (fun w' => G (x, w')) w‖ ≤
          CG * ‖x - w‖ ^ (2 * alphaN n - n)) →
      (∀ x ∈ C.Ω, ContDiffOn ℝ 1 (fun w' => G (x, w')) ((C.Ω : Set (E n)) \ {x})) →
      (ContDiffOn ℝ 1 v C.Ω ∧ ∀ w ∈ C.Ω, Cv⁻¹ ≤ ‖v w‖ ∧ ‖v w‖ ≤ Cv ∧ ‖fderiv ℝ v w‖ ≤ Cv) →
      (∀ y ∈ C.Y, ∀ w, R₁ (w, y) ≠ 0 →
        ENNReal.ofReal (2 * C.r m s y) ≤ C.ed w y ∧ C.ed w y ≤ ENNReal.ofReal (3 * C.r m s y)) →
      (∀ y ∈ C.Y, ∀ φ : E n → ℂ,
        ContDiffOn ℝ 1 φ {w | ENNReal.ofReal (C.r m s y) < C.ed w y ∧
          C.ed w y < ENNReal.ofReal (4 * C.r m s y)} →
        ‖∫ w, R₁ (w, y) * φ w‖ₑ ≤ ENNReal.ofReal Cc *
          ∫⁻ w in {w | ENNReal.ofReal (2 * C.r m s y) < C.ed w y ∧
              C.ed w y < ENNReal.ofReal (3 * C.r m s y)},
            ‖H (w, y)‖ₑ * ENNReal.ofReal ((C.r m s y ^ 2)⁻¹ * ‖φ w‖ +
              (C.r m s y)⁻¹ * ‖fderiv ℝ φ w‖)) →
      (∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (C.z m s y / 2) < C.ed x y →
        C.ed x y < ENNReal.ofReal (3 * C.z m s y) →
        H (x, y) = a y * G (x, y) + ∫ w, R₁ (w, y) * (G (x, w) - G (x, y) * v w / v y)) →
      ∀ y ∈ C.Y, ∀ x, ENNReal.ofReal (C.z m s y / 2) < C.ed x y →
        C.ed x y < ENNReal.ofReal (3 * C.z m s y) →
        ‖H (x, y)‖ₑ ≤ ENNReal.ofReal (CH * C.z m s y ^ (-(n : ℝ))) *
          (‖a y‖ₑ + ENNReal.ofReal (C.r m s y ^ ((n : ℝ) / 2)) * C.M2 m s H y ^ (1 / 2 : ℝ))

/-- F2 `prop_trace_uniform` (design/collar/Collar.lean), verbatim. -/
def PropTraceUniformStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc C₀mb CF CH σ θ : ℝ) (hreg : Regime n σ θ),
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ Cprep : ℝ, ∃ Cm : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ C : Collar n, C.Bounded K → C.MetricBound C₀mb m s →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (Adom : Set (E n)), tsupport C.χ ⊆ Adom → Adom ⊆ C.Y →
      ∀ (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
        (J a : E n → ℂ),
        C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a →
        (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
          ENNReal.ofReal (Cm ^ 2) * C.As2 m s θ Adom J a

/-- F2 `prop_trace_fixed` (design/collar/Collar.lean, revised after the enodes reading:
`CF`, `CH` after `m`), verbatim. -/
def PropTraceFixedStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc σ θ : ℝ) (hreg : Regime n σ θ),
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ CF CH : ℝ, ∀ C : Collar n, C.Bounded K →
      (∀ x ∈ C.Ω, C.gm 1 x = C.gm 0 x) →
      ∀ L₁ L₂ : Op n, C.NormOp 0 Kc L₁ → C.NormOp 1 Kc L₂ →
      ∀ (Adom : Set (E n)), tsupport C.χ ⊆ Adom → Adom ⊆ C.Y →
      ∀ (H F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ)
        (J a : E n → ℂ),
        (∃ Cprep : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
          C.TraceHyp m s σ CF CH Cprep L₁ L₂ H F₀ DH D2H J a) →
        ∃ Cm : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1,
          (∫⁻ y in C.Y, ENNReal.ofReal (C.χ y ^ 2) * C.M2 m s H y) ≤
            ENNReal.ofReal (Cm ^ 2) * C.As2 m s θ Adom J a

/-! ## §2 C6: band gluing (Remark A.3, TeX 2593–2621) -/

/-! ## §3 C8: preparation by distance to the interface (Lemma 3.1) -/

/-- The cone (cone), TeX 752–754, in the original chart. -/
def coneSet (U : Opens (E n)) (W : Set (E n)) (g₁ : MetricField n) (UA : Set (E n)) (A : ℝ) :
    Set (P n) :=
  {p | p.1 ∈ UA ∧ p.2 ∈ UA ∧ p.1 ≠ p.2 ∧ sdist g₁ U W p.2 < A * cdist g₁ U p.1 p.2}

/-- **C8** `lem_preparation` (Lemma 3.1), cases (ii), (iii) and the extension part of (i).
The inhomogeneous term is given, as in `Setting`, by a function `src` annihilated by `A_{1,x}`.
The extension lives on an open `O ⊇ cone` off the diagonal (the form `ExtendsTo` needs). -/
def LemPrepStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (I : Interface n) (L₁ L₂ : Op n), L₁.Admissible I.U → L₂.Admissible I.U →
    ∀ (g₁ g₂ : MetricField n), SmoothElliptic I.U g₁ → SmoothElliptic I.U g₂ →
    -- revised 2026-12-19 (enodes-c8 report): the proof (TeX 2626) normalizes both metrics by one
    -- linear map, so needs `g₁(0) = g₂(0)` (TeX 764; in (ii), (iii) `g₁ = g₂`)
    g₁ 0 = g₂ 0 →
    ∀ (κ₁ κ₂ : E n → ℂ), (∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹) →
      (∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹) →
    ∀ (B : (E n → ℂ) → E n → ℂ) (G H src : P n → ℂ), GreenKernel L₁ I.U G →
      L2LocOn (((I.U : Set (E n)) ×ˢ (I.U : Set (E n))) ∩ offDiag) src →
      (∀ φ, TestOn (((I.U : Set (E n)) ×ˢ (I.U : Set (E n))) ∩ offDiag) φ →
        ∫ p, G p * inY B φ p = ∫ p, src p * φ p) →
      (∀ φ, TestOn (((I.U : Set (E n)) ×ˢ (I.U : Set (E n))) ∩ offDiag) φ →
        ∫ p, src p * inX L₁.appT φ p = 0) →
      WeakMixed L₁ L₂ B I.X G H →
    ∀ A : ℝ, 1 < A → ∃ UA ∈ 𝓝 (0 : E n), UA ⊆ I.U ∧ ∃ O : Set (P n), IsOpen O ∧
      coneSet I.U I.W g₁ UA A ⊆ O ∧ O ⊆ offDiag ∧ ∃ H' : P n → ℂ,
        WeakMixed L₁ L₂ B (I.X ∪ O) G H' ∧ H' =ᵐ[volume.restrict I.X] H

/-! ## §4 Vocabulary of §4 (TeX 1050–1068) -/

/-- `θ₀`: smooth, zero below 2, one above 3. -/
def IsStep (θ₀ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ θ₀ ∧ (∀ u ≤ 2, θ₀ u = 0) ∧ ∀ u, 3 ≤ u → θ₀ u = 1

/-- `‖φ‖_{C²}` as an extended real (no junk supremum on `ℝ`). -/
def c2norm (φ : E n → ℂ) : ℝ≥0∞ :=
  ⨆ x, (‖φ x‖ₑ + ‖fderiv ℝ φ x‖ₑ + ‖iteratedFDeriv ℝ 2 φ x‖ₑ)

/-- The monomial `x^ν`. -/
def mono (ν : Fin n → ℕ) (x : E n) : ℂ := ∏ i, ((x i : ℝ) : ℂ) ^ ν i

/-- The affine family `(1, x₁, …, xₙ)` of case (ii). -/
def affFam : Fin (n + 1) → E n → ℂ := Fin.cons (fun _ => (1 : ℂ)) (fun l x => ((x l : ℝ) : ℂ))

theorem affFam_contDiffOn {Ω : Set (E n)} (k : Fin (n + 1)) : ContDiffOn ℝ ∞ (affFam k) Ω := by
  refine Fin.cases ?_ (fun l => ?_) k
  · exact contDiffOn_const
  · show ContDiffOn ℝ ∞ (fun x : E n => ((x l : ℝ) : ℂ)) Ω
    exact (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff).contDiffOn

/-- First moment `(R₁ᵀ v)(y) = ∫ R₁(w,y) v(w) dw`. -/
def mom1 (R₁ : P n → ℂ) (v : E n → ℂ) (y : E n) : ℂ := ∫ w, R₁ (w, y) * v w

/-- A local operator of order `≤ l` (`l ≤ 1`): the `S`, `T` of (effective), TeX 1184–1196:
`dF(X)` in (i), `0` in (ii), multiplication in (iii). -/
def LocOp (l : ℕ) (T : (E n → ℂ) → E n → ℂ) : Prop :=
  ∃ (τ1 : E n → Fin n → ℂ) (τ0 : E n → ℂ),
    (∀ F x, T F x = ∑ i, τ1 x i * d1 F i x + τ0 x * F x) ∧ (l = 0 → τ1 = 0) ∧ (l = 1 → τ0 = 0)

/-- `∑ᵢₖ |Cⁱᵏ|` as a complex function (the `J` of case (ii)). -/
def Jsum (Cd : E n → Matrix (Fin n) (Fin n) ℂ) (y : E n) : ℂ :=
  ((∑ i, ∑ k, ‖Cd y i k‖ : ℝ) : ℂ)

namespace Collar
variable (C : Collar n)

/-- The tube `𝒯 = {y ∈ Y°, d(x,y) < R}` of §4. -/
def innerTube : Set (P n) := {p | p.2 ∈ interior C.Y ∧ C.ed p.1 p.2 < ENNReal.ofReal C.R}

/-- `θ = θ₀(d/r(y))`; set to `1` where `d ≥ 3r` (also where `d` is infinite), so no junk value
of `toReal` enters. -/
def cut (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (p : P n) : ℝ :=
  if C.ed p.1 p.2 < ENNReal.ofReal (3 * C.r m s p.2) then θ₀ (C.d p.1 p.2 / C.r m s p.2) else 1

/-- The annulus `2r < d < 3r` about `y` (the domain of `M2`). -/
def ann (m : ℕ) (s : ℝ) (y : E n) : Set (E n) :=
  {w | ENNReal.ofReal (2 * C.r m s y) < C.ed w y ∧ C.ed w y < ENNReal.ofReal (3 * C.r m s y)}

/-- The wider annulus `r < d < 4r` (domain of the tests in F2b). -/
def annWide (m : ℕ) (s : ℝ) (y : E n) : Set (E n) :=
  {w | ENNReal.ofReal (C.r m s y) < C.ed w y ∧ C.ed w y < ENNReal.ofReal (4 * C.r m s y)}

def annP (m : ℕ) (s : ℝ) : Set (P n) := {p | p.2 ∈ C.Y ∧ p.1 ∈ C.ann m s p.2}

def annWideP (m : ℕ) (s : ℝ) : Set (P n) := {p | p.2 ∈ interior C.Y ∧ p.1 ∈ C.annWide m s p.2}

end Collar

/-- **Cut regularity** (integrator, 2026-12-19; requested by the E1 and E3 owners): the cutoff
`θ = θ₀(d(x,y)/r(y))` is `C^∞` wherever `y ∈ Y°`, with `|∂^k θ| ≤ C_k r(y)^{-k}`, uniformly in
`m ≥ m₀`, `s` and the collar (bounds `K`).  `θ₀` is constant for `d ≤ 2r` and `d ≥ 3r`, so this
needs smoothness of the collar distance only on the band `2r ≤ d ≤ 3r`, inside the uniform
normal radius (BG). -/
def CutRegStmt (n : ℕ) : Prop :=
  ∀ (_hn : 2 ≤ n) (K : ℕ → ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ →
    ∃ m₀ : ℕ, ∃ Cj : ℕ → ℝ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ C : Collar n, C.Bounded K →
      ContDiffOn ℝ ∞ (C.cut θ₀ m s) {p : P n | p.2 ∈ interior C.Y} ∧
      ∀ k : ℕ, ∀ p : P n, p.2 ∈ interior C.Y →
        ‖iteratedFDeriv ℝ k (C.cut θ₀ m s) p‖ ≤ Cj k * C.r m s p.2 ^ (-(k : ℝ))

namespace Collar
variable (C : Collar n)

/-- The intermediate region `z/2 < d < 3z`, `y ∈ Y`, of (one_value) and of `TraceHyp` (c)
(definitionally the set used there). -/
def midP (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p.2 ∈ C.Y ∧ ENNReal.ofReal (C.z m s p.2 / 2) < C.ed p.1 p.2 ∧
    C.ed p.1 p.2 < ENNReal.ofReal (3 * C.z m s p.2)}

/-- The Green hypotheses of F2b: `|G| + |x-w||∂_w G| ≤ C_G |x-w|^{2α-n}` and `C¹` off `x`. -/
def GreenBd (CG : ℝ) (G : P n → ℂ) : Prop :=
  (∀ x ∈ C.Ω, ∀ w ∈ C.Ω, x ≠ w → DifferentiableAt ℝ (fun w' => G (x, w')) w ∧
    ‖G (x, w)‖ + ‖x - w‖ * ‖fderiv ℝ (fun w' => G (x, w')) w‖ ≤
      CG * ‖x - w‖ ^ (2 * alphaN n - n)) ∧
  (∀ x ∈ C.Ω, ContDiffOn ℝ 1 (fun w' => G (x, w')) ((C.Ω : Set (E n)) \ {x}))

/-- The hypothesis on `v` in F2b. -/
def VBd (Cv : ℝ) (v : E n → ℂ) : Prop :=
  ContDiffOn ℝ 1 v C.Ω ∧ ∀ w ∈ C.Ω, Cv⁻¹ ≤ ‖v w‖ ∧ ‖v w‖ ≤ Cv ∧ ‖fderiv ℝ v w‖ ≤ Cv

/-- A family interpolating jets of order `l` (`I_z` of Lemma 4.3): `C^{l+1}` bounds and
bounded coefficients reproducing any value (and, if `l = 1`, differential) at any point. -/
def JetFamily {q : ℕ} (l : ℕ) (Cf : ℝ) (Vf : Fin q → E n → ℂ) : Prop :=
  (∀ k, ContDiffOn ℝ (l + 1 : ℕ) (Vf k) C.Ω ∧
    ∀ x ∈ C.Ω, ∀ j ≤ l + 1, ‖iteratedFDeriv ℝ j (Vf k) x‖ ≤ Cf) ∧
  ∀ z ∈ C.Ω, ∀ (c₀ : ℂ) (c₁ : E n →L[ℝ] ℂ), ∃ coef : Fin q → ℂ,
    (∑ k, ‖coef k‖) ≤ Cf * (‖c₀‖ + ‖c₁‖) ∧ (∑ k, coef k * Vf k z) = c₀ ∧
      (l = 1 → fderiv ℝ (fun x => ∑ k, coef k * Vf k x) z = c₁)

/-- `sup_{supp φ} r`. -/
def rsup (m : ℕ) (s : ℝ) (φ : E n → ℂ) : ℝ≥0∞ := ⨆ x ∈ tsupport φ, ENNReal.ofReal (C.r m s x)

/-- `TraceHyp` (c), the conjunct supplied by F2b through E1–E3. -/
def TraceC (m : ℕ) (s CH : ℝ) (H : P n → ℂ) (a : E n → ℂ) : Prop :=
  ∀ᵐ p ∂(volume.restrict (C.midP m s)),
    ‖H p‖ₑ ≤ ENNReal.ofReal (CH * C.z m s p.2 ^ (-(n : ℝ))) *
      (‖a p.2‖ₑ + ENNReal.ofReal (C.r m s p.2 ^ ((n : ℝ) / 2)) * C.M2 m s H p.2 ^ (1 / 2 : ℝ))

/-- The other five conjuncts of `TraceHyp` ((a), (b), (c'), (d1), (d2)), supplied by T-glue
(interior `H²` in `2n` variables, normalization, (Greenbounds), C8 bounds). -/
def TraceRest (m : ℕ) (s σ CF Cprep : ℝ) (L₁ L₂ : Op n) (H F₀ : P n → ℂ)
    (DH : P n → P n →L[ℝ] ℂ) (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (J : E n → ℂ) : Prop :=
  (∃ O : Opens (P n), C.Tube m s ⊆ O ∧
    (∀ Q ⊆ (O : Set (P n)), IsCompact Q → MemLp H 2 (volume.restrict Q) ∧
      MemLp DH 2 (volume.restrict Q) ∧ MemLp D2H 2 (volume.restrict Q)) ∧
    TauCeti.HasWeakFDerivOn volume O H DH ∧ TauCeti.HasWeakFDerivOn volume O DH D2H) ∧
  (∀ φ, TestOn (C.Tube m s) φ →
    (∫ p, H p * inX L₁.appT φ p = 0) ∧ (∫ p, H p * inY L₂.appT φ p) = ∫ p, F₀ p * φ p) ∧
  (∀ᵐ p ∂(volume.restrict (C.Tube m s)),
    ‖F₀ p‖ ≤ CF * C.d p.1 p.2 ^ (-σ) * ‖J p.2‖) ∧
  (H =ᵐ[volume.restrict {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ C.W}] 0) ∧
  (∫⁻ p in {p : P n | p ∈ C.Tube m s ∧ p.2 ∈ tsupport (fderiv ℝ C.χ) ∧ p.2 ∉ C.W},
      ‖H p‖ₑ ^ 2 + ‖DH p‖ₑ ^ 2) ≤ ENNReal.ofReal Cprep

end Collar

namespace Setting
variable (S : Setting n)

/-- `H` vanishes for exterior centers (`I.Vanishes`, dilated). -/
def Van : Prop := S.H =ᵐ[volume.restrict (((S.C.Ω : Set (E n)) ×ˢ S.C.W) ∩ offDiag)] 0

/-- Further uniform coefficient bounds used by E5 (enodes-e5-2 report): `c` (a.e.), `∂b₁`, `∂²a₁`
on `Y`.  In (i), (ii) `c = 0` and the derivatives are bounded uniformly in the dilation; in (iii)
`c` involves the dilated `q`, bounded a.e. since `q ∈ L^∞` near `0`. -/
def CoeffBound2 (Ka : ℝ) : Prop :=
  (∀ᵐ x ∂(volume.restrict S.C.Y), ‖S.L₁.c x‖ ≤ Ka ∧ ‖S.L₂.c x‖ ≤ Ka) ∧
    ∀ x ∈ S.C.Y, ∀ i k, ‖fderiv ℝ (fun z => S.L₁.b z i) x‖ ≤ Ka ∧
      ‖iteratedFDeriv ℝ 2 (fun z => S.L₁.a z i k) x‖ ≤ Ka

/-- Uniform bounds on the coefficients used by the commutators. -/
def CoeffBound (Kc : ℝ) : Prop :=
  ∀ x ∈ S.C.Ω, ∀ i k,
    ‖S.L₁.a x i k‖ ≤ Kc ∧ ‖fderiv ℝ (fun z => S.L₁.a z i k) x‖ ≤ Kc ∧ ‖S.L₁.b x i‖ ≤ Kc ∧
    ‖S.L₂.a x i k‖ ≤ Kc ∧ ‖fderiv ℝ (fun z => S.L₂.a z i k) x‖ ≤ Kc ∧ ‖S.L₂.b x i‖ ≤ Kc

/-- `B` is a second order operator with `L²_loc` coefficients vanishing on `W` (all cases). -/
def BForm (c2 : E n → Matrix (Fin n) (Fin n) ℂ) (c1 : E n → Fin n → ℂ) (c0 : E n → ℂ) :
    Prop :=
  (∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → ∀ y, S.B φ y =
    -(∑ i, ∑ k, c2 y i k * d2 φ i k y) + ∑ i, c1 y i * d1 φ i y + c0 y * φ y) ∧
  (∀ i k, L2Loc (S.C.Ω : Set (E n)) (fun x => c2 x i k)) ∧
  (∀ i, L2Loc (S.C.Ω : Set (E n)) (fun x => c1 x i)) ∧ L2Loc (S.C.Ω : Set (E n)) c0 ∧
  (∀ i k, (fun x => c2 x i k) =ᵐ[volume.restrict S.C.W] 0) ∧
  (∀ i, (fun x => c1 x i) =ᵐ[volume.restrict S.C.W] 0) ∧ c0 =ᵐ[volume.restrict S.C.W] 0

/-- The coefficients of `B` are `O(J)` on `Y` (TeX 878–883, 1263–1270). -/
def BSize (CJ : ℝ) (J : E n → ℂ) : Prop :=
  ∃ c2 c1 c0, S.BForm c2 c1 c0 ∧ ∀ y ∈ S.C.Y,
    (∑ i, ∑ k, ‖c2 y i k‖) + (∑ i, ‖c1 y i‖) + ‖c0 y‖ ≤ CJ * ‖J y‖

/-- An extension `H'` of `H` (output of D5 at one `s`) on an open set containing the tube. -/
def ExtAt (m : ℕ) (s : ℝ) (N : Set (P n)) (H' : P n → ℂ) : Prop :=
  IsOpen N ∧ S.C.Tube m s ⊆ N ∧ N ⊆ offDiag ∧
    WeakMixed S.L₁ S.L₂ S.B (cross (S.C.Ω : Set (E n)) S.C.W ∪ N) S.G H' ∧
    H' =ᵐ[volume.restrict (cross (S.C.Ω : Set (E n)) S.C.W)] S.H

/-- One extension on (uniontube) for all `s` (cases (ii), (iii)). -/
def UnionExt (m : ℕ) (N : Set (P n)) (H' : P n → ℂ) : Prop :=
  IsOpen N ∧ (⋃ s ∈ Ioc (0 : ℝ) 1, S.C.Tube m s) ⊆ N ∧ N ⊆ offDiag ∧
    WeakMixed S.L₁ S.L₂ S.B (cross (S.C.Ω : Set (E n)) S.C.W ∪ N) S.G H' ∧
    H' =ᵐ[volume.restrict (cross (S.C.Ω : Set (E n)) S.C.W)] S.H

/-- `K = θ H'`, (errors). -/
def Kker (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (H' : P n → ℂ) (p : P n) : ℂ :=
  (S.C.cut θ₀ m s p : ℂ) * H' p

/-- `⟨R₂, Φ⟩` for `R₂ = [A₂ᵀ_y, θ]H - (1-θ) B_yᵀ G` (commutators): the commutator part is the
function `R₂c`, the last term is defined by transposition (TeX 1064–1066). -/
def R2pair (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (R₂c Φ : P n → ℂ) : ℂ :=
  (∫ p, R₂c p * Φ p) -
    ∫ p in {p : P n | p.2 ∈ interior S.C.Y},
      S.G p * inY S.B (fun q => (1 - (S.C.cut θ₀ m s q : ℂ)) * Φ q) p

/-- `(R₂ u)(x)`, the second moment, with the same transposition.  The input of `B` is cut off
by `χ` (enodes reading, item 1): it is then `C^∞` with compact support whenever `u` is `C^∞` near
`tsupport χ`, so `BForm` determines it; for `x ∈ Y₀` the value is unchanged (`near_one`). -/
def mom2 (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (R₂c : P n → ℂ) (u : E n → ℂ) (x : E n) : ℂ :=
  (∫ y, R₂c (x, y) * u y) -
    ∫ y in interior S.C.Y,
      S.G (x, y) * S.B (fun y' => (1 - (S.C.cut θ₀ m s (x, y') : ℂ)) * (S.C.χ y' : ℂ) * u y') y

/-- **E1 conclusion**: the errors `R₁ = A_{1,x}K` and `R₂` (through `R₂c`), their supports,
the weak identities on the tube and the commutator bounds (constant `Cc`).  `pair1` is
literally the pairing hypothesis of F2b (with `H'`); `pair2` needs `C¹` only in each `y`-slice
(enodes reading, item 4: in (iii) `A₁ᵀφ` is only bounded in `x`). -/
def Errors (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ) (H' R₁ R₂c : P n → ℂ) : Prop :=
  (∀ p : P n, R₁ p ≠ 0 → p.2 ∈ interior S.C.Y ∧ p.2 ∉ S.C.W ∧
    ENNReal.ofReal (2 * S.C.r m s p.2) ≤ S.C.ed p.1 p.2 ∧
    S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2)) ∧
  (∀ p : P n, R₂c p ≠ 0 → p.2 ∈ interior S.C.Y ∧ p.2 ∉ S.C.W ∧
    ENNReal.ofReal (2 * S.C.r m s p.2) ≤ S.C.ed p.1 p.2 ∧
    S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2)) ∧
  L2LocOn S.C.innerTube R₁ ∧ L2LocOn S.C.innerTube R₂c ∧
  (∀ y, Integrable (fun w => R₁ (w, y))) ∧
  -- revised (enodes-e12-3 report, 2026-12-19): x-slices of `R₂c` are only required for
  -- `x ∈ Y₀`, the sole use (`mom2`, `MassId`); for `x` near `∂Y` the `ExtAt` neighbourhood
  -- gives no control of the band slice.
  (∀ x ∈ S.C.Y₀, Integrable (fun y => R₂c (x, y))) ∧
  (∀ φ, TestOn S.C.innerTube φ →
    ∫ p, S.Kker θ₀ m s H' p * inX S.L₁.appT φ p = ∫ p, R₁ p * φ p) ∧
  (∀ φ, TestOn S.C.innerTube φ →
    (∫ p, S.Kker θ₀ m s H' p * inY S.L₂.app φ p) - (∫ p, S.G p * inY S.B φ p) =
      S.R2pair θ₀ m s R₂c φ) ∧
  (∀ y ∈ S.C.Y, ∀ φ : E n → ℂ, ContDiffOn ℝ 1 φ (S.C.annWide m s y) →
    ‖∫ w, R₁ (w, y) * φ w‖ₑ ≤ ENNReal.ofReal Cc *
      ∫⁻ w in S.C.ann m s y, ‖H' (w, y)‖ₑ *
        ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * ‖φ w‖ + (S.C.r m s y)⁻¹ * ‖fderiv ℝ φ w‖)) ∧
  -- revised (enodes-e12-2 report, 2026-12-19): `Φ` must vanish for `y` outside a compact
  -- `Q ⊆ interior Y`.  `R₂c` contains `D_y H'` and is cut off at `∂Y` (first clause), so the
  -- bound needs an integration by parts in `y` with no boundary term; the only consumer (E5)
  -- uses `Φ` built from `φ` with `tsupport φ ⊆ Y₀`, and `closure Y₀ ⊆ interior Y`.
  (∀ Φ : P n → ℂ, Measurable Φ →
    (∃ Q : Set (E n), IsCompact Q ∧ Q ⊆ interior S.C.Y ∧ ∀ p : P n, Φ p ≠ 0 → p.2 ∈ Q) →
    (∀ x, ContDiffOn ℝ 1 (fun y => Φ (x, y)) {y | (x, y) ∈ S.C.annWideP m s}) →
    ‖∫ p, R₂c p * Φ p‖ₑ ≤ ENNReal.ofReal Cc *
      ∫⁻ p in S.C.annP m s, ‖H' p‖ₑ *
        ENNReal.ofReal ((S.C.r m s p.2 ^ 2)⁻¹ * ‖Φ p‖ +
          (S.C.r m s p.2)⁻¹ * ‖fderiv ℝ (fun y => Φ (p.1, y)) p.2‖))

/-- **E2 conclusion** (commutation): `A₁R₂ - R₁A₂ = -B` on product tests with inputs in `Y°`,
and `K = G R₁` on the tube. -/
def Inner (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (H' R₁ R₂c : P n → ℂ) : Prop :=
  (∀ ψ φ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S.C.Ω →
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior S.C.Y →
    S.R2pair θ₀ m s R₂c (fun p => S.L₁.appT ψ p.1 * φ p.2) -
        (∫ p, R₁ p * (ψ p.1 * S.L₂.app φ p.2)) = -∫ x, ψ x * S.B φ x) ∧
  S.Kker θ₀ m s H' =ᵐ[volume.restrict S.C.innerTube] fun p => ∫ w, S.G (p.1, w) * R₁ (w, p.2)

/-- **E3 conclusion** (mass), TeX 1121–1131, for solutions `A₁ᵀv = 0`, `A₂u = 0`.  `B` acts on
`χu` (equal to `u` near `closure Y₀`), so the value is never a junk value of `B`. -/
def MassId (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (R₁ R₂c : P n → ℂ) (v u : E n → ℂ) : Prop :=
  L2Loc (interior S.C.Y) (mom1 R₁ v) ∧
  (∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior S.C.Y →
    ∫ y, mom1 R₁ v y * S.L₂.app φ y = ∫ y, v y * S.B φ y) ∧
  (∀ y ∈ S.C.W, mom1 R₁ v y = 0) ∧
  L2Loc S.C.Y₀ (S.mom2 θ₀ m s R₂c u) ∧
  (∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S.C.Y₀ →
    ∫ x, S.mom2 θ₀ m s R₂c u x * S.L₁.appT ψ x =
      -∫ x, ψ x * S.B (fun y => (S.C.χ y : ℂ) * u y) x) ∧
  ∃ b : E n, ∃ ρb > (0 : ℝ), Metric.ball b ρb ⊆ S.C.Y₀ ∩ S.C.W ∧
    ∀ x ∈ Metric.ball b ρb, S.mom2 θ₀ m s R₂c u x = 0

/-- `A₁ᵀ v = 0` very weakly on `Ω`. -/
def SolT (v : E n → ℂ) : Prop :=
  ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S.C.Ω →
    ∫ x, v x * S.L₁.app φ x = 0

/-- `A₂ u = 0` very weakly on `Ω`. -/
def Sol (u : E n → ℂ) : Prop :=
  ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S.C.Ω →
    ∫ x, u x * S.L₂.appT φ x = 0

/-- Case (ii) data: affine functions solve both equations and are annihilated by `B`, `Bᵀ`. -/
def AffineSol : Prop :=
  ∀ k : Fin (n + 1), S.SolT (affFam k) ∧ S.Sol (affFam k) ∧
    (∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S.C.Ω →
      ∫ x, affFam k x * S.B φ x = 0) ∧ ∀ x, S.B (affFam k) x = 0

/-- `⟨ℰF, φ⟩` for `ℰ = B + A₁T + SᵀA₂` (effective), TeX 1196. -/
def Epair (T Sop : (E n → ℂ) → E n → ℂ) (F φ : E n → ℂ) : ℂ :=
  (∫ x, S.B F x * φ x) + (∫ x, T F x * S.L₁.appT φ x) + ∫ x, S.L₂.app F x * Sop φ x

/-- **E5 conclusion** (quadratic), for `ℰ` applied to monomials of degree `≤ 3`. -/
def TestBound (T Sop : (E n → ℂ) → E n → ℂ) (m : ℕ) (s : ℝ) (l : ℕ) (θ : ℝ)
    (Adom : Set (E n)) (J a : E n → ℂ) (Cm : ℝ) : Prop :=
  ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S.C.Y₀ →
    ∀ ν : Fin n → ℕ, ∑ i, ν i ≤ 3 →
      ‖S.Epair T Sop (mono ν) φ‖ₑ ≤ ENNReal.ofReal Cm * S.C.rsup m s φ ^ ((n : ℝ) / 2 + l) *
        S.C.As2 m s θ Adom J a ^ (1 / 2 : ℝ) * c2norm φ

end Setting

/-- Collar facts that `Collar` does not record; supplied by D1b `collar_std` (§8). -/
structure Collar.StdFacts (C : Collar n) : Prop where
  Yconn : IsConnected (interior C.Y)
  Yfront : volume (frontier C.Y) = 0
  psi0 : C.ψ 0 = 0
  negW : ∀ y ∈ C.Y, C.ψ y < 0 → y ∈ C.W

/-- Standing hypotheses on a dilated `Setting` used throughout §4.  Sources (DESIGN.md §0):
`cstd` from D1b `collar_std`, `van` from `van_of_dilation`, `coeff` and `bform` from the
per-case Setup (`bdef`, `B_eq`). -/
structure Setting.Std (S : Setting n) (K : ℕ → ℝ) (Kc : ℝ) : Prop where
  bounded : S.C.Bounded K
  coeff : S.CoeffBound Kc
  van : S.Van
  bform : ∃ c2 c1 c0, S.BForm c2 c1 c0
  cstd : S.C.StdFacts
  /-- Uniform margin of `½Y` in `Y₀` (TeX 816–818: `Y₀ ⋐ Y°` is fixed in collar coordinates,
  uniformly by smooth convergence).  Added 2026-12-19 (enodes-e7 report): E7 tests bumps of scale
  `ε → 0` at the contact point `y_* ∈ Yh` (TeX 1342), which needs a `j`-uniform ball in `Y₀`;
  `Collar` records only `Yh ⊆ Y₀`.  Supplied by D1b `collar_std`. -/
  marg : ∀ y ∈ S.C.Yh, Metric.ball y (K 0)⁻¹ ⊆ S.C.Y₀

/-! ## §5 D5 companion and E1–E3 -/

/-- D5 companion (uniontube), TeX 1042–1050 (not stated in design/collar): in (ii), (iii) the
continuations for different `s` glue to one continuation on the union of the tubes. -/
def UnionTubeStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (S : Setting n) (m : ℕ), IsConnected (interior S.C.Y) →
    (∀ s ∈ Ioc (0 : ℝ) 1, S.ExtendsTo (S.spheres m s)) →
    ∃ N H', S.UnionExt m N H'

/-- **E1** (errors), (commutators), TeX 1050–1068. -/
def ErrorsStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ →
    ∃ Cc : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.Std K Kc →
      ∀ (N : Set (P n)) (H' : P n → ℂ), S.ExtAt m s N H' →
        ∃ R₁ R₂c : P n → ℂ, S.Errors θ₀ m s Cc H' R₁ R₂c

/-- **E2** `lemma_inner` (Lemma 4.1, TeX 1078–1116).  The Green bound is a hypothesis (the
proof uses (Greenbounds) and Young's inequality for `R₂φ ∈ L²_c`); `m₀` does not depend on it. -/
def InnerStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.Std K Kc →
      ∀ CG : ℝ, S.C.GreenBd CG S.G →
      ∀ (N : Set (P n)) (H' : P n → ℂ) (Cc : ℝ) (R₁ R₂c : P n → ℂ), S.ExtAt m s N H' →
        S.Errors θ₀ m s Cc H' R₁ R₂c → S.Inner θ₀ m s H' R₁ R₂c

/-- **E3a** (mass), TeX 1118–1136, for very weak solutions that are `C¹` on `Ω` (in (iii)
`W^{2,p}`, `p > n`).  Either `u` is `C^∞` on `Ω` (then `χu` is a global test function) or `B`
is multiplication (case (iii)); the former `C²` branch is dropped (enodes reading, item 1). -/
def MassStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.Std K Kc →
      ∀ (N : Set (P n)) (H' : P n → ℂ) (Cc : ℝ) (R₁ R₂c : P n → ℂ), S.ExtAt m s N H' →
        S.Errors θ₀ m s Cc H' R₁ R₂c → S.Inner θ₀ m s H' R₁ R₂c →
      ∀ v u : E n → ℂ, ContDiffOn ℝ 1 v S.C.Ω → ContDiffOn ℝ 1 u S.C.Ω → S.SolT v → S.Sol u →
        (ContDiffOn ℝ ∞ u S.C.Ω ∨ ∃ c0 : E n → ℂ, ∀ φ y, S.B φ y = c0 y * φ y) →
        S.MassId θ₀ m s R₁ R₂c v u

/-- **E3b** unique continuation for very weak `L²` solutions of `A₂ᵀw = 0` (resp. `A₁w = 0`);
used with `mass` to identify the moments. -/
def VeryWeakUCPStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (O : Opens (E n)), IsConnected (O : Set (E n)) →
    ∀ L : Op n, L.Admissible O → ∀ (tr : Bool) (w : E n → ℂ), L2Loc (O : Set (E n)) w →
      (∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∫ x, w x * (if tr then L.appT φ x else L.app φ x) = 0) →
      ∀ V : Set (E n), IsOpen V → V.Nonempty → V ⊆ O → w =ᵐ[volume.restrict V] 0 →
        w =ᵐ[volume.restrict (O : Set (E n))] 0

/-- **E3 (ii)** (affine_moment) in (ii): `R₁ᵀ1 = R₁ᵀx = 0`, `R₂1 = R₂x = 0`. -/
def MomentsIIStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.Std K Kc → S.AffineSol →
      ∀ (N : Set (P n)) (H' : P n → ℂ) (Cc : ℝ) (R₁ R₂c : P n → ℂ), S.ExtAt m s N H' →
        S.Errors θ₀ m s Cc H' R₁ R₂c → S.Inner θ₀ m s H' R₁ R₂c →
        (∀ k, mom1 R₁ (affFam k) =ᵐ[volume.restrict (interior S.C.Y)] 0) ∧
        (∀ k, S.mom2 θ₀ m s R₂c (affFam k) =ᵐ[volume.restrict S.C.Y₀] 0)

/-- **E3 (iii)**: the moments of fixed solutions do not depend on `s` (TeX 1134–1136). -/
def MomentsIIIStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ S : Setting n, S.Std K Kc →
      ∀ v u : E n → ℂ, ContDiffOn ℝ 1 v S.C.Ω → ContDiffOn ℝ 1 u S.C.Ω → S.SolT v → S.Sol u →
        (∃ c0 : E n → ℂ, ∀ φ y, S.B φ y = c0 y * φ y) →
      ∀ s₁ ∈ Ioc (0 : ℝ) 1, ∀ s₂ ∈ Ioc (0 : ℝ) 1,
      ∀ (N₁ N₂ : Set (P n)) (H₁ H₂ : P n → ℂ) (Cc₁ Cc₂ : ℝ) (R₁ R₂c R₁' R₂c' : P n → ℂ),
        S.ExtAt m s₁ N₁ H₁ → S.Errors θ₀ m s₁ Cc₁ H₁ R₁ R₂c → S.Inner θ₀ m s₁ H₁ R₁ R₂c →
        S.ExtAt m s₂ N₂ H₂ → S.Errors θ₀ m s₂ Cc₂ H₂ R₁' R₂c' → S.Inner θ₀ m s₂ H₂ R₁' R₂c' →
        mom1 R₁ v =ᵐ[volume.restrict (interior S.C.Y)] mom1 R₁' v ∧
        S.mom2 θ₀ m s₁ R₂c u =ᵐ[volume.restrict S.C.Y₀] S.mom2 θ₀ m s₂ R₂c' u

/-! ## §6 Line-up with F2b and F2 -/

/-- **E4a** `one_value_rep` (TeX 1666–1700 read against §4): from `K = G R₁` and the
supports, a representative `Hr` of the continuation satisfies the hypotheses of
`intermediate_bound` *literally*, with `a = R₁ᵀv / v`.  (`3r ≤ z/2`, `3z < R` for large `m`;
the boundary `∂Y` is null.) -/
def OneValueRepStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ →
    ∃ m₀ : ℕ, ∀ (CG Cv : ℝ), ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.Std K Kc →
      S.C.GreenBd CG S.G → ∀ v : E n → ℂ, S.C.VBd Cv v →
      ∀ (N : Set (P n)) (H' : P n → ℂ) (Cc : ℝ) (R₁ R₂c : P n → ℂ), S.ExtAt m s N H' →
        S.Errors θ₀ m s Cc H' R₁ R₂c → S.Inner θ₀ m s H' R₁ R₂c →
      ∃ Hr : P n → ℂ, Hr =ᵐ[volume] H' ∧ (∀ y, S.C.M2 m s Hr y = S.C.M2 m s H' y) ∧
        (∀ y ∈ S.C.Y, ∀ φ : E n → ℂ,
          ContDiffOn ℝ 1 φ {w | ENNReal.ofReal (S.C.r m s y) < S.C.ed w y ∧
            S.C.ed w y < ENNReal.ofReal (4 * S.C.r m s y)} →
          ‖∫ w, R₁ (w, y) * φ w‖ₑ ≤ ENNReal.ofReal Cc *
            ∫⁻ w in {w | ENNReal.ofReal (2 * S.C.r m s y) < S.C.ed w y ∧
                S.C.ed w y < ENNReal.ofReal (3 * S.C.r m s y)},
              ‖Hr (w, y)‖ₑ * ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * ‖φ w‖ +
                (S.C.r m s y)⁻¹ * ‖fderiv ℝ φ w‖)) ∧
        (∀ y ∈ S.C.Y, ∀ x, ENNReal.ofReal (S.C.z m s y / 2) < S.C.ed x y →
          S.C.ed x y < ENNReal.ofReal (3 * S.C.z m s y) →
          Hr (x, y) = (fun y => mom1 R₁ v y / v y) y * S.G (x, y) +
            ∫ w, R₁ (w, y) * (S.G (x, w) - S.G (x, y) * v w / v y))

/-! ## §7 E5–E7 -/

/-- **E5** `lemma_tests` (Lemma 4.3, TeX 1198–1275), stated for `ℰ` on monomials (the
coefficient extraction is done in E6/E7).  `m₀` does not depend on `CJ, Cf, CG, Cc` (enodes
reading, item 2).  Inputs: E1, E2, the annihilation of the
interpolating families by `R₁ᵀ + S`, `R₂ - T` (E3), the size of `B` and the trace bound (F2). -/
def TestsStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ → ∀ l : ℕ, l ≤ 1 →
    ∀ (θ : ℝ) (q : ℕ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (CJ Cf CG Cc Cm : ℝ), ∃ Cm' : ℝ,
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ S : Setting n, S.Std K Kc → S.CoeffBound2 Kc → S.C.GreenBd CG S.G →
    ∀ (T Sop : (E n → ℂ) → E n → ℂ), LocOp l T → LocOp l Sop →
    ∀ (Vf Uf : Fin q → E n → ℂ), S.C.JetFamily l Cf Vf → S.C.JetFamily l Cf Uf →
    -- `B` is only pinned on `C^∞` inputs; `mom2 (Uf k)` feeds it `(1-cut)χ Uf k` (enodes-e5 report);
    -- the `l`/`θ` ranges make the B-tail summable against `As2` (enodes-e5-2 report).
    (((∀ k, ContDiffOn ℝ ∞ (Uf k) S.C.Ω) ∧ l = 1 ∧ θ ≤ 0) ∨
      ((∃ c0 : E n → ℂ, ∀ φ y, S.B φ y = c0 y * φ y) ∧ θ ≤ 2)) →
    ∀ (Adom : Set (E n)) (J a : E n → ℂ), tsupport S.C.χ ⊆ Adom → Adom ⊆ S.C.Y →
    S.BSize CJ J →
    ∀ (N : Set (P n)) (H' R₁ R₂c : P n → ℂ), S.ExtAt m s N H' →
      S.Errors θ₀ m s Cc H' R₁ R₂c → S.Inner θ₀ m s H' R₁ R₂c →
    (∀ k, (fun y => mom1 R₁ (Vf k) y + Sop (Vf k) y)
      =ᵐ[volume.restrict (interior S.C.Y)] 0) →
    (∀ k, (fun x => S.mom2 θ₀ m s R₂c (Uf k) x - T (Uf k) x) =ᵐ[volume.restrict S.C.Y₀] 0) →
    (∫⁻ y in S.C.Y, ENNReal.ofReal (S.C.χ y ^ 2) * S.C.M2 m s H' y) ≤
      ENNReal.ofReal (Cm ^ 2) * S.C.As2 m s θ Adom J a →
    S.TestBound T Sop m s l θ Adom J a Cm'

/-- **E6 (ii)** (TeX 1277–1303): uniform test bounds for all `s` force `C = 0` near `0`. -/
def LinIIStmt (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (K : ℕ → ℝ) (Kc : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ Cm' : ℝ,
    ∀ S : Setting n, S.Std K Kc → ∀ Cd : E n → Matrix (Fin n) (Fin n) ℂ,
    (∀ φ y, S.B φ y = -(∑ i, ∑ k, Cd y i k * d2 φ i k y)) →
    (∀ i k, L2Loc (S.C.Ω : Set (E n)) (fun x => Cd x i k)) →
    (∀ i k, (fun x => Cd x i k) =ᵐ[volume.restrict S.C.W] 0) →
    (∀ᵐ x ∂(volume.restrict (S.C.Ω : Set (E n))), (Cd x).transpose = Cd x) →
    (∀ s ∈ Ioc (0 : ℝ) 1, S.TestBound 0 0 m s 1 0 S.C.Y (Jsum Cd) 0 Cm') →
    ∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => Cd x i k) =ᵐ[volume.restrict V] 0

/-- **E6 (iii)** (TeX 1277–1311): with `a = R₁ᵀv/v`, `b = R₂u/u` (given through the moments
`wa = a v`, `wb = b u` and their (mass) identities), uniform test bounds force `f = 0` near `0`. -/
def LinIIIStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ Cm' : ℝ,
    ∀ S : Setting n, S.Std K Kc →
    ∀ (gd : E n → Matrix (Fin n) (Fin n) ℝ) (A₀ A₁ : E n → Fin n → ℂ) (q₀ q₁ f : E n → ℂ),
    SmoothElliptic S.C.Ω gd → (∀ i, ContDiffOn ℝ ∞ (fun x => A₀ x i) S.C.Ω) →
    (∀ i, ContDiffOn ℝ ∞ (fun x => A₁ x i) S.C.Ω) →
    LInfLoc (S.C.Ω : Set (E n)) q₀ → LInfLoc (S.C.Ω : Set (E n)) q₁ →
    S.L₁ = magOp gd A₀ q₀ → S.L₂ = magOp gd A₁ q₁ →
    (∀ φ y, S.B φ y = (Jg gd y : ℂ) * f y * φ y) →
    L2Loc (S.C.Ω : Set (E n)) f → f =ᵐ[volume.restrict S.C.W] 0 →
    ∀ (a₀ b₀ v u wa wb : E n → ℂ) (Cv : ℝ), 0 < Cv → S.C.VBd Cv v → S.C.VBd Cv u →
    S.SolT v → S.Sol u →
    L2Loc (interior S.C.Y) wa →
    (∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ interior S.C.Y →
      ∫ y, wa y * S.L₂.app φ y = ∫ y, v y * S.B φ y) →
    (∀ y ∈ S.C.W, wa y = 0) →
    (fun y => a₀ y * v y) =ᵐ[volume.restrict (interior S.C.Y)] wa →
    L2Loc S.C.Y₀ wb →
    (∀ ψ : E n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S.C.Y₀ →
      ∫ x, wb x * S.L₁.appT ψ x = -∫ x, ψ x * S.B (fun y => (S.C.χ y : ℂ) * u y) x) →
    (fun x => b₀ x * u x) =ᵐ[volume.restrict S.C.Y₀] wb →
    (∀ s ∈ Ioc (0 : ℝ) 1, S.TestBound (fun F x => b₀ x * F x) (fun F x => -(a₀ x * F x))
      m s 0 (1 / 4) (tsupport S.C.χ) f a₀ Cm') →
    ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0

/-- The dilated data of case (i) at one dilation: balanced operators, frames `U, V`
((frames), TeX 613–617) and the vector fields `X, Y'` with `TU₂ = U₂ - U₁`,
`SV₁ = V₂ - V₁` (TeX 1186–1189).  Index `0` is `A₁`, index `1` is `A₂`. -/
structure CaseI (n : ℕ) where
  S : Setting n
  D : Fin 2 → E n → Matrix (Fin n) (Fin n) ℂ
  bb : Fin 2 → E n → Fin n → ℂ
  U : Fin 2 → Fin n → E n → ℂ
  V : Fin 2 → Fin n → E n → ℂ
  X : Fin n → E n → ℂ
  Yv : Fin n → E n → ℂ
  L₁_eq : S.L₁ = balancedOp (D 0) (bb 0)
  L₂_eq : S.L₂ = balancedOp (D 1) (bb 1)
  B_eq : ∀ φ y, S.B φ y = S.L₂.app φ y - S.L₁.app φ y
  real : ∀ j, ∃ (om : E n → ℂ) (Mr : E n → Matrix (Fin n) (Fin n) ℝ),
    ∀ x ∈ S.C.Ω, D j x = om x • cplx (Mr x)
  -- revised (enodes-e7-2 report, 2026-12-19): the balanced matrices are symmetric
  -- (`Dbal om g = om • cplx (√det g • g⁻¹)`); without this an antisymmetric divergence-free
  -- perturbation of `D 1` leaves the operators unchanged but makes `Jr` positive, and
  -- `ContactStmt` fails.
  symm : ∀ j, ∀ x ∈ S.C.Ω, ∀ i k, D j x i k = D j x k i
  smooth : (∀ j i k, ContDiffOn ℝ ∞ (fun x => D j x i k) S.C.Ω) ∧
    (∀ j i, ContDiffOn ℝ ∞ (fun x => bb j x i) S.C.Ω) ∧
    (∀ j l, ContDiffOn ℝ ∞ (U j l) S.C.Ω) ∧ (∀ j l, ContDiffOn ℝ ∞ (V j l) S.C.Ω) ∧
    (∀ i, ContDiffOn ℝ ∞ (X i) S.C.Ω) ∧ (∀ i, ContDiffOn ℝ ∞ (Yv i) S.C.Ω)
  divb : ∀ j, ∀ x ∈ S.C.Ω, ∑ i, d1 (fun z => bb j z i) i x = 0
  agreeW : ∀ x ∈ S.C.W, D 0 x = D 1 x ∧ bb 0 x = bb 1 x
  Ueq : ∀ j l, ∀ x ∈ S.C.Ω, (balancedOp (D j) (bb j)).app (U j l) x = 0
  Veq : ∀ j l, ∀ x ∈ S.C.Ω, (balancedOp (D j) (bb j)).appT (V j l) x = 0
  UW : ∀ l, ∀ x ∈ S.C.W, U 0 l x = U 1 l x
  VW : ∀ l, ∀ x ∈ S.C.W, V 0 l x = V 1 l x
  re : ∀ j l, ∀ x ∈ S.C.Ω, (U j l x).re = x l
  Xdef : ∀ l, ∀ x ∈ S.C.Ω, ∑ i, X i x * d1 (U 1 l) i x = U 1 l x - U 0 l x
  Ydef : ∀ l, ∀ x ∈ S.C.Ω, ∑ i, Yv i x * d1 (V 0 l) i x = V 1 l x - V 0 l x

namespace CaseI
variable (F : CaseI n)

/-- `TF = dF(X)`. -/
def T : (E n → ℂ) → E n → ℂ := fun φ x => ∑ i, F.X i x * d1 φ i x

/-- `SF = dF(Y')`. -/
def Sop : (E n → ℂ) → E n → ℂ := fun φ x => ∑ i, F.Yv i x * d1 φ i x

/-- `(1, V₁)`. -/
def Vfam : Fin (n + 1) → E n → ℂ := Fin.cons (fun _ => (1 : ℂ)) (F.V 0)

/-- `(1, U₂)`. -/
def Ufam : Fin (n + 1) → E n → ℂ := Fin.cons (fun _ => (1 : ℂ)) (F.U 1)

theorem Ufam_contDiffOn (k : Fin (n + 1)) : ContDiffOn ℝ ∞ (F.Ufam k) F.S.C.Ω := by
  refine Fin.cases ?_ (fun l => ?_) k
  · exact contDiffOn_const
  · exact F.smooth.2.2.1 1 l

/-- (size), TeX 877–878: `J = |j¹C| + |j³(U₂-U₁)| + |j³(V₂-V₁)|`, `C = D₂ - D₁`. -/
def Jr (y : E n) : ℝ :=
  (∑ i, ∑ k, (‖F.D 1 y i k - F.D 0 y i k‖ +
    ‖fderiv ℝ (fun z => F.D 1 z i k - F.D 0 z i k) y‖)) +
  ∑ l, ∑ k ∈ Finset.range 4,
    (‖iteratedFDeriv ℝ k (fun z => F.U 1 l z - F.U 0 l z) y‖ +
      ‖iteratedFDeriv ℝ k (fun z => F.V 1 l z - F.V 0 l z) y‖)

def Jc (y : E n) : ℂ := (F.Jr y : ℂ)

end CaseI

/-- **E3 (i)** (affine_moment) in (i): `R₁ᵀ1 = 0`, and `R₁ᵀ + S`, `R₂ - T` annihilate
`(1, V₁)`, `(1, U₂)` (TeX 1138–1142, 1186–1194). -/
def MomentsIStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (K : ℕ → ℝ) (Kc : ℝ) (θ₀ : ℝ → ℝ), IsStep θ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ F : CaseI n, F.S.Std K Kc →
      ∀ (N : Set (P n)) (H' : P n → ℂ) (Cc : ℝ) (R₁ R₂c : P n → ℂ), F.S.ExtAt m s N H' →
        F.S.Errors θ₀ m s Cc H' R₁ R₂c → F.S.Inner θ₀ m s H' R₁ R₂c →
        mom1 R₁ (fun _ => 1) =ᵐ[volume.restrict (interior F.S.C.Y)] 0 ∧
        (∀ k, (fun y => mom1 R₁ (F.Vfam k) y + F.Sop (F.Vfam k) y)
          =ᵐ[volume.restrict (interior F.S.C.Y)] 0) ∧
        (∀ k, (fun x => F.S.mom2 θ₀ m s R₂c (F.Ufam k) x - F.T (F.Ufam k) x)
          =ᵐ[volume.restrict F.S.C.Y₀] 0)

/-- Small dilations: all jets of `D_j - I`, `b_j`, `U_j - x`, `V_j - x` tend to zero on the
chart along the sequence. -/
def CaseI.Conv (Fs : ℕ → CaseI n) : Prop :=
  ∀ k : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ x ∈ (Fs j).S.C.Ω,
    (∀ a i i', ‖iteratedFDeriv ℝ k
      (fun z => (Fs j).D a z i i' - if i = i' then (1 : ℂ) else 0) x‖ ≤ ε) ∧
    (∀ a i, ‖iteratedFDeriv ℝ k (fun z => (Fs j).bb a z i) x‖ ≤ ε) ∧
    (∀ a l, ‖iteratedFDeriv ℝ k (fun z => (Fs j).U a l z - ((z l : ℝ) : ℂ)) x‖ ≤ ε) ∧
    (∀ a l, ‖iteratedFDeriv ℝ k (fun z => (Fs j).V a l z - ((z l : ℝ) : ℂ)) x‖ ≤ ε)

/-- The conformal Killing operator `𝒦_g Z = ℒ_Z g - (2/n)(div_g Z) g` in coordinates
(TeX 2298, 2837), for complex vector fields `Z = (Z^k)` and a real metric `g`;
`div_g Z = ∂_k Z^k + ½ Z^k tr(g⁻¹ ∂_k g)`. -/
def confKilling (g : E n → Matrix (Fin n) (Fin n) ℝ) (Z : Fin n → E n → ℂ) (i j : Fin n)
    (x : E n) : ℂ :=
  (∑ k, Z k x * d1 (fun y => ((g y i j : ℝ) : ℂ)) k x) +
    (∑ k, ((g x k j : ℝ) : ℂ) * d1 (Z k) i x) + (∑ k, ((g x i k : ℝ) : ℂ) * d1 (Z k) j x) -
    (2 / n : ℂ) * ((∑ k, d1 (Z k) k x) +
      (1 / 2 : ℂ) * ∑ k, Z k x * ∑ a, ∑ b, (((g x)⁻¹ a b : ℝ) : ℂ) *
        d1 (fun y => ((g y b a : ℝ) : ℂ)) k x) * ((g x i j : ℝ) : ℂ)

/-- **B.2** `lem_cubic` (TeX 2839–2866), the estimate used by E7 (TeX 1420): for `n ≥ 3`,
`|∂³Z| ≤ C(|∂²𝒦_g Z| + |j²Z|)` at each point, with `C` depending only on bounds for `g` up to
order 3 and its ellipticity.  Symbol level: `lem_cubic_core` (proved in `work/`). -/
-- revised (lem-cubic worker counterexample, 2026-12-18): `0 < K 0` added; with `K 0 = 0`,
-- `(K 0)⁻¹ = 0` admits the zero metric and the estimate fails.
def LemCubicStmt (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (K : ℕ → ℝ), 0 < K 0 → ∃ Ccub : ℝ,
    ∀ (g : E n → Matrix (Fin n) (Fin n) ℝ) (Z : Fin n → E n → ℂ) (x : E n),
    (∀ i j, ContDiffAt ℝ 3 (fun y => g y i j) x) → (∀ k, ContDiffAt ℝ 3 (Z k) x) →
    (∀ i j, ∀ q ≤ 3, ‖iteratedFDeriv ℝ q (fun y => g y i j) x‖ ≤ K q) →
    (∀ v : E n, (K 0)⁻¹ * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, g x i j * v i * v j) →
    (∑ k, ‖iteratedFDeriv ℝ 3 (Z k) x‖) ≤
      Ccub * ((∑ i, ∑ j, ‖iteratedFDeriv ℝ 2 (confKilling g Z i j) x‖) +
        ∑ k, ∑ q ∈ Finset.range 3, ‖iteratedFDeriv ℝ q (Z k) x‖)

/-- **E7** the point of contact (TeX 1327–1420): along small dilations, a positive minimal
`s` in (scalechoice) together with the bound of Lemma 4.3 (uniform `Cm'`) is impossible.  The
proof uses `lem_cubic` (above), `CaseI.B_eq`, `UW`, `VW`, `Conv` and the collar geometry; no
Green bound (enodes reading, U4). -/
def ContactStmt (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (K : ℕ → ℝ) (Kc : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, Even m → ∀ Cm' : ℝ,
    ∀ (Fs : ℕ → CaseI n) (sq : ℕ → ℝ), (∀ j, (Fs j).S.Std K Kc) → CaseI.Conv Fs →
    (∀ j, 0 < sq j ∧ sq j ≤ 1 ∧
      (∀ y ∈ (Fs j).S.C.Y, (Fs j).Jr y ≤ (Fs j).S.C.r m (sq j) y ^ (((n : ℝ) + 1) / 2)) ∧
      ∀ s' ∈ Icc (0 : ℝ) 1,
        (∀ y ∈ (Fs j).S.C.Y, (Fs j).Jr y ≤ (Fs j).S.C.r m s' y ^ (((n : ℝ) + 1) / 2)) →
          sq j ≤ s') →
    (∀ j, (Fs j).S.TestBound (Fs j).T (Fs j).Sop m (sq j) 1 0 (Fs j).S.C.Y (Fs j).Jc 0 Cm') →
    False

/-! ## §7b D1b and the dilation: sources of `Setting.Std` -/

/-- **D1b** `collar_std`: `collar_exists` (design/collar, D1) with the four collar facts of
`Collar.StdFacts` added to its conclusion.  They are *not* consequences of the current
conclusion of `collar_exists` (DESIGN.md §0, item 5): `Collar` records `ψ`, `zp` only through
bounds, not as a chart, `zero_mem` gives only `|ψ 0| ≤ 3t₀/2`, and `outer` constrains `W` only on
`Y \ ½Y`.  They hold for the TeX construction (`Y` a box in collar coordinates, `{ψ = 0}` the
supporting surface through `0`, `{ψ < 0} ∩ Y ⊆ W`). -/
def CollarStdStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (I : Interface n) (g₁ g₂ : MetricField n),
    SmoothElliptic I.U g₁ → SmoothElliptic I.U g₂ → (g₁ 0 = 1 ∧ g₂ 0 = 1) →
    (∃ a > (0 : ℝ), ∀ v : E n, fderiv ℝ I.ρ 0 v = a * v ⟨n - 1, by omega⟩) →
    ∃ (ε t₀ R₀ R lam₀ : ℝ) (K : ℕ → ℝ), 0 < lam₀ ∧ ∀ lam ∈ Ioo (0 : ℝ) lam₀,
      ∃ C : Collar n, C.vert = ⟨n - 1, by omega⟩ ∧ C.ε = ε ∧ C.t₀ = t₀ ∧ C.R₀ = R₀ ∧
        C.R = R ∧ C.Bounded K ∧
        (∀ x ∈ C.Ω, lam • x ∈ I.U ∧ C.gm 0 x = g₁ (lam • x) ∧ C.gm 1 x = g₂ (lam • x)) ∧
        C.W = {x | x ∈ C.Ω ∧ lam • x ∈ I.W} ∧ C.StdFacts

/-- `S` is the dilation by `lam` of the root data `I, G, H` (up to constant factors).  `S.G` is
the dilated B1 representative `G'` (pointwise `C¹` off the diagonal, `G' =ᵐ G`), which is what
makes `GreenBd` meaningful; `λ · closure Ω` is a compact subset of `I.U` once
`lam * K 0 < dist(0, ∂I.U)` (by `Bounded`: `Ω ⊆ ball 0 (K 0)`), which Setup may assume by
shrinking `lam` (DESIGN.md §0, item 3). -/
def Setting.DilOf (S : Setting n) (I : Interface n) (G H : P n → ℂ) : Prop :=
  ∃ (lam : ℝ) (cG cH : ℂ) (G' : P n → ℂ), 0 < lam ∧
    (∀ x ∈ S.C.Ω, lam • x ∈ I.U) ∧ S.C.W = {x | x ∈ S.C.Ω ∧ lam • x ∈ I.W} ∧
    G' =ᵐ[volume.restrict ((I.U : Set (E n)) ×ˢ (I.U : Set (E n)))] G ∧
    ContDiffOn ℝ 1 G' (((I.U : Set (E n)) ×ˢ (I.U : Set (E n))) ∩ offDiag) ∧
    (∀ p ∈ (S.C.Ω : Set (E n)) ×ˢ (S.C.Ω : Set (E n)), S.G p = cG * G' (lam • p.1, lam • p.2)) ∧
    ∀ p, S.H p = cH * H (lam • p.1, lam • p.2)

/-! ## §8 T: per-case set-up and the checked skeletons -/

/-- What the T-glue of case (i) supplies at one dilation of a sequence (D1, D1b, dilation, B1,
C8 for the cone `A > 2C_depth/(c₀d_*)`, (Greenbounds), C8 bounds for `Cprep`).  `rest` is for an
*arbitrary* `H'` with `ExtAt`: Setup-I identifies `H'` a.e. with the C8 extension on the cone
part by A2 `productUCP` (the tube is connected and meets the cross); the same holds for `rest`
in cases (ii), (iii). -/
structure CaseIOut (F : CaseI n) (m : ℕ) (K : ℕ → ℝ) (Kc CG CF CJ Cf C₀ Cprep : ℝ) : Prop where
  std : F.S.Std K Kc
  cb2 : F.S.CoeffBound2 Kc
  green : F.S.C.GreenBd CG F.S.G
  cone : ∃ A : ℝ, 2 * F.S.C.Cdepth / (F.S.C.c₀ * F.S.C.dstar m) < A ∧ F.S.ExtendsTo (F.S.cone A)
  jetV : F.S.C.JetFamily 1 Cf F.Vfam
  jetU : F.S.C.JetFamily 1 Cf F.Ufam
  bsize : F.S.BSize CJ F.Jc
  Jcont : ContinuousOn F.Jr F.S.C.Y
  Jone : ∀ y ∈ F.S.C.Y, F.Jr y ≤ rS m 1 (F.S.C.t y) ^ (((n : ℝ) + 1) / 2)
  mb : ∀ s ∈ Ioc (0 : ℝ) 1,
    (∀ y ∈ F.S.C.Y, F.Jr y ≤ F.S.C.r m s y ^ (((n : ℝ) + 1) / 2)) → F.S.C.MetricBound C₀ m s
  rest : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (N : Set (P n)) (H' : P n → ℂ), F.S.ExtAt m s N H' →
    ∃ (L₁n L₂n : Op n) (F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
      (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ),
      F.S.C.NormOp 0 Kc L₁n ∧ F.S.C.NormOp 1 Kc L₂n ∧
        F.S.C.TraceRest m s n CF Cprep L₁n L₂n H' F₀ DH D2H F.Jc

/-- T-glue, case (i). -/
def SetupIStmt (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (I : Interface n)
      (g : Fin 2 → E n → Matrix (Fin n) (Fin n) ℝ) (hg : ∀ j, SmoothElliptic I.U (g j))
      (om : Fin 2 → E n → ℂ) (hω : ∀ j, ContDiffOn ℝ ∞ (om j) I.U)
      (hom1 : ∀ j, ∀ x ∈ I.U, ‖om j x‖ = 1) (hom0 : ∀ j, om j 0 = 1)
      (b : Fin 2 → E n → Fin n → ℂ) (hb : ∀ j i, ContDiffOn ℝ ∞ (fun x => b j x i) I.U)
      (hdivb : ∀ j, ∀ x ∈ I.U, ∑ i, d1 (fun z => b j z i) i x = 0)
      (hW : ∀ x ∈ I.W, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)
      (Uf Vf : Fin 2 → Fin n → E n → ℂ)
      (hUs : ∀ j l, ContDiffOn ℝ ∞ (Uf j l) I.U) (hVs : ∀ j l, ContDiffOn ℝ ∞ (Vf j l) I.U)
      (hUeq : ∀ j l, ∀ x ∈ I.U, (balancedOp (Dbal (om j) (g j)) (b j)).app (Uf j l) x = 0)
      (hVeq : ∀ j l, ∀ x ∈ I.U, (balancedOp (Dbal (om j) (g j)) (b j)).appT (Vf j l) x = 0)
      (hUW : ∀ l, ∀ x ∈ I.W, Uf 0 l x = Uf 1 l x) (hVW : ∀ l, ∀ x ∈ I.W, Vf 0 l x = Vf 1 l x)
      (hRe : ∀ j l, ∀ x ∈ I.U, (Uf j l x).re = x l)
      (hU0 : ∀ j l, Uf j l 0 = 0 ∧ ∀ k, d1 (Uf j l) k 0 = if l = k then 1 else 0)
      (hV0 : ∀ j l, Vf j l 0 = 0 ∧ ∀ k, d1 (Vf j l) k 0 = if l = k then 1 else 0)
      (G H : P n → ℂ) (hG : GreenKernel (balancedOp (Dbal (om 0) (g 0)) (b 0)) I.U G)
      (hH : WeakMixed (balancedOp (Dbal (om 0) (g 0)) (b 0)) (balancedOp (Dbal (om 1) (g 1)) (b 1))
        (fun φ => (balancedOp (Dbal (om 1) (g 1)) (b 1)).app φ -
          (balancedOp (Dbal (om 0) (g 0)) (b 0)).app φ) I.X G H)
      (hvan : I.Vanishes H)
      (hbound : ∃ C : ℝ, ∃ V ∈ 𝓝 (0 : E n),
        ∀ᵐ p ∂(volume.restrict (I.X ∩ V ×ˢ V)), ‖H p‖ ≤ C * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n)),
    ∃ (K : ℕ → ℝ) (Kc CG CF CJ Cf C₀ : ℝ), ∀ m : ℕ, ∃ (Fs : ℕ → CaseI n) (Cprep : ℝ),
      (∀ j, CaseIOut (Fs j) m K Kc CG CF CJ Cf C₀ Cprep) ∧ (∀ j, (Fs j).S.DilOf I G H) ∧
      CaseI.Conv Fs ∧
      ((∃ j, ∀ y ∈ (Fs j).S.C.Y, (Fs j).Jr y ≤ rS m 0 ((Fs j).S.C.t y) ^ (((n : ℝ) + 1) / 2)) →
        ∃ V ∈ 𝓝 (0 : E n), ∀ x ∈ V, Dbal (om 0) (g 0) x = Dbal (om 1) (g 1) x ∧ b 0 x = b 1 x)

/-- What the T-glue of case (ii) supplies at the dilation chosen after `m`. -/
structure CaseIIOut (S : Setting n) (m : ℕ) (K : ℕ → ℝ) (Kc CG CF Cf CJ : ℝ)
    (Cd : E n → Matrix (Fin n) (Fin n) ℂ) : Prop where
  std : S.Std K Kc
  cb2 : S.CoeffBound2 Kc
  green : S.C.GreenBd CG S.G
  geq : ∀ x ∈ S.C.Ω, S.C.gm 1 x = S.C.gm 0 x
  cone : ∃ A : ℝ, 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A ∧ S.ExtendsTo (S.cone A)
  bdef : ∀ φ y, S.B φ y = -(∑ i, ∑ k, Cd y i k * d2 φ i k y)
  l2 : ∀ i k, L2Loc (S.C.Ω : Set (E n)) (fun x => Cd x i k)
  zeroW : ∀ i k, (fun x => Cd x i k) =ᵐ[volume.restrict S.C.W] 0
  symm : ∀ᵐ x ∂(volume.restrict (S.C.Ω : Set (E n))), (Cd x).transpose = Cd x
  aff : S.AffineSol
  jet : S.C.JetFamily 1 Cf affFam
  bsize : S.BSize CJ (Jsum Cd)
  rest : ∀ (N : Set (P n)) (H' : P n → ℂ), S.UnionExt m N H' →
    ∃ (L₁n L₂n : Op n) (F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
      (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (Cprep : ℝ),
      S.C.NormOp 0 Kc L₁n ∧ S.C.NormOp 1 Kc L₂n ∧
        ∀ s ∈ Ioc (0 : ℝ) 1, S.C.TraceRest m s n CF Cprep L₁n L₂n H' F₀ DH D2H (Jsum Cd)

/-- T-glue, case (ii). -/
def SetupIIStmt (n : ℕ) : Prop :=
  ∀ (hn : 3 ≤ n) (I : Interface n)
      (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : SmoothElliptic I.U g)
      (hharm : ∀ k, ∀ x ∈ I.U, ∑ i, d1 (fun z => Dg g z i k) i x = 0)
      (C : E n → Matrix (Fin n) (Fin n) ℂ)
      (hCs : ∀ᵐ x ∂(volume.restrict (I.U : Set (E n))), (C x).transpose = C x)
      (hC2 : ∀ i k, L2Loc (I.U : Set (E n)) (fun x => C x i k))
      (hCW : ∀ i k, (fun x => C x i k) =ᵐ[volume.restrict I.W] 0)
      (hdiv : ∀ k, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I.U →
        ∑ i, ∫ x, C x i k * d1 φ i x = 0)
      (G H : P n → ℂ) (hG : GreenKernel (divOp g) I.U G)
      (hH : WeakMixed (divOp g) (divOp g) (fun φ y => -(∑ i, ∑ k, C y i k * d2 φ i k y)) I.X G H)
      (hvan : I.Vanishes H),
    ∃ (K : ℕ → ℝ) (Kc CG CF Cf CJ : ℝ), ∀ m : ℕ, ∃ (S : Setting n)
      (Cd : E n → Matrix (Fin n) (Fin n) ℂ), CaseIIOut S m K Kc CG CF Cf CJ Cd ∧ S.DilOf I G H ∧
      ((∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => Cd x i k) =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => C x i k) =ᵐ[volume.restrict V] 0)

/-- What the T-glue of case (iii) supplies at the dilation chosen after `m`. -/
structure CaseIIIOut (S : Setting n) (m : ℕ) (K : ℕ → ℝ) (Kc CG CF Cf CJ Cv : ℝ)
    (gd : E n → Matrix (Fin n) (Fin n) ℝ) (A₀ A₁ : E n → Fin n → ℂ)
    (q₀ q₁ fd v u : E n → ℂ) : Prop where
  std : S.Std K Kc
  cb2 : S.CoeffBound2 Kc
  green : S.C.GreenBd CG S.G
  geq : ∀ x ∈ S.C.Ω, S.C.gm 1 x = S.C.gm 0 x
  cone : ∃ A : ℝ, 2 * S.C.Cdepth / (S.C.c₀ * S.C.dstar m) < A ∧ S.ExtendsTo (S.cone A)
  gdell : SmoothElliptic S.C.Ω gd
  A₀s : ∀ i, ContDiffOn ℝ ∞ (fun x => A₀ x i) S.C.Ω
  A₁s : ∀ i, ContDiffOn ℝ ∞ (fun x => A₁ x i) S.C.Ω
  q₀b : LInfLoc (S.C.Ω : Set (E n)) q₀
  q₁b : LInfLoc (S.C.Ω : Set (E n)) q₁
  L₁ : S.L₁ = magOp gd A₀ q₀
  L₂ : S.L₂ = magOp gd A₁ q₁
  bdef : ∀ φ y, S.B φ y = (Jg gd y : ℂ) * fd y * φ y
  fl2 : L2Loc (S.C.Ω : Set (E n)) fd
  fW : fd =ᵐ[volume.restrict S.C.W] 0
  vbd : S.C.VBd Cv v
  ubd : S.C.VBd Cv u
  solv : S.SolT v
  solu : S.Sol u
  jetv : S.C.JetFamily 0 Cf (fun _ : Fin 1 => v)
  jetu : S.C.JetFamily 0 Cf (fun _ : Fin 1 => u)
  bsize : S.BSize CJ fd
  rest : ∀ (N : Set (P n)) (H' : P n → ℂ), S.UnionExt m N H' →
    ∃ (L₁n L₂n : Op n) (F₀ : P n → ℂ) (DH : P n → P n →L[ℝ] ℂ)
      (D2H : P n → P n →L[ℝ] P n →L[ℝ] ℂ) (Cprep : ℝ),
      S.C.NormOp 0 Kc L₁n ∧ S.C.NormOp 1 Kc L₂n ∧
        ∀ s ∈ Ioc (0 : ℝ) 1, S.C.TraceRest m s (n - 2 * alphaN n) CF Cprep L₁n L₂n H' F₀ DH D2H fd

/-- T-glue, case (iii).  `CG`, `CF` are chosen after `m` (for `n = 2` the dilated Green kernel
carries `log(1/λ)` and the dilation is chosen after `m`; TeX 776–778, 1712–1720). -/
def SetupIIIStmt (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) (I : Interface n)
      (g : E n → Matrix (Fin n) (Fin n) ℝ) (hg : SmoothElliptic I.U g)
      (A : Fin 2 → E n → Fin n → ℂ) (hA : ∀ j i, ContDiffOn ℝ ∞ (fun x => A j x i) I.U)
      (q : Fin 2 → E n → ℂ) (hq : ∀ j, LInfLoc (I.U : Set (E n)) (q j))
      (f : E n → ℂ) (hf : L2Loc (I.U : Set (E n)) f) (hfW : f =ᵐ[volume.restrict I.W] 0)
      (G H : P n → ℂ) (hG : GreenKernel (magOp g (A 0) (q 0)) I.U G)
      (hH : WeakMixed (magOp g (A 0) (q 0)) (magOp g (A 1) (q 1))
        (fun φ y => (Jg g y : ℂ) * f y * φ y) I.X G H)
      (hvan : I.Vanishes H),
    ∃ (K : ℕ → ℝ) (Kc Cf CJ Cv : ℝ), 0 < Cv ∧ ∀ m : ℕ, ∃ (CG CF : ℝ) (S : Setting n)
      (gd : E n → Matrix (Fin n) (Fin n) ℝ) (A₀ A₁ : E n → Fin n → ℂ) (q₀ q₁ fd v u : E n → ℂ),
      CaseIIIOut S m K Kc CG CF Cf CJ Cv gd A₀ A₁ q₀ q₁ fd v u ∧ S.DilOf I G H ∧
      ((∃ V ∈ 𝓝 (0 : E n), fd =ᵐ[volume.restrict V] 0) →
        ∃ V ∈ 𝓝 (0 : E n), f =ᵐ[volume.restrict V] 0)

end LocalCalderon.Thm21.Geom
