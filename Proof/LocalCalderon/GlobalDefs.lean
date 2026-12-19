module

public import Proof.LocalCalderon.Thm21Defs
public import Proof.LocalCalderon.DirichletMain
public import Proof.LocalCalderon.GaugeInclusion
public import Proof.LocalCalderon.Tensor
public import Proof.LocalCalderon.GreenB0
public import Proof.LocalCalderon.GreenBdBounds
public import Proof.LocalCalderon.ProductUCP
public import Proof.LocalCalderon.WeakGreen
public import Proof.LocalCalderon.H10Density
import Mathlib

/-! # The global layer (§7–§9) of the Dec 17 2026 TeX: vocabulary and node statements

Adapted from `Global.design.lean` (global design study, writer `global-callers`).
Every node of the design is a `def <Node>Stmt : Prop` here (the statement of the former
`theorem <Node>`); the three assemblies are in `GlobalAssembly.lean`.

Roots (contract `translation/Reference.lean`):
* Theorem 1.5 `productDensity` (§9, TeX 2314–2385), nodes `G*`, `C*`, `E*`;
* Theorem 1.3 `metricKernel` (§8, TeX 2151–2290), nodes `G*`, `C*`, `T*`;
* Theorem 1.1 `nonlinear`, direction `⇒` (§7, TeX 1729–2115), nodes `G*`, `C*`, `N*`.
The converse of 1.1 is `dataInclusion_of_gauges'` (proved, `GaugeInclusion.lean`).

Conventions.
* The enlarged manifold of §7 (`N_j`, TeX 1892) is realized on the *same* type: a smooth
  self-embedding `c.emb : M → M` pushes `M` off the boundary over a subpatch `Γ₀ ⊆ Γ`; the
  complement of its image in the interior is the cap `c.E` (structure `Cap`).
* Kernels on `M` are relative to metric volume and act in the second variable. In a
  coordinate patch the operator of Theorem 2.1 is `magOp = J · P` (`patchOp`); its `dx`
  kernel is the `dV_g` kernel read in coordinates (`patchKernel`), see `IsGreen.patch`.
* Real functions in §8 are paired bilinearly (`Tensor.lean`); complex data use the
  unconjugated `greenPair` (`Magnetic.lean`), so the transpose of `P_{g,A,q}` is
  `P_{g,-A,q}`.
* Each `…Stmt n M` takes the manifold type(s) explicitly (`n M`, resp. `n M N`).
-/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Manifold Topology ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace (𝓡∂ n)
local notation "Cc" => 𝓘(ℝ, ℂ)
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Ie" => 𝓘(ℝ, E n)

/-! ## G0. Global vocabulary -/

/-- Pullback of the metric along a coordinate map `φ : E n → M`. -/
def pullMetric (g : Metric n M) (φ : E n → M) (y : E n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => g.inner (φ y) (mfderiv Ie J φ y (axis i)) (mfderiv Ie J φ y (axis k))

/-- Pullback of a complex `1`-form along a coordinate map. -/
def pullForm (A : Form n M) (φ : E n → M) (y : E n) (i : Fin n) : ℂ :=
  A (φ y) (mfderiv Ie J φ y (axis i))

/-- A coordinate patch about an interior point: `φ` maps the open set `U ∋ 0`
diffeomorphically onto an open subset of the interior of `M`. Patches are not required
to be preferred charts: §7 uses coordinates built from ratios of solutions. -/
structure CoordPatch (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] where
  U : Opens (E n)
  zero_mem : (0 : E n) ∈ U
  φ : E n → M
  ψ : M → E n
  smooth : ContMDiffOn 𝓘(ℝ, E n) (𝓡∂ n) ∞ φ U
  inv_smooth : ContMDiffOn (𝓡∂ n) 𝓘(ℝ, E n) ∞ ψ (φ '' U)
  left_inv : ∀ y ∈ (U : Set (E n)), ψ (φ y) = y
  isOpen_image : IsOpen (φ '' U)
  image_interior : φ '' U ⊆ (𝓡∂ n).interior M

/-- `J · P_{g,A,q}` read in a coordinate patch (operator of Theorem 2.1 (iii)). -/
def patchOp (c : CoordPatch n M) (g : Metric n M) (A : Form n M) (q : M → ℂ) : Thm21.Op n :=
  Thm21.magOp (pullMetric g c.φ) (pullForm A c.φ) (q ∘ c.φ)

/-- A function on `M × M` read in a coordinate patch in both variables. -/
def patchKernel (c : CoordPatch n M) (K : M × M → ℂ) : Thm21.P n → ℂ :=
  fun z => K (c.φ z.1, c.φ z.2)

/-- `H¹` data on a (relatively) open set `Ω ⊆ M`, read in every preferred chart. -/
def H1On (Ω : Set M) (u : M → ℂ) (Du : Form n M) : Prop :=
  ∀ p : M,
    let e := extChartAt J p
    let V := e.target ∩ e.symm ⁻¹' Ω
    LocalL2 V (u ∘ e.symm) ∧
      ∀ i, WeakPartial V i (u ∘ e.symm) (fun y => Du (e.symm y) (frame p y i))

/-- `P_{g,A,q} u = F` weakly in `Ω`, tested against smooth functions supported in the
interior part of `Ω`. -/
def WeakEqOn (g : Metric n M) (μ : Measure M) (A : Form n M) (q : M → ℂ) (Ω : Set M)
    (u : M → ℂ) (Du : Form n M) (F : M → ℂ) : Prop :=
  H1On Ω u Du ∧ ∀ v : M → ℂ, ContMDiff J Cc ∞ v → tsupport v ⊆ Ω ∩ (J).interior M →
    greenPair g μ A q u Du v = ∫ x, F x * v x ∂μ

/-- Injectivity of the Dirichlet realization (by index zero, invertibility). -/
def DirichletInjective (g : Metric n M) (μ : Measure M) (A : Form n M) (q : M → ℂ) : Prop :=
  ∀ u Du, WeakDirichlet g μ A q u Du 0 → u =ᵐ[μ] 0

/-- `G` is the kernel (relative to `μ`, acting in the second variable) of the Dirichlet
inverse of `P_{g,A,q}`; `G(x,y)` read as a function of `(y,x)` is the kernel of the
inverse for `-A`. In every coordinate patch it is a local Green kernel of `J · P` in the
sense of Theorem 2.1. -/
structure IsGreen (g : Metric n M) (μ : Measure M) (A : Form n M) (q : M → ℂ)
    (G : M × M → ℂ) : Prop where
  forward : ∀ F : M → ℂ, MemLp F 2 μ → ∀ u Du, WeakDirichlet g μ A q u Du F →
    u =ᵐ[μ] fun x => ∫ y, G (x, y) * F y ∂μ
  transpose : ∀ F : M → ℂ, MemLp F 2 μ → ∀ v Dv, WeakDirichlet g μ (-A) q v Dv F →
    v =ᵐ[μ] fun y => ∫ x, G (x, y) * F x ∂μ
  separated : ∀ K₁ K₂ : Set M, IsCompact K₁ → IsCompact K₂ → Disjoint K₁ K₂ →
    MemLp G 2 ((μ.restrict K₁).prod (μ.restrict K₂))
  patch : ∀ c : CoordPatch n M, Thm21.GreenKernel (patchOp c g A q) c.U (patchKernel c G)

/-- Essential support of `f`. -/
def essSupp (μ : Measure M) (f : M → ℂ) : Set M :=
  {x | ∀ V ∈ 𝓝 x, ¬ f =ᵐ[μ.restrict V] 0}

/-! ## G. Shared analytic nodes -/

variable (n M) in
/-- G1. Patch read-out of a metric is smooth and positive definite. -/
def pullMetric_smoothEllipticStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (g : Metric n M) (c : CoordPatch n M),
    SmoothElliptic (c.U : Set (E n)) (pullMetric g c.φ)

variable (n M) in
/-- G1'. Patch read-outs of the coefficients have the regularity Theorem 2.1 asks for. -/
def patch_regularityStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) {A : Form n M} (hA : SmoothForm A) {q f : M → ℂ}
    (hq : MemLp q ⊤ μ) (hf : MemLp f 2 μ),
    (∀ i, ContDiffOn ℝ ∞ (fun y => pullForm A c.φ y i) c.U) ∧
      LInfLoc (c.U : Set (E n)) (q ∘ c.φ) ∧ L2Loc (c.U : Set (E n)) (f ∘ c.φ)

variable (n M) in
/-- G2. Metric volume in a coordinate patch. -/
def integral_patchStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) (F : M → ℂ),
    ∫ x in c.φ '' c.U, F x ∂μ =
      ∫ y in (c.U : Set (E n)), (Thm21.Jg (pullMetric g c.φ) y : ℂ) * F (c.φ y)

variable (n M) in
/-- G2'. Null sets in a coordinate patch. -/
def ae_patchStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    (c : CoordPatch n M) (P : M → Prop),
    (∀ᵐ x ∂μ.restrict (c.φ '' c.U), P x) ↔
      ∀ᵐ y ∂(volume.restrict (c.U : Set (E n))), P (c.φ y)

variable (n M) in
/-- G2a (new). Every metric on `M` has a metric volume measure (Riemannian volume). -/
def exists_metricVolumeStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
    ∀ g : Metric n M, ∃ μ : Measure M, MetricVolume g μ

variable (n M) in
/-- G2b (new). The boundary is `μ`-null for the metric volume. -/
def boundary_nullStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
    ∀ {g : Metric n M} {μ : Measure M}, MetricVolume g μ → μ ((J).boundary M) = 0

variable (n M) in
/-- G10a (new). The Dirichlet Laplacian `P_{g,0,0}` is injective (energy identity and
Poincaré inequality). Needs `∂M ≠ ∅` (global-statements reading, finding 2). -/
def dirichletInjective_laplaceStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
    ∀ {g : Metric n M} {μ : Measure M}, MetricVolume g μ → ((J).boundary M).Nonempty →
      DirichletInjective g μ 0 0

variable (n M) in
/-- G3. A weak equation on `M` is a very weak equation for `J · P` in every patch. -/
def veryWeakSol_patchStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) {Ω : Set M}
    {u : M → ℂ} {Du : Form n M} {F : M → ℂ} (h : WeakEqOn g μ A q Ω u Du F)
    (c : CoordPatch n M) (hc : c.φ '' c.U ⊆ Ω),
    Thm21.VeryWeakSol (patchOp c g A q) c.U (u ∘ c.φ)
      (fun y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * F (c.φ y))

variable (n M) in
/-- G4. The interior of a connected manifold with boundary is connected. -/
def isConnected_interiorStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
    IsConnected ((J).interior M)

variable (n M) in
/-- G5. Weak unique continuation on connected open subsets of the interior. -/
def ucp_interiorStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {Ω : Set M} (hΩ : IsOpen Ω) (hc : IsConnected Ω) (hΩi : Ω ⊆ (J).interior M)
    {u : M → ℂ} {Du : Form n M} (h : WeakEqOn g μ A q Ω u Du 0)
    {V : Set M} (hV : IsOpen V) (hne : V.Nonempty) (hVΩ : V ⊆ Ω)
    (h0 : u =ᵐ[μ.restrict V] 0),
    u =ᵐ[μ.restrict Ω] 0

variable (n M) in
/-- G6 (cited: `H²` regularity up to the boundary). Weak Dirichlet solutions with `L²`
source are `H²` up to the boundary, with zero trace. -/
def h2Trace_of_weakDirichletStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {u : M → ℂ} {Du : Form n M} {F : M → ℂ} (hF : MemLp F 2 μ)
    (h : WeakDirichlet g μ A q u Du F),
    H2Trace u Du 0

variable (n M) in
/-- G7 (cited: `H^k` regularity up to the boundary for every `k`). Smooth data give smooth
solutions. -/
def smooth_of_weakDirichletStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    {u : M → ℂ} {Du : Form n M} {F : M → ℂ} (hF : ContMDiff J Cc ∞ F)
    (h : WeakDirichlet g μ A q u Du F),
    ∃ w : M → ℂ, ContMDiff J Cc ∞ w ∧ EqOn w 0 ((J).boundary M) ∧ u =ᵐ[μ] w ∧
      ∀ᵐ x ∂μ, Du x = dform (n := n) w x

variable (n M) in
/-- G8a (cited: `W^{2,p}` regularity and Sobolev iteration). Dirichlet solutions with
bounded source are bounded. -/
def memLp_top_of_weakDirichletStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {u : M → ℂ} {Du : Form n M} {F : M → ℂ} (hF : MemLp F ⊤ μ)
    (h : WeakDirichlet g μ A q u Du F),
    MemLp u ⊤ μ

variable (n M) in
/-- G8b (cited, same route). Solutions with smooth trace are bounded. -/
def memLp_top_of_solutionStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ) {Γ : Set M}
    {u : M → ℂ} {Du : Form n M} {h : M → ℂ} (hs : SolutionWithTrace g μ Γ A q u Du h),
    MemLp u ⊤ μ

variable (n M) in
/-- G9 (cited: Seeley extension). `H²` data on a relatively open part of the closed
half-space extend to `H²_loc` data on an open set of `E n`. -/
def halfSpace_h2_extendStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (V : Opens (E n)) (u : E n → ℂ) (d : Fin n → E n → ℂ)
    (dd : Fin n → Fin n → E n → ℂ)
    (hu : LocalL2 ((V : Set (E n)) ∩ range J) u)
    (hd : ∀ i, WeakPartial ((V : Set (E n)) ∩ range J) i u (d i))
    (hdd : ∀ i j, WeakPartial ((V : Set (E n)) ∩ range J) j (d i) (dd i j)),
    ∃ (w : E n → ℂ) (Dw : E n → E n →L[ℝ] ℂ) (D2w : E n → E n →L[ℝ] E n →L[ℝ] ℂ),
      H2Loc V w Dw D2w ∧ w =ᵐ[volume.restrict ((V : Set (E n)) ∩ range J)] u

variable (n M) in
/-- G10. Dirichlet solvability under injectivity (index zero), including the transpose. -/
def dirichlet_solvableStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    (hinj : DirichletInjective g μ A q),
    DirichletInjective g μ (-A) q ∧
      (∀ F : M → ℂ, MemLp F 2 μ → ∃ u Du, WeakDirichlet g μ A q u Du F) ∧
      ∀ F : M → ℂ, MemLp F 2 μ → ∃ v Dv, WeakDirichlet g μ (-A) q v Dv F

variable (n M) in
/-- G11. The global Green kernel exists and is a local Green kernel in every patch. -/
def exists_isGreenStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : MemLp q ⊤ μ) (hinj : DirichletInjective g μ A q),
    ∃ G : M × M → ℂ, IsGreen g μ A q G

/-! ## C. The cap (TeX 1892–1930) -/

variable (n) in
/-- The enlarged manifold of §7 on the same type. `emb` pushes `M` into itself, fixing the
boundary outside the compact `Γ₀ ⊆ Γ`. The cap `E` is the part of the interior not
covered by the image; it is attached along the open subpatch `Γstar`. -/
structure Cap (Γ : Set M) where
  emb : M → M
  inv : M → M
  smooth : ContMDiff J J ∞ emb
  left_inv : Function.LeftInverse inv emb
  inv_smooth : ContMDiffOn J J ∞ inv (range emb)
  E : Set M
  isOpen_E : IsOpen E
  isConnected_E : IsConnected E
  E_interior : E ⊆ (J).interior M
  range_interior : emb '' (J).interior M = (J).interior M \ closure E
  boundary_image : emb '' (J).boundary M ⊆ (J).boundary M ∪ frontier E
  Γ₀ : Set M
  isCompact_Γ₀ : IsCompact Γ₀
  Γ₀_sub : Γ₀ ⊆ Γ
  Γstar : Set M
  patch_Γstar : Patch n Γstar
  Γstar_sub : Γstar ⊆ Γ₀
  /-- Strengthened from `x ∉ Γ₀` per global-statements reading, finding 5 (needed by T13). -/
  fixed : ∀ x ∈ (J).boundary M, x ∉ Γstar → emb x = x
  seam : emb '' Γstar ⊆ (J).interior M ∩ frontier E

/-- `g̃` extends the push-forward of `g` by `emb`. -/
def CapMetric {Γ : Set M} (c : Cap n Γ) (g g' : Metric n M) : Prop :=
  ∀ x (v w : T x),
    g'.inner (c.emb x) (mfderiv J J c.emb x v) (mfderiv J J c.emb x w) = g.inner x v w

/-- `Ã` extends the push-forward of `A` by `emb`. -/
def CapForm {Γ : Set M} (c : Cap n Γ) (A A' : Form n M) : Prop :=
  ∀ x (v : T x), A' (c.emb x) (mfderiv J J c.emb x v) = A x v

/-- Push-forward of a function, extended by zero to the cap. -/
def capExt {Γ : Set M} (c : Cap n Γ) (q : M → ℂ) : M → ℂ :=
  Function.extend c.emb q 0

variable (n M) in
/-- C0. The image of `emb` misses the cap. -/
def Cap.disjoint_rangeStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ),
    Disjoint (range c.emb) c.E

variable (n M) in
/-- C1 (cited: OAI Prop. 2.2; port of `CalderonPatch.exists_capShift`). -/
def exists_capStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (hΓ : Patch n Γ),
    Nonempty (Cap n Γ)

variable (n M) in
/-- C2 (Seeley extension across the seam, then a convex blend). -/
def exists_capMetricStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ) (g : Metric n M),
    ∃ g' : Metric n M, CapMetric c g g'

variable (n M) in
/-- C3. Smooth extension of forms. -/
def exists_capFormStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ) {A : Form n M} (hA : SmoothForm A),
    ∃ A' : Form n M, SmoothForm A' ∧ CapForm c A A'

variable (n M) in
/-- C4. Metric volume of the enlarged manifold restricts to that of `M`. (Second conjunct
`μ' (range emb ∪ E)ᶜ = 0` dropped: false for general caps, unused; reading finding 4.) -/
def capVolumeStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ) {g g' : Metric n M} {μ μ' : Measure M}
    (hμ : MetricVolume g μ) (hμ' : MetricVolume g' μ') (hg : CapMetric c g g'),
    μ'.restrict (range c.emb) = μ.map c.emb

variable (n M) in
/-- C5. Extension by zero preserves `Lᵖ`. -/
def memLp_capExtStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ) {g g' : Metric n M} {μ μ' : Measure M}
    (hμ : MetricVolume g μ) (hμ' : MetricVolume g' μ') (hg : CapMetric c g g')
    {p : ℝ≥0∞} {q : M → ℂ} (hq : MemLp q p μ),
    MemLp (capExt c q) p μ'

/-- `H²` solution of `P u = 0` on `M` whose trace vanishes on `∂M \ Γ₀` (no smoothness of
the trace). The trace condition uses the `ByParts` device of `WeakGauge`. -/
def H2Sol (g : Metric n M) (μ : Measure M) (A : Form n M) (q : M → ℂ) (Γ₀ : Set M)
    (u : M → ℂ) (Du : Form n M) : Prop :=
  (∀ p : M,
    let e := extChartAt J p
    let d := fun i y => Du (e.symm y) (frame p y i)
    LocalL2 e.target (u ∘ e.symm) ∧
    (∀ i, WeakPartial e.target i (u ∘ e.symm) (d i) ∧
      ∀ j, ∃ w, WeakPartial e.target j (d i) w) ∧
    ByParts (interior e.target ∪ (e.target ∩ e.symm ⁻¹' ((J).boundary M \ Γ₀))) 0
      (u ∘ e.symm) (d 0)) ∧
  ∀ v : M → ℂ, ContMDiff J Cc ∞ v → EqOn v 0 ((J).boundary M) →
    greenPair g μ A q u Du v = 0

variable (n M) in
/-- C6. Enlarged solutions with sources in the cap restrict to `H²` solutions on `M` with
traces supported in `Γ₀`. -/
def capRestrictStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ) {g g' : Metric n M} {μ μ' : Measure M}
    (hμ : MetricVolume g μ) (hμ' : MetricVolume g' μ') (hg : CapMetric c g g')
    {A A' : Form n M} (hA : SmoothForm A) (hA' : SmoothForm A') (hcA : CapForm c A A')
    {q q' : M → ℂ} (hq : MemLp q ⊤ μ) (hq' : MemLp q' ⊤ μ') (hqq : ∀ x, q' (c.emb x) = q x)
    {U : M → ℂ} {DU : Form n M} {F : M → ℂ} (hF : MemLp F 2 μ')
    (hFE : ∀ x, x ∉ c.E → F x = 0) (hU : WeakDirichlet g' μ' A' q' U DU F),
    ∃ Du : Form n M, H2Sol g μ A q c.Γ₀ (U ∘ c.emb) Du

/-! ## E. Theorem 1.5 (`productDensity`, §9, TeX 2314–2385) -/

variable (n M) in
/-- E1 (TeX 1897–1922). A common real potential in the cap makes both enlarged Dirichlet
problems injective (hence invertible, with their transposes). -/
def exists_capPotentialStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A₁ A₂ : Form n M} (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    {q₁ q₂ : M → ℂ} (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    {S : Set M} (hS : IsOpen S) (hne : S.Nonempty) (hSi : S ⊆ (J).interior M),
    ∃ η : M → ℝ, ContMDiff J Rr ∞ η ∧ tsupport η ⊆ S ∧
      DirichletInjective g μ A₁ (fun x => q₁ x + η x) ∧
      DirichletInjective g μ A₂ (fun x => q₂ x + η x)

variable (n M) in
/-- E2 (TeX 2328–2341). Approximation of `H²` solutions with traces supported in a compact
`Γ₀ ⊆ Γ` by solutions with smooth traces, keeping any null component. No invertibility. -/
def admissibleApproxStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {Γ : Set M} (hΓ : Patch n Γ) {Γ₀ : Set M} (hΓ₀ : IsCompact Γ₀) (hsub : Γ₀ ⊆ Γ)
    {u : M → ℂ} {Du : Form n M} (hu : H2Sol g μ A q Γ₀ u Du),
    ∃ (w : ℕ → M → ℂ) (Dw : ℕ → Form n M) (h : ℕ → M → ℂ),
      (∀ k, SolutionWithTrace g μ Γ A q (w k) (Dw k) (h k)) ∧
        Tendsto (fun k => eLpNorm (w k - u) 2 μ) atTop (𝓝 0)

variable (n M) in
/-- E3 (cap_pair, TeX 2322–2346). -/
def capPairStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 2 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M}
    (hμ : MetricVolume g μ) (hμ' : MetricVolume g' μ') (hg : CapMetric c g g')
    {A₁ A₂ A₁' A₂' : Form n M} (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    (h₁' : SmoothForm A₁') (h₂' : SmoothForm A₂') (hc₁ : CapForm c A₁ A₁')
    (hc₂ : CapForm c A₂ A₂') {q₁ q₂ : M → ℂ} (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    {f : M → ℂ} (hf : MemLp f 2 μ) (hP : ProductAnnihilator g μ Γ A₁ A₂ q₁ q₂ f)
    {η : M → ℝ} (hη : ContMDiff J Rr ∞ η) (hηE : tsupport η ⊆ c.E)
    {α ζ : M → ℂ} (hα : ContMDiff J Cc ∞ α) (hαE : tsupport α ⊆ c.E)
    (hζ : ContMDiff J Cc ∞ ζ) (hζE : tsupport ζ ⊆ c.E)
    {u v : M → ℂ} {Du Dv : Form n M}
    (hu : WeakDirichlet g' μ' (-A₁') (fun x => capExt c q₁ x + η x) u Du α)
    (hv : WeakDirichlet g' μ' A₂' (fun x => capExt c q₂ x + η x) v Dv ζ),
    ∫ x, capExt c f x * u x * v x ∂μ' = 0

variable (n M) in
/-- E4 (TeX 2348–2368). The kernel `K₀ = G₂ᵀ(f G₁(x,·))` for `x` off the essential support
of `f`: square integrable, the pairing identity, the mixed equation in every patch
(`H_eq` with `B = J f`), and the joint homogeneous equation on products inside `O`. -/
def K0_existsStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A₁ A₂ : Form n M} (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    {q₁ q₂ : M → ℂ} (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    (hi₁ : DirichletInjective g μ A₁ q₁) (hi₂ : DirichletInjective g μ A₂ q₂)
    {G₁ : M × M → ℂ} (hG₁ : IsGreen g μ A₁ q₁ G₁) {f : M → ℂ} (hf : MemLp f 2 μ)
    {O : Set M} (hO : IsOpen O) (hOi : O ⊆ (J).interior M) (hfO : f =ᵐ[μ.restrict O] 0),
    ∃ K₀ : M × M → ℂ,
      (∀ K ⊆ O, IsCompact K → MemLp K₀ 2 ((μ.restrict K).prod μ)) ∧
      (∀ α ζ : M → ℂ, MemLp α 2 μ → (∃ K ⊆ O, IsCompact K ∧ ∀ x ∉ K, α x = 0) →
        MemLp ζ 2 μ → ∀ u Du v Dv, WeakDirichlet g μ (-A₁) q₁ u Du α →
          WeakDirichlet g μ A₂ q₂ v Dv ζ →
            ∫ z, K₀ z * (α z.1 * ζ z.2) ∂(μ.prod μ) = ∫ x, f x * u x * v x ∂μ) ∧
      (∀ c : CoordPatch n M,
        Thm21.WeakMixed (patchOp c g A₁ q₁) (patchOp c g A₂ q₂)
          (fun φ y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y) * φ y)
          ((((c.U : Set (E n)) ∩ c.φ ⁻¹' O) ×ˢ (c.U : Set (E n))) ∩ Thm21.offDiag)
          (patchKernel c G₁) (patchKernel c K₀)) ∧
      (∀ c₁ c₂ : CoordPatch n M, c₁.φ '' c₁.U ⊆ O → c₂.φ '' c₂.U ⊆ O →
        Thm21.WeakJoint (patchOp c₁ g A₁ q₁).appT (patchOp c₂ g A₂ q₂).app
          ((c₁.U : Set (E n)) ×ˢ (c₂.U : Set (E n))) (fun z => K₀ (c₁.φ z.1, c₂.φ z.2)))

variable (n M) in
/-- E5 (TeX 2369–2371). `K₀` vanishes on `O²`, including the diagonal, by `productUCP`
in patches and connectedness of `O × O`. -/
def K0_vanishStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A₁ A₂ : Form n M} (h₁ : SmoothForm A₁) (h₂ : SmoothForm A₂)
    {q₁ q₂ : M → ℂ} (hq₁ : MemLp q₁ ⊤ μ) (hq₂ : MemLp q₂ ⊤ μ)
    {O S : Set M} (hO : IsOpen O) (hOc : IsConnected O) (hOi : O ⊆ (J).interior M)
    (hS : IsOpen S) (hne : S.Nonempty) (hSO : S ⊆ O) {K₀ : M × M → ℂ}
    (hL2 : ∀ K ⊆ O, IsCompact K → MemLp K₀ 2 ((μ.restrict K).prod μ))
    (hjoint : ∀ c₁ c₂ : CoordPatch n M, c₁.φ '' c₁.U ⊆ O → c₂.φ '' c₂.U ⊆ O →
      Thm21.WeakJoint (patchOp c₁ g A₁ q₁).appT (patchOp c₂ g A₂ q₂).app
        ((c₁.U : Set (E n)) ×ˢ (c₂.U : Set (E n))) (fun z => K₀ (c₁.φ z.1, c₂.φ z.2)))
    (hS0 : ∀ α ζ : M → ℂ, ContMDiff J Cc ∞ α → tsupport α ⊆ S →
      ContMDiff J Cc ∞ ζ → tsupport ζ ⊆ S → ∫ z, K₀ z * (α z.1 * ζ z.2) ∂(μ.prod μ) = 0),
    K₀ =ᵐ[(μ.prod μ).restrict (O ×ˢ O)] 0

variable (n M) in
/-- E6 (touching ball, TeX 2373–2376; port of `CalderonPatch.exists_touchingBall`). If the
exterior component `O` is not the whole interior, there is a patch at a contact point
whose ball side lies in `O`, while `f` is not null near the contact. -/
def touching_contactStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {f : M → ℂ} {x₀ : M} (hx₀ : x₀ ∈ (J).interior M \ essSupp μ f)
    (hne : connectedComponentIn ((J).interior M \ essSupp μ f) x₀ ≠ (J).interior M),
    ∃ (c : CoordPatch n M) (I : Thm21.Interface n), I.U = c.U ∧
      I.W ⊆ c.φ ⁻¹' connectedComponentIn ((J).interior M \ essSupp μ f) x₀ ∧
      ¬ ∃ V ∈ 𝓝 (0 : E n), (f ∘ c.φ) =ᵐ[volume.restrict V] 0

variable (n M) in
/-- E7 (TeX 2376–2382). The cross-region data of Theorem 2.1 (iii): `H = K₀` for `x ∈ W`,
`H = 0` for `y ∈ W`. -/
def thm21III_crossStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A₁ A₂ : Form n M} {q₁ q₂ f : M → ℂ} {O : Set M} (hfO : f =ᵐ[μ.restrict O] 0)
    {G₁ K₀ : M × M → ℂ} (c : CoordPatch n M) (I : Thm21.Interface n) (hIU : I.U = c.U)
    (hW : I.W ⊆ c.φ ⁻¹' O) (hK0 : K₀ =ᵐ[(μ.prod μ).restrict (O ×ˢ O)] 0)
    (hmix : Thm21.WeakMixed (patchOp c g A₁ q₁) (patchOp c g A₂ q₂)
      (fun φ y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y) * φ y)
      ((((c.U : Set (E n)) ∩ c.φ ⁻¹' O) ×ˢ (c.U : Set (E n))) ∩ Thm21.offDiag)
      (patchKernel c G₁) (patchKernel c K₀)),
    ∃ H : Thm21.P n → ℂ,
      Thm21.WeakMixed (patchOp c g A₁ q₁) (patchOp c g A₂ q₂)
        (fun φ y => (Thm21.Jg (pullMetric g c.φ) y : ℂ) * f (c.φ y) * φ y)
        I.X (patchKernel c G₁) H ∧ I.Vanishes H ∧
      (f ∘ c.φ) =ᵐ[volume.restrict I.W] 0

/-! ## L. Point evaluations (Lemma `lem_evaluation`, TeX 2803–2832), shared by §7 and §8 -/

/-- Partial derivative in the preferred chart at `p`, within the closed half-space. -/
def pd (p : M) (u : M → ℂ) (i : Fin n) : E n → ℂ :=
  fun y => fderivWithin ℝ (u ∘ (extChartAt J p).symm) (range J) y (axis i)

variable (n M) in
/-- L1 (`lem_evaluation`). For an invertible Dirichlet problem with smooth complex
lower-order terms, first jets at finitely many interior points and tangential jets of the
normal derivative at finitely many boundary points are prescribed by solutions with smooth
sources in `E₀`. -/
def lem_evaluationStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 2 ≤ n) {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : ContMDiff J Cc ∞ q)
    (hinj : DirichletInjective g μ A q) {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hE₀i : closure E₀ ⊆ (J).interior M)
    (s : Finset M) (hs : ∀ p ∈ s, p ∈ (J).interior M)
    (b : Finset M) (hb : ∀ p ∈ b, p ∈ (J).boundary M)
    (val : M → ℂ) (dval : M → Fin n → ℂ) (nval : M → ℂ) (dnval : M → Fin n → ℂ),
    ∃ F w : M → ℂ, ContMDiff J Cc ∞ F ∧ tsupport F ⊆ E₀ ∧ ContMDiff J Cc ∞ w ∧
      WeakDirichlet g μ A q w (dform (n := n) w) F ∧
      (∀ p ∈ s, w p = val p ∧ ∀ i, pd p w i (extChartAt J p p) = dval p i) ∧
      (∀ p ∈ b, pd p w 0 (extChartAt J p p) = nval p ∧
        ∀ i, i ≠ 0 → pd p (fun x => pd p w 0 (extChartAt J p x)) i (extChartAt J p p) =
          dnval p i)

/-! ## T. Theorem 1.3 (`metricKernel`, §8, TeX 2151–2290) -/

/-- The coordinate identity `k = L_X g` on an open set `Ω` (the body of `WeakGauge`
without boundary conditions). -/
def LieOn (g : Metric n M) (k : Tensor n M) (X : ∀ x : M, T x) (Ω : Set M) : Prop :=
  ∀ p : M,
    let e := extChartAt J p
    let U := e.target ∩ e.symm ⁻¹' Ω
    let V := components X p
    ∃ D : Fin n → Fin n → E n → ℝ,
      (∀ a, LocalL2 U (V a)) ∧ (∀ i a, WeakPartial U i (V a) (D i a)) ∧
      ∀ i j, ∀ᵐ y ∂volume.restrict (interior U),
        tensorCoeff k p i j y = ∑ a,
          (V a y * partialD a (fun z => coeff g p z i j) y +
           coeff g p y a j * D i a y + coeff g p y i a * D j a y)

/-- `WeakGauge` up to the boundary but without the condition on `Γ`: `X ∈ H¹`, tangent. -/
def TangentLie (g : Metric n M) (k : Tensor n M) (X : ∀ x : M, T x) : Prop :=
  ∀ p : M,
    let e := extChartAt J p
    let U := e.target
    let V := components X p
    ∃ D : Fin n → Fin n → E n → ℝ,
      (∀ a, LocalL2 U (V a)) ∧ (∀ i a, WeakPartial U i (V a) (D i a)) ∧
      ByParts U 0 (V 0) (D 0 0) ∧
      ∀ i j, ∀ᵐ y ∂volume.restrict (interior U),
        tensorCoeff k p i j y = ∑ a,
          (V a y * partialD a (fun z => coeff g p z i j) y +
           coeff g p y a j * D i a y + coeff g p y i a * D j a y)

/-- The body of `WeakGauge`, with the field named. -/
def WeakGaugeBy (g : Metric n M) (Γ : Set M) (k : Tensor n M) (X : ∀ x : M, T x) : Prop :=
  ∀ p : M,
    let e := extChartAt J p
    let U := e.target
    let V := components X p
    ∃ D : Fin n → Fin n → E n → ℝ,
      (∀ a, LocalL2 U (V a)) ∧ (∀ i a, WeakPartial U i (V a) (D i a)) ∧
      ByParts U 0 (V 0) (D 0 0) ∧
      (∀ a, ByParts (interior U ∪ (U ∩ e.symm ⁻¹' Γ)) 0 (V a) (D 0 a)) ∧
      ∀ i j, ∀ᵐ y ∂volume.restrict (interior U),
        tensorCoeff k p i j y = ∑ a,
          (V a y * partialD a (fun z => coeff g p z i j) y +
           coeff g p y a j * D i a y + coeff g p y i a * D j a y)

/-- Fidelity check: `WeakGaugeBy` is the body of the contract's `WeakGauge`. -/
theorem weakGauge_iff (g : Metric n M) (Γ : Set M) (k : Tensor n M) :
    WeakGauge g Γ k ↔ ∃ X, WeakGaugeBy g Γ k X := Iff.rfl

/-- Pairing `g^{ij} Dw(bᵢ) ∂ⱼ v` of an `H¹` form with the differential of a real function. -/
def dPair (g : Metric n M) (Dw : Form n M) (v : M → ℝ) (x : M) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, (((gram g x)⁻¹ i j : ℝ) : ℂ) * Dw x (basisAt x i) *
    (((show ℝ from mfderiv J Rr v x (basisAt x j)) : ℝ) : ℂ)

variable (n M) in
/-- T1 (gauge_lin, TeX 2159–2170). For `k = L_X g` with `X` tangent and zero on `Γ`, and
smooth `u, v` with traces supported in `Γ`, the variation is minus the pairings of
`Xu, Xv ∈ H¹₀` (divergence term integrates to zero). -/
def variation_splitStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ : Set M} (hΓ : Patch n Γ) {k : Tensor n M}
    (hk : SymmetricL2 k) {X : ∀ x : M, T x} (hX : WeakGaugeBy g Γ k X)
    {u v : M → ℝ} (hu : ContMDiff J Rr ∞ u) (hv : ContMDiff J Rr ∞ v)
    (hus : Supported (n := n) Γ u) (hvs : Supported (n := n) Γ v),
    ∃ (w w' : M → ℂ) (Dw Dw' : Form n M), H1Zero w Dw ∧ H1Zero w' Dw' ∧
      ((∫ x, variation g k u v x ∂μ : ℝ) : ℂ) =
        -(∫ x, dPair g Dw v x ∂μ) - ∫ x, dPair g Dw' u x ∂μ

variable (n M) in
/-- T2. Harmonic tests are orthogonal to `H¹₀` (via `SmoothDensity`). -/
def harmonic_orthStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {Γ : Set M} {v : M → ℝ} (hv : HarmonicTest g μ Γ v) {w : M → ℂ} {Dw : Form n M}
    (hw : H1Zero w Dw),
    ∫ x, dPair g Dw v x ∂μ = 0

variable (n M) in
/-- T3. Sufficiency in Theorem 1.3. -/
def invisible_of_weakGaugeStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ : Set M} (hΓ : Patch n Γ) {k : Tensor n M}
    (hk : SymmetricL2 k) (h : WeakGauge g Γ k),
    Invisible g μ Γ k

/-- Push-forward of a tensor to the enlarged manifold, extended by zero to the cap. -/
def CapTensor {Γ : Set M} (c : Cap n Γ) (k k' : Tensor n M) : Prop :=
  (∀ x (v w : T x),
    k' (c.emb x) (mfderiv J J c.emb x v) (mfderiv J J c.emb x w) = k x v w) ∧
  ∀ x, x ∉ range c.emb → k' x = 0

variable (n M) in
/-- T4. Extension of `k` by zero. -/
def exists_capTensorStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ) {k : Tensor n M} (hk : SymmetricL2 k),
    ∃ k' : Tensor n M, CapTensor c k k' ∧ SymmetricL2 k'

/-- Smooth real Dirichlet solution of `-Δ_g w = η` (metric volume). -/
def LaplaceSol (g : Metric n M) (μ : Measure M) (η w : M → ℝ) : Prop :=
  ContMDiff J Rr ∞ w ∧ EqOn w 0 ((J).boundary M) ∧
    ∀ v : M → ℝ, ContMDiff J Rr ∞ v → EqOn v 0 ((J).boundary M) →
      ∫ x, g.inner x (grad g w x) (grad g v x) ∂μ = ∫ x, η x * v x ∂μ

variable (n M) in
/-- T5. The Dirichlet Laplacian is invertible on smooth data (G7, G10, energy). -/
def exists_laplaceSolStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ) (hb : ((J).boundary M).Nonempty)
    {η : M → ℝ} (hη : ContMDiff J Rr ∞ η),
    ∃! w, LaplaceSol g μ η w

variable (n M) in
/-- T6. Restrictions of enlarged solutions with sources in the cap are harmonic tests. -/
def harmonicTest_of_sourceStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ) {g g' : Metric n M}
    {μ μ' : Measure M} (hμ : MetricVolume g μ) (hμ' : MetricVolume g' μ')
    (hg : CapMetric c g g') {η w : M → ℝ} (hη : ContMDiff J Rr ∞ η)
    (hηE : tsupport η ⊆ c.E) (hw : LaplaceSol g' μ' η w),
    HarmonicTest g μ Γ (w ∘ c.emb)

variable (n M) in
/-- T7 (B_pair and continuation, TeX 2172–2200). If `k' = L_X g'` on a connected open
`U ⊇ E` with `X = 0` on `E`, the form `K_X` vanishes on all sources in `U`. -/
def KX_vanishStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {U : Set M} (hU : IsOpen U) (hUc : IsConnected U) (hUi : U ⊆ (J).interior M)
    (hEU : c.E ⊆ U) {X : ∀ x : M, T x} (hX : LieOn g' k' X U) (hXE : ∀ x ∈ c.E, X x = 0)
    {η φ wη wφ : M → ℝ} (hη : ContMDiff J Rr ∞ η) (hηU : tsupport η ⊆ U)
    (hφ : ContMDiff J Rr ∞ φ) (hφU : tsupport φ ⊆ U)
    (hwη : LaplaceSol g' μ' η wη) (hwφ : LaplaceSol g' μ' φ wφ),
    ∫ x, variation g' k' wη wφ x ∂μ' +
      ∫ x, (η x * (show ℝ from mfderiv J Rr wφ x (X x)) +
        φ x * (show ℝ from mfderiv J Rr wη x (X x))) ∂μ' = 0

/-- `w = G B_k u ∈ H¹₀` (TeX 2179): `-Δ_g w = -div(b(k) du)` weakly. -/
def BSol (g : Metric n M) (μ : Measure M) (k : Tensor n M) (u : M → ℝ) (w : M → ℂ)
    (Dw : Form n M) : Prop :=
  H1Zero w Dw ∧ ∀ v : M → ℝ, ContMDiff J Rr ∞ v → EqOn v 0 ((J).boundary M) →
    ∫ x, dPair g Dw v x ∂μ = ∫ x, ((variation g k u v x : ℝ) : ℂ) ∂μ

variable (n M) in
/-- T8 (field, TeX 2201–2207). `X u_α = -w_α` in `U`. -/
def field_identityStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {U : Set M} (hU : IsOpen U) (hUc : IsConnected U) (hUi : U ⊆ (J).interior M)
    (hEU : c.E ⊆ U) {X : ∀ x : M, T x} (hX : LieOn g' k' X U) (hXE : ∀ x ∈ c.E, X x = 0)
    {E₀ : Set M} (hE₀ : IsOpen E₀) (hE₀E : closure E₀ ⊆ c.E)
    {α uα : M → ℝ} (hα : ContMDiff J Rr ∞ α) (hαE : tsupport α ⊆ E₀)
    (huα : LaplaceSol g' μ' α uα) {w : M → ℂ} {Dw : Form n M} (hw : BSol g' μ' k' uα w Dw),
    ∀ᵐ x ∂μ'.restrict U, (((show ℝ from mfderiv J Rr uα x (X x)) : ℝ) : ℂ) = -w x

variable (n M) in
/-- T9 (TeX 2211–2216, real parts of `lem_evaluation`). Harmonic coordinates from sources
in `E₀` about any interior point off `closure E₀`. -/
def harmonic_coordinatesStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) (hb : ((J).boundary M).Nonempty)
    {E₀ : Set M} (hE₀ : IsOpen E₀) (hne : E₀.Nonempty)
    (hE₀i : closure E₀ ⊆ (J).interior M) {p : M} (hp : p ∈ (J).interior M \ closure E₀),
    ∃ (α u : Fin n → M → ℝ) (cp : CoordPatch n M), cp.φ 0 = p ∧
      cp.φ '' cp.U ∩ closure E₀ = ∅ ∧
      (∀ i, ContMDiff J Rr ∞ (α i) ∧ tsupport (α i) ⊆ E₀ ∧ LaplaceSol g μ (α i) (u i)) ∧
      ∀ y ∈ (cp.U : Set (E n)), ∀ i, u i (cp.φ y) = y i + u i p

variable (n M) in
/-- T10 (TeX 2209–2213). The field identity determines `X`; there is a largest connected
open `O ⊇ E` carrying a field with `k' = L_X g'` and `X = 0` on `E`. -/
def maximal_fieldStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k),
    ∃ (O : Set M) (X : ∀ x : M, T x), IsOpen O ∧ IsConnected O ∧ c.E ⊆ O ∧
      O ⊆ (J).interior M ∧ LieOn g' k' X O ∧ (∀ x ∈ c.E, X x = 0) ∧
      ∀ (O' : Set M) (X' : ∀ x : M, T x), IsOpen O' → IsConnected O' → c.E ⊆ O' →
        O' ⊆ (J).interior M → LieOn g' k' X' O' → (∀ x ∈ c.E, X' x = 0) → O' ⊆ O

variable (n M) in
/-- G12. `magOp g 0 0` is `divOp g`. -/
def patchOp_zeroStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (c : CoordPatch n M) (g : Metric n M),
    patchOp c g 0 0 = Thm21.divOp (pullMetric g c.φ)

variable (n M) in
/-- T11 (TeX 2213–2245). At a contact point of the maximal `O`, harmonic coordinates give
the data of Theorem 2.1 (ii) with `C = J b(k' - L_X g')` for the extended field, and its
conclusion extends `O`. -/
def contact_harmonic_dataStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {Gk : M × M → ℂ} (hGk : IsGreen g' μ' 0 0 Gk)
    {O : Set M} {X : ∀ x : M, T x} (hO : IsOpen O) (hOc : IsConnected O)
    (hOi : O ⊆ (J).interior M) (hEO : c.E ⊆ O) (hX : LieOn g' k' X O)
    (hXE : ∀ x ∈ c.E, X x = 0) (hne : O ≠ (J).interior M),
    ∃ (cp : CoordPatch n M) (I : Thm21.Interface n)
      (C : E n → Matrix (Fin n) (Fin n) ℂ) (H : Thm21.P n → ℂ),
      I.U = cp.U ∧ I.W ⊆ cp.φ ⁻¹' O ∧
      (∀ k, ∀ x ∈ I.U, ∑ i, Thm21.d1 (fun z => Thm21.Dg (pullMetric g' cp.φ) z i k) i x = 0) ∧
      (∀ᵐ x ∂(volume.restrict (I.U : Set (E n))), (C x).transpose = C x) ∧
      (∀ i k, L2Loc (I.U : Set (E n)) (fun x => C x i k)) ∧
      (∀ i k, (fun x => C x i k) =ᵐ[volume.restrict I.W] 0) ∧
      (∀ k, ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ I.U →
        ∑ i, ∫ x, C x i k * Thm21.d1 φ i x = 0) ∧
      Thm21.WeakMixed (Thm21.divOp (pullMetric g' cp.φ)) (Thm21.divOp (pullMetric g' cp.φ))
        (fun φ y => -(∑ i, ∑ k, C y i k * Thm21.d2 φ i k y)) I.X (patchKernel cp Gk) H ∧
      I.Vanishes H ∧
      ((∃ V ∈ 𝓝 (0 : E n), ∀ i k, (fun x => C x i k) =ᵐ[volume.restrict V] 0) →
        ∃ (O' : Set M) (X' : ∀ x : M, T x), IsOpen O' ∧ IsConnected O' ∧ O ⊆ O' ∧
          O' ⊆ (J).interior M ∧ LieOn g' k' X' O' ∧ (∀ x ∈ c.E, X' x = 0) ∧ ¬ O' ⊆ O)

variable (n M) in
/-- T12 (TeX 2247–2271). Once `O` is the whole interior, `X ∈ H¹` up to the boundary and
is tangent (boundary defining function `u_α`, flow coordinates, Korn on slices). -/
def field_H1_tangentStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {Γ : Set M} (hΓ : Patch n Γ) (c : Cap n Γ)
    {g g' : Metric n M} {μ μ' : Measure M} (hμ : MetricVolume g μ)
    (hμ' : MetricVolume g' μ') (hg : CapMetric c g g') {k k' : Tensor n M}
    (hk : SymmetricL2 k) (hck : CapTensor c k k') (hinv : Invisible g μ Γ k)
    {X : ∀ x : M, T x} (hX : LieOn g' k' X ((J).interior M)) (hXE : ∀ x ∈ c.E, X x = 0),
    TangentLie g' k' X

variable (n M) in
/-- T13. Pull back to `M`: `X = 0` in the cap gives a zero trace on `Γstar`. -/
def field_pullbackStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {Γ : Set M} (c : Cap n Γ) {g g' : Metric n M} (hg : CapMetric c g g')
    {k k' : Tensor n M} (hck : CapTensor c k k') {X' : ∀ x : M, T x}
    (hX' : TangentLie g' k' X') (hXE : ∀ x ∈ c.E, X' x = 0),
    ∃ X : ∀ x : M, T x, (∀ x, mfderiv J J c.emb x (X x) = X' (c.emb x)) ∧
      WeakGaugeBy g c.Γstar k X

variable (n M) in
/-- T14 (TeX 2272–2290). The trace of `X` vanishes on all of `Γ`: harmonic extension of
`Xf`, zero Cauchy data on `Γstar`, boundary unique continuation. -/
def field_vanish_patchStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {Γ Γ' : Set M} (hΓ : Patch n Γ) (hΓ' : Patch n Γ')
    (hsub : Γ' ⊆ Γ) {k : Tensor n M} (hk : SymmetricL2 k) (hinv : Invisible g μ Γ k)
    {X : ∀ x : M, T x} (hX : WeakGaugeBy g Γ' k X),
    WeakGaugeBy g Γ k X

/-! ## K. Euclidean normalization nodes for Theorem 2.1 (i) (TeX 2026–2048) -/

/-- `l · L(k ·)` as an operator. -/
def conjOp (L : Thm21.Op n) (k l : E n → ℂ) : Thm21.Op n where
  a x := (l x * k x) • L.a x
  b x i := l x * (k x * L.b x i - ∑ j, (L.a x i j + L.a x j i) * Thm21.d1 k j x)
  c x := l x * L.app k x

variable (n M) in
/-- K1. The normalized kernel `G(x,y)/(k(x) l(y))` is a Green kernel of `l L(k ·)`. -/
def greenKernel_conjStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {L : Thm21.Op n} {U : Opens (E n)} (hL : L.Admissible U)
    {G : Thm21.P n → ℂ} (hG : Thm21.GreenKernel L U G) {k l : E n → ℂ}
    (hk : ContDiffOn ℝ ∞ k U) (hl : ContDiffOn ℝ ∞ l U)
    (hk0 : ∀ x ∈ (U : Set (E n)), k x ≠ 0) (hl0 : ∀ x ∈ (U : Set (E n)), l x ≠ 0),
    Thm21.GreenKernel (conjOp L k l) U (fun z => G z / (k z.1 * l z.2))

variable (n M) in
/-- K2. With `L k = 0` and `Lᵀ l = 0`, `l (J P)(k ·)` is balanced: principal part
`ω D(ĝ)` with `ω = kl/|kl|`, `ĝ = |kl|^{2/(n-2)} g`, divergence-free drift, no potential. -/
def conj_magOp_balancedStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {U : Opens (E n)}
    {g : E n → Matrix (Fin n) (Fin n) ℝ} (hg : SmoothElliptic U g) {A : E n → Fin n → ℂ}
    (hA : ∀ i, ContDiffOn ℝ ∞ (fun x => A x i) U) {q : E n → ℂ} (hq : ContDiffOn ℝ ∞ q U)
    {k l : E n → ℂ} (hk : ContDiffOn ℝ ∞ k U) (hl : ContDiffOn ℝ ∞ l U)
    (hk0 : ∀ x ∈ (U : Set (E n)), k x ≠ 0) (hl0 : ∀ x ∈ (U : Set (E n)), l x ≠ 0)
    (hLk : ∀ x ∈ (U : Set (E n)), (Thm21.magOp g A q).app k x = 0)
    (hLl : ∀ x ∈ (U : Set (E n)), (Thm21.magOp g A q).appT l x = 0),
    ∀ x ∈ (U : Set (E n)),
      let ph := fun z => (k z * l z) / ((‖k z * l z‖ : ℝ) : ℂ)
      let gh := fun z => ‖k z * l z‖ ^ ((2 : ℝ) / ((n : ℝ) - 2)) • g z
      (conjOp (Thm21.magOp g A q) k l).a x = Thm21.Dbal ph gh x ∧
      (conjOp (Thm21.magOp g A q) k l).c x = 0 ∧
      ∑ i, Thm21.d1 (fun z => (conjOp (Thm21.magOp g A q) k l).b z i +
        ∑ j, Thm21.d1 (fun w => Thm21.Dbal ph gh w j i) j z) i x = 0

variable (n M) in
/-- K3. Green kernels and mixed equations only see coefficients on `U`. -/
def greenKernel_congrStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {L L' : Thm21.Op n} {U : Opens (E n)} {G : Thm21.P n → ℂ}
    (ha : ∀ x ∈ (U : Set (E n)), L.a x = L'.a x) (hb : ∀ x ∈ (U : Set (E n)), L.b x = L'.b x)
    (hc : ∀ x ∈ (U : Set (E n)), L.c x = L'.c x) (hG : Thm21.GreenKernel L U G),
    Thm21.GreenKernel L' U G

/-! ## N. Theorem 1.1, direction `⇒` (§7, TeX 1729–2115) -/

section Nonlinear

variable {N : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
  [MeasurableSpace N] [BorelSpace N]

variable (n M N) in
/-- N0. Gauges compose with data inclusion: gauge-equivalent data on either side keep the
inclusion (the inverse of a gauge is a gauge; inclusion is transitive along `id`). -/
def dataInclusion_gauge_congrStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {μ : Measure M} {ν : Measure N}
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν) {Γ : Set M} {Δ : Set N}
    (hΓ : Patch n Γ) (hΔ : Patch n Δ) {ι : M → N} (hι : PatchMap n Γ Δ ι)
    {A A₀ : Form n M} {A' A₀' : Form n N} {q q₀ : M → ℂ} {q' q₀' : N → ℂ}
    (hA : SmoothForm A) (hA₀ : SmoothForm A₀) (hA' : SmoothForm A') (hA₀' : SmoothForm A₀')
    (hq : ContMDiff J Cc ∞ q) (hq₀ : ContMDiff J Cc ∞ q₀)
    (hq' : ContMDiff J Cc ∞ q') (hq₀' : ContMDiff J Cc ∞ q₀')
    {g₀ : Metric n M} {g₀' : Metric n N} (h₀ : Gauges g g₀ Γ id A A₀ q q₀)
    (h₀' : Gauges g' g₀' Δ id A' A₀' q' q₀') (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q')
    {μ₀ : Measure M} {ν₀ : Measure N} (hμ₀ : MetricVolume g₀ μ₀) (hν₀ : MetricVolume g₀' ν₀),
    DataInclusion g₀ g₀' μ₀ ν₀ Γ Δ ι A₀ A₀' q₀ q₀'

variable (n M) in
/-- N0a. Gauges fixing `Γ` are invertible. -/
def gauges_symm_idStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ (hn : 3 ≤ n) {g g₀ : Metric n M} {Γ : Set M} (hΓ : Patch n Γ)
    {A A₀ : Form n M} {q q₀ : M → ℂ} (h : Gauges g g₀ Γ id A A₀ q q₀),
    Gauges g₀ g Γ id A₀ A q₀ q

variable (n M N) in
/-- N0b. Gauges compose (conformal Laplacian covariance and `d log κ` additivity). -/
def gauges_transStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace n) Q]
    [IsManifold (𝓡∂ n) ∞ Q] (hn : 3 ≤ n) {g₁ : Metric n M} {g₂ : Metric n N}
    {g₃ : Metric n Q} {Γ : Set M} {ι : M → N} {ι' : N → Q}
    {A₁ : Form n M} {A₂ : Form n N} {A₃ : Form n Q} {q₁ : M → ℂ} {q₂ : N → ℂ} {q₃ : Q → ℂ}
    (h : Gauges g₁ g₂ Γ ι A₁ A₂ q₁ q₂) (h' : Gauges g₂ g₃ (ι '' Γ) ι' A₂ A₃ q₂ q₃),
    Gauges g₁ g₃ Γ (ι' ∘ ι) A₁ A₃ q₁ q₃

/-- Agreement of all derivatives within the half-space at `y`. -/
def FlatAgree {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (F₁ F₂ : E n → F)
    (y : E n) : Prop :=
  ∀ m : ℕ, iteratedFDerivWithin ℝ m F₁ (range J) y = iteratedFDerivWithin ℝ m F₂ (range J) y

/-- Full jets of the data agree at `Γ` under a collar identification `Θ = ι` on `Γ`. -/
def BoundaryJetsAgree (Γ : Set M) (ι : M → N) (g₀ : Metric n M) (A₀ : Form n M)
    (q₀ : M → ℂ) (g₀' : Metric n N) (A₀' : Form n N) (q₀' : N → ℂ) : Prop :=
  ∃ (Θ : M → N) (Ω : Set M), IsOpen Ω ∧ Γ ⊆ Ω ∧ ContMDiffOn J J ∞ Θ Ω ∧ InjOn Θ Ω ∧
    IsOpen (Θ '' Ω) ∧ Θ '' (Ω ∩ (J).boundary M) ⊆ (J).boundary N ∧
    (∃ Θinv : N → M, ContMDiffOn J J ∞ Θinv (Θ '' Ω) ∧ LeftInvOn Θinv Θ Ω) ∧ EqOn Θ ι Γ ∧
    ∀ x ∈ Γ,
      (∀ i j, FlatAgree (fun y => coeff g₀ x y i j)
        (fun y => g₀'.inner (Θ ((extChartAt J x).symm y))
          (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y i))
          (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y j))) (extChartAt J x x)) ∧
      (∀ i, FlatAgree (fun y => A₀ ((extChartAt J x).symm y) (frame x y i))
        (fun y => A₀' (Θ ((extChartAt J x).symm y))
          (mfderiv J J Θ ((extChartAt J x).symm y) (frame x y i))) (extChartAt J x x)) ∧
      FlatAgree (fun y => q₀ ((extChartAt J x).symm y))
        (fun y => q₀' (Θ ((extChartAt J x).symm y))) (extChartAt J x x)

variable (n M N) in
/-- N1 (boundary determination, TeX 1756–1890). After collar gauges (`c = κ = 1`,
`∂_ν c = 0` on the patch), the full boundary jets agree; the gauged data keep the
inclusion. -/
def boundary_determinationStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (hq : ContMDiff J Cc ∞ q) (hq' : ContMDiff J Cc ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q'),
    ∃ (g₀ : Metric n M) (A₀ : Form n M) (q₀ : M → ℂ)
      (g₀' : Metric n N) (A₀' : Form n N) (q₀' : N → ℂ),
      Gauges g g₀ Γ id A A₀ q q₀ ∧ Gauges g' g₀' Δ id A' A₀' q' q₀' ∧
      SmoothForm A₀ ∧ SmoothForm A₀' ∧ ContMDiff J Cc ∞ q₀ ∧ ContMDiff J Cc ∞ q₀' ∧
      BoundaryJetsAgree Γ ι g₀ A₀ q₀ g₀' A₀' q₀'

variable (n) in
/-- §7 after boundary determination and the common cap (TeX 1892–1922): gauged data,
caps `c₁ ⊆ M`, `c₂ ⊆ N` with smooth extensions agreeing on the caps under `θ`, and a
common cap potential making both enlarged problems invertible. -/
structure PreEnlarged (g : Metric n M) (g' : Metric n N) (Γ : Set M) (Δ : Set N)
    (ι : M → N) (A : Form n M) (A' : Form n N) (q : M → ℂ) (q' : N → ℂ) where
  g₀ : Metric n M
  A₀ : Form n M
  q₀ : M → ℂ
  g₀' : Metric n N
  A₀' : Form n N
  q₀' : N → ℂ
  gauge : Gauges g g₀ Γ id A A₀ q q₀
  gauge' : Gauges g' g₀' Δ id A' A₀' q' q₀'
  smooth₀ : SmoothForm A₀ ∧ SmoothForm A₀' ∧ ContMDiff J Cc ∞ q₀ ∧ ContMDiff J Cc ∞ q₀'
  c₁ : Cap n Γ
  c₂ : Cap n Δ
  g₁ : Metric n M
  g₂ : Metric n N
  A₁ : Form n M
  A₂ : Form n N
  q₁ : M → ℂ
  q₂ : N → ℂ
  ext₁ : CapMetric c₁ g₀ g₁ ∧ CapForm c₁ A₀ A₁ ∧ ∀ x, q₁ (c₁.emb x) = q₀ x
  ext₂ : CapMetric c₂ g₀' g₂ ∧ CapForm c₂ A₀' A₂ ∧ ∀ x, q₂ (c₂.emb x) = q₀' x
  smooth : SmoothForm A₁ ∧ SmoothForm A₂ ∧ ContMDiff J Cc ∞ q₁ ∧ ContMDiff J Cc ∞ q₂
  μ₁ : Measure M
  μ₂ : Measure N
  vol₁ : MetricVolume g₁ μ₁
  vol₂ : MetricVolume g₂ μ₂
  inj₁ : DirichletInjective g₁ μ₁ A₁ q₁
  inj₂ : DirichletInjective g₂ μ₂ A₂ q₂
  θ : M → N
  θinv : N → M
  θ_nbhd : ∃ Ω₁ : Set M, IsOpen Ω₁ ∧ closure c₁.E ⊆ Ω₁ ∧ ContMDiffOn J J ∞ θ Ω₁ ∧
    InjOn θ Ω₁ ∧ IsOpen (θ '' Ω₁) ∧ ContMDiffOn J J ∞ θinv (θ '' Ω₁) ∧
    LeftInvOn θinv θ Ω₁ ∧ θ '' (Ω₁ ∩ range c₁.emb) ⊆ range c₂.emb ∧ θ '' c₁.E = c₂.E
  seam : c₂.Γstar = ι '' c₁.Γstar ∧ ∀ x ∈ c₁.Γstar, θ (c₁.emb x) = c₂.emb (ι x)
  cap_metric : ∀ x ∈ c₁.E, ∀ v w : T x,
    g₂.inner (θ x) (mfderiv J J θ x v) (mfderiv J J θ x w) = g₁.inner x v w
  cap_form : ∀ x ∈ c₁.E, ∀ v : T x, A₂ (θ x) (mfderiv J J θ x v) = A₁ x v
  cap_pot : ∀ x ∈ c₁.E, q₂ (θ x) = q₁ x

variable (n M N) in
/-- N2 (common cap and potential, TeX 1892–1922; ports `AttachedCommonCap`,
`CapMetricExtension`). -/
def exists_preEnlargedStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} (hΓ : Patch n Γ)
    (hΔ : Patch n Δ) {ι : M → N} (hι : PatchMap n Γ Δ ι) {A : Form n M} {A' : Form n N}
    {q : M → ℂ} {q' : N → ℂ} {g₀ : Metric n M} {A₀ : Form n M} {q₀ : M → ℂ}
    {g₀' : Metric n N} {A₀' : Form n N} {q₀' : N → ℂ}
    (h₀ : Gauges g g₀ Γ id A A₀ q q₀) (h₀' : Gauges g' g₀' Δ id A' A₀' q' q₀')
    (hs : SmoothForm A₀ ∧ SmoothForm A₀' ∧ ContMDiff J Cc ∞ q₀ ∧ ContMDiff J Cc ∞ q₀')
    (hjets : BoundaryJetsAgree Γ ι g₀ A₀ q₀ g₀' A₀' q₀'),
    ∃ S : PreEnlarged n g g' Γ Δ ι A A' q q',
      S.g₀ = g₀ ∧ S.A₀ = A₀ ∧ S.q₀ = q₀ ∧ S.g₀' = g₀' ∧ S.A₀' = A₀' ∧ S.q₀' = q₀'

variable (n M N) in
/-- N3 (cap, TeX 1923–1930). Equality of the enlarged Green kernels on the cap. -/
def capGreenAgreementStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} (hΓ : Patch n Γ)
    (hΔ : Patch n Δ) {ι : M → N} (hι : PatchMap n Γ Δ ι) {A : Form n M} {A' : Form n N}
    {q : M → ℂ} {q' : N → ℂ} (S : PreEnlarged n g g' Γ Δ ι A A' q q')
    (hD : ∀ μ₀ ν₀, MetricVolume S.g₀ μ₀ → MetricVolume S.g₀' ν₀ →
      DataInclusion S.g₀ S.g₀' μ₀ ν₀ Γ Δ ι S.A₀ S.A₀' S.q₀ S.q₀')
    {G₁ : M × M → ℂ} {G₂ : N × N → ℂ} (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁)
    (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂),
    ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E), G₁ z = G₂ (S.θ z.1, S.θ z.2)

/-- The pulled back density identity `𝒜₂ = b 𝒜₁(a ·)` (TeX 203) on `W`, read in patches. -/
def DensityGaugeOn (g₁ : Metric n M) (A₁ : Form n M) (q₁ : M → ℂ) (g₂ : Metric n N)
    (A₂ : Form n N) (q₂ : N → ℂ) (W : Set M) (Φ : M → N) (a b : M → ℂ) : Prop :=
  ∀ c : CoordPatch n M, c.φ '' c.U ⊆ W → ∀ u : E n → ℂ, ContDiff ℝ ∞ u →
    ∀ y ∈ (c.U : Set (E n)),
      (Thm21.magOp (pullMetric g₂ (Φ ∘ c.φ)) (pullForm A₂ (Φ ∘ c.φ)) (q₂ ∘ Φ ∘ c.φ)).app u y =
        b (c.φ y) * (patchOp c g₁ A₁ q₁).app (fun z => a (c.φ z) * u z) y

/-- Identification data of §7.4 on a connected open `W ⊇ E` (TeX 1952–1956). -/
structure MatchOn {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') (W : Set M) (Φ : M → N) (a b : M → ℂ) :
    Prop where
  isOpen : IsOpen W
  isConnected : IsConnected W
  sub : W ⊆ (J).interior M
  cap_sub : S.c₁.E ⊆ W
  smooth : ContMDiffOn J J ∞ Φ W ∧ ContMDiffOn J Cc ∞ a W ∧ ContMDiffOn J Cc ∞ b W
  injOn : InjOn Φ W
  image : Φ '' W ⊆ (J).interior N
  isOpen_image : IsOpen (Φ '' W)
  inv : ∃ Ψ : N → M, ContMDiffOn J J ∞ Ψ (Φ '' W) ∧ LeftInvOn Ψ Φ W
  pos : ∀ x ∈ W, a x ≠ 0 ∧ b x ≠ 0 ∧ 0 < (a x * b x).re ∧ (a x * b x).im = 0
  on_cap : ∀ x ∈ S.c₁.E, Φ x = S.θ x ∧ a x = 1 ∧ b x = 1
  density : DensityGaugeOn S.g₁ S.A₁ S.q₁ S.g₂ S.A₂ S.q₂ W Φ a b

variable (n M N) in
/-- N4 (TeX 1956–1965). Match identities determine `(Φ, a, b)`; a largest `W` exists. -/
def exists_maximalMatchStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      G₁ z = G₂ (S.θ z.1, S.θ z.2)),
    ∃ (W : Set M) (Φ : M → N) (a b : M → ℂ), MatchOn S W Φ a b ∧
      ∀ (W' : Set M) (Φ' : M → N) (a' b' : M → ℂ), MatchOn S W' Φ' a' b' → W' ⊆ W

variable (n M N) in
/-- N5 (TeX 1966–1969). Green kernels transform under a match. -/
def match_greenStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      G₁ z = G₂ (S.θ z.1, S.θ z.2))
    {W : Set M} {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S W Φ a b),
    ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (W ×ˢ W), G₁ z = a z.1 * b z.2 * G₂ (Φ z.1, Φ z.2)

variable (n M N) in
/-- N6 (TeX 1970–2066). At a contact point of a non-maximal-interior `W`: ratio
coordinates, normalized operators, frames and kernels satisfy the hypotheses of
Theorem 2.1 (i); its conclusion enlarges the match. -/
def contact_balanced_dataStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      G₁ z = G₂ (S.θ z.1, S.θ z.2))
    {W : Set M} {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S W Φ a b)
    (hne : W ≠ (J).interior M),
    ∃ (c : CoordPatch n M) (I : Thm21.Interface n)
      (gg : Fin 2 → E n → Matrix (Fin n) (Fin n) ℝ) (om : Fin 2 → E n → ℂ)
      (bb : Fin 2 → E n → Fin n → ℂ) (Uf Vf : Fin 2 → Fin n → E n → ℂ)
      (G H : Thm21.P n → ℂ),
      I.U = c.U ∧ I.W ⊆ c.φ ⁻¹' W ∧
      (∀ j, SmoothElliptic I.U (gg j)) ∧ (∀ j, ContDiffOn ℝ ∞ (om j) I.U) ∧
      (∀ j, ∀ x ∈ I.U, ‖om j x‖ = 1) ∧ (∀ j, om j 0 = 1) ∧
      (∀ j i, ContDiffOn ℝ ∞ (fun x => bb j x i) I.U) ∧
      (∀ j, ∀ x ∈ I.U, ∑ i, Thm21.d1 (fun z => bb j z i) i x = 0) ∧
      (∀ x ∈ I.W, Thm21.Dbal (om 0) (gg 0) x = Thm21.Dbal (om 1) (gg 1) x ∧ bb 0 x = bb 1 x) ∧
      (∀ j l, ContDiffOn ℝ ∞ (Uf j l) I.U) ∧ (∀ j l, ContDiffOn ℝ ∞ (Vf j l) I.U) ∧
      (∀ j l, ∀ x ∈ I.U,
        (Thm21.balancedOp (Thm21.Dbal (om j) (gg j)) (bb j)).app (Uf j l) x = 0) ∧
      (∀ j l, ∀ x ∈ I.U,
        (Thm21.balancedOp (Thm21.Dbal (om j) (gg j)) (bb j)).appT (Vf j l) x = 0) ∧
      (∀ l, ∀ x ∈ I.W, Uf 0 l x = Uf 1 l x) ∧ (∀ l, ∀ x ∈ I.W, Vf 0 l x = Vf 1 l x) ∧
      (∀ j l, ∀ x ∈ I.U, (Uf j l x).re = x l) ∧
      (∀ j l, Uf j l 0 = 0 ∧ ∀ k, Thm21.d1 (Uf j l) k 0 = if l = k then 1 else 0) ∧
      (∀ j l, Vf j l 0 = 0 ∧ ∀ k, Thm21.d1 (Vf j l) k 0 = if l = k then 1 else 0) ∧
      Thm21.GreenKernel (Thm21.balancedOp (Thm21.Dbal (om 0) (gg 0)) (bb 0)) I.U G ∧
      Thm21.WeakMixed (Thm21.balancedOp (Thm21.Dbal (om 0) (gg 0)) (bb 0))
        (Thm21.balancedOp (Thm21.Dbal (om 1) (gg 1)) (bb 1))
        (fun φ => (Thm21.balancedOp (Thm21.Dbal (om 1) (gg 1)) (bb 1)).app φ -
          (Thm21.balancedOp (Thm21.Dbal (om 0) (gg 0)) (bb 0)).app φ) I.X G H ∧
      I.Vanishes H ∧
      (∃ C : ℝ, ∃ V ∈ 𝓝 (0 : E n), ∀ᵐ p ∂(volume.restrict (I.X ∩ V ×ˢ V)),
        ‖H p‖ ≤ C * ‖p.1 - p.2‖ ^ ((2 : ℝ) - n)) ∧
      ((∃ V ∈ 𝓝 (0 : E n), ∀ x ∈ V,
          Thm21.Dbal (om 0) (gg 0) x = Thm21.Dbal (om 1) (gg 1) x ∧ bb 0 x = bb 1 x) →
        ∃ (W' : Set M) (Φ' : M → N) (a' b' : M → ℂ), MatchOn S W' Φ' a' b' ∧ ¬ W' ⊆ W)

variable (n M N) in
/-- N7 (TeX 2062–2071). A match on the whole interior extends to a diffeomorphism of the
compact manifolds with smooth nonvanishing factors: the image is open and relatively closed
(graph limits of boundary type), and ratio coordinates with `normalratio` (L1) give
smoothness up to the boundary; reverse the roles for the inverse. -/
def match_boundary_smoothStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    {g : Metric n M} {g' : Metric n N} {Γ : Set M} {Δ : Set N} {ι : M → N}
    {A : Form n M} {A' : Form n N} {q : M → ℂ} {q' : N → ℂ}
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {G₁ : M × M → ℂ} {G₂ : N × N → ℂ}
    (h₁ : IsGreen S.g₁ S.μ₁ S.A₁ S.q₁ G₁) (h₂ : IsGreen S.g₂ S.μ₂ S.A₂ S.q₂ G₂)
    (hcap : ∀ᵐ z ∂(S.μ₁.prod S.μ₁).restrict (S.c₁.E ×ˢ S.c₁.E),
      G₁ z = G₂ (S.θ z.1, S.θ z.2))
    {Φ : M → N} {a b : M → ℂ} (hm : MatchOn S ((J).interior M) Φ a b),
    ∃ (Φ' : M ≃ₘ⟮J, J⟯ N) (a' b' : M → ℂ), EqOn Φ' Φ ((J).interior M) ∧
      EqOn a' a ((J).interior M) ∧ EqOn b' b ((J).interior M) ∧
      ContMDiff J Cc ∞ a' ∧ ContMDiff J Cc ∞ b' ∧ ∀ x, a' x ≠ 0 ∧ b' x ≠ 0

variable (n M) in
/-- N8 (cited: boundary unique continuation). Zero Cauchy data on an open boundary patch
force a solution to vanish. -/
def boundary_ucpStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M} (hμ : MetricVolume g μ)
    {A : Form n M} (hA : SmoothForm A) {q : M → ℂ} (hq : MemLp q ⊤ μ)
    {Γ' : Set M} (hΓ' : Patch n Γ') {u : M → ℂ} {Du : Form n M}
    (hu : H2Sol g μ A q ((J).boundary M \ Γ') u Du)
    (hN : ∀ a : M → ℂ, TestTrace n Γ' a → greenPair g μ A q u Du a = 0),
    u =ᵐ[μ] 0

variable (n M) in
/-- N9 (TeX 2105–2108). Point evaluations at distinct points of `Γ` are independent on the
admissible traces (no invertibility assumed). -/
def admissible_point_independenceStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M],
  ∀ {g : Metric n M} {μ : Measure M}
    (hμ : MetricVolume g μ) {A : Form n M} (hA : SmoothForm A) {q : M → ℂ}
    (hq : MemLp q ⊤ μ) {Γ : Set M} (hΓ : Patch n Γ) (s : Finset M) (hs : ↑s ⊆ Γ)
    (val : M → ℂ),
    ∃ u Du h, SolutionWithTrace g μ Γ A q u Du h ∧ ∀ p ∈ s, h p = val p

variable (n M N) in
/-- N10 (densitygauge ⇔ gauge_eq, TeX 203–212, and cap removal TeX 2086–2115). A match on
the whole interior, extended to the boundary, gives the gauges of the contract. -/
def gauges_of_matchStmt : Prop :=
  ∀ [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N],
  ∀ (hn : 3 ≤ n)
    (g : Metric n M) (g' : Metric n N) (μ : Measure M) (ν : Measure N)
    (hμ : MetricVolume g μ) (hν : MetricVolume g' ν)
    (Γ : Set M) (Δ : Set N) (hΓ : Patch n Γ) (hΔ : Patch n Δ)
    (ι : M → N) (hι : PatchMap n Γ Δ ι)
    (A : Form n M) (A' : Form n N) (hA : SmoothForm A) (hA' : SmoothForm A')
    (q : M → ℂ) (q' : N → ℂ)
    (hq : ContMDiff J Cc ∞ q) (hq' : ContMDiff J Cc ∞ q')
    (hD : DataInclusion g g' μ ν Γ Δ ι A A' q q')
    (S : PreEnlarged n g g' Γ Δ ι A A' q q') {Φ : M → N} {a b : M → ℂ}
    (hm : MatchOn S ((J).interior M) Φ a b) (Φ' : M ≃ₘ⟮J, J⟯ N) (a' b' : M → ℂ)
    (hΦ' : EqOn Φ' Φ ((J).interior M)) (ha' : EqOn a' a ((J).interior M))
    (hb' : EqOn b' b ((J).interior M)) (hs : ContMDiff J Cc ∞ a' ∧ ContMDiff J Cc ∞ b')
    (h0 : ∀ x, a' x ≠ 0 ∧ b' x ≠ 0),
    Gauges g g' Γ ι A A' q q'

end Nonlinear

end LocalCalderon.Global
