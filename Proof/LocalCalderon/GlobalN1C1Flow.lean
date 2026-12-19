module

public import Proof.LocalCalderon.CollarD1FlowEikonal
import Mathlib

/-!
# N1.C1: Euclidean boundary normal flow

For a smooth symmetric invertible matrix field `G` near a face point `y₀` of `{y 0 = 0}` with
`(G y₀)⁻¹ 0 0 > 0`, the cut-off Hamiltonian flow of `½ G⁻¹(p,p)` started from the face with the
normalized conormal gives a smooth local diffeomorphism `Ψ` of a ball about `y₀` which is the
identity on the face, preserves the sign of `y 0`, and satisfies the Gauss lemma
`G(∂₀Ψ, dΨ u) = u 0` (`euclid_normal_chart`).
-/

@[expose] public section
noncomputable section
namespace LocalCalderon.GlobalN1.C1
open Set Filter Topology Metric
open scoped ContDiff NNReal
open LocalCalderon.Thm21.Geom.Construct

/-- A smooth function on an open set agrees, on an open neighbourhood of a compact subset, with a
globally smooth function; on the same neighbourhood a compactly supported smooth cutoff is one. -/
theorem exists_cutoff_pair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → ℝ} {U : Set X} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ (H φ : X → ℝ) (O : Set X), ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ (∀ q ∈ O, H q = f q) ∧ (∀ q ∈ O, φ q = 1) := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (by linarith) K)
  have hts : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hsupp]; exact closure_thickening_subset_cthickening δ K
  have hcpt : HasCompactSupport χ :=
    IsCompact.of_isClosed_subset (hK.cthickening) (isClosed_tsupport _) hts
  have hO1 : ∀ q ∈ thickening (δ / 2) K, χ q = 1 := fun q hq =>
    (hone q).1 (thickening_subset_cthickening _ _ hq)
  refine ⟨fun x => χ x • f x, χ, thickening (δ / 2) K,
    contDiff_smul_of_tsupport hU hf hχ (hts.trans hsub), hχ, hcpt, isOpen_thickening,
    self_subset_thickening (by linarith) K, ?_, ?_, hO1⟩
  · exact (thickening_subset_cthickening _ _).trans ((cthickening_mono (by linarith) K).trans hsub)
  · intro q hq; simp [hO1 q hq]

variable {n : ℕ}

/-- The Hamiltonian of an inverse metric, without weight. -/
abbrev ham (G : E n → Matrix (Fin n) (Fin n) ℝ) [NeZero n] : CollarPhase n → ℝ :=
  collarMetricHamiltonian G 0 0

theorem ham_apply [NeZero n] (G : E n → Matrix (Fin n) (Fin n) ℝ) (q : CollarPhase n) :
    ham G q = (1 / 2) * ∑ i, ∑ j, (G (q.2.2 • q.1))⁻¹ i j * q.2.1 i * q.2.1 j := by
  simp [ham, collarMetricHamiltonian]

/-- Momentum derivative of the metric Hamiltonian for a symmetric inverse. -/
theorem ham_momentum_deriv [NeZero n] (G : E n → Matrix (Fin n) (Fin n) ℝ) (q : CollarPhase n)
    (hs : ∀ i j, (G (q.2.2 • q.1))⁻¹ i j = (G (q.2.2 • q.1))⁻¹ j i)
    (hd : DifferentiableAt ℝ (ham G) q) (v : E n) :
    fderiv ℝ (ham G) q (collarPhaseP n v) =
      ∑ i, ∑ j, (G (q.2.2 • q.1))⁻¹ i j * v i * q.2.1 j := by
  rcases q with ⟨x, p, lam⟩
  set A := (G (lam • x))⁻¹
  have hcurve : HasDerivAt (fun s : ℝ => ((x, p + s • v, lam) : CollarPhase n))
      (collarPhaseP n v) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).prodMk
      ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).prodMk (hasDerivAt_const (0 : ℝ) lam))
    simpa [collarPhaseP] using h
  have h1 := (by simpa using hd.hasFDerivAt : HasFDerivAt (ham G) (fderiv ℝ (ham G) (x, p, lam))
    (x, p + (0 : ℝ) • v, lam)).comp_hasDerivAt (0 : ℝ) hcurve
  have hpoly : ∀ s : ℝ, ham G (x, p + s • v, lam) =
      (1 / 2) * ∑ i, ∑ j, A i j * (p i + s * v i) * (p j + s * v j) := by
    intro s; rw [ham_apply]; simp [A]
  have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * ∑ i, ∑ j, A i j * (p i + s * v i) * (p j + s * v j))
      ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * ((v i) * (p j + 0 * v j) + (p i + 0 * v i) * v j)) 0 := by
    apply HasDerivAt.const_mul
    apply HasDerivAt.fun_sum; intro i _
    apply HasDerivAt.fun_sum; intro j _
    have hi : HasDerivAt (fun s : ℝ => p i + s * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    have hj : HasDerivAt (fun s : ℝ => p j + s * v j) (v j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (p j)
    have := (hi.const_mul (A i j)).mul hj
    convert this using 1; ring
  have hfun : (fun s : ℝ => ham G (x, p + s • v, lam)) =
      fun s : ℝ => (1 / 2 : ℝ) * ∑ i, ∑ j, A i j * (p i + s * v i) * (p j + s * v j) :=
    funext hpoly
  change HasDerivAt (fun s : ℝ => ham G (x, p + s • v, lam)) _ 0 at h1
  rw [hfun] at h1
  rw [h1.unique h2]
  simp only [zero_mul, add_zero]
  have hsw : ∑ i, ∑ j, A i j * (p i * v j) = ∑ i, ∑ j, A i j * v i * p j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]; ring
  have : ∑ i, ∑ j, A i j * (v i * p j + p i * v j) =
      ∑ i, ∑ j, A i j * v i * p j + ∑ i, ∑ j, A i j * (p i * v j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [this, hsw]; ring

/-- Position velocity of the cut-off Hamiltonian field where it is the metric one. -/
theorem field_position [NeZero n] (G : E n → Matrix (Fin n) (Fin n) ℝ) (H φ : CollarPhase n → ℝ)
    (O : Set (CollarPhase n)) (hO : IsOpen O) (hEq : ∀ q ∈ O, H q = ham G q)
    (hφO : ∀ q ∈ O, φ q = 1) (hH : ContDiff ℝ ∞ H) (q : CollarPhase n) (hq : q ∈ O)
    (hs : ∀ i j, (G (q.2.2 • q.1))⁻¹ i j = (G (q.2.2 • q.1))⁻¹ j i) (a : Fin n) :
    (collarHamiltonianField (collarPhaseJ n) H φ q).1 a =
      ∑ j, (G (q.2.2 • q.1))⁻¹ a j * q.2.1 j := by
  have he : H =ᶠ[𝓝 q] ham G := by
    filter_upwards [hO.mem_nhds hq] with z hz
    exact hEq z hz
  have hd : DifferentiableAt ℝ (ham G) q :=
    (hH.differentiable (by simp) q).congr_of_eventuallyEq he.symm
  have hf := he.fderiv_eq (𝕜 := ℝ)
  simp only [collarHamiltonianField, hφO q hq, one_smul]
  have h1 : (collarPhaseJ n (fderiv ℝ H q)).1 a =
      inner ℝ (axis a : E n) (collarPhaseJ n (fderiv ℝ H q)).1 := by
    simp [axis, EuclideanSpace.inner_single_left]
  rw [h1, collarPhaseJ_position_pairing, hf, ham_momentum_deriv G q hs hd]
  simp [axis]

end LocalCalderon.GlobalN1.C1

namespace LocalCalderon.GlobalN1.C1
open Set Filter Topology Metric
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21.Geom.Construct

variable {n : ℕ} [NeZero n]

/-- The phase-space domain over `Ω` (with the frozen dilation parameter). -/
def phaseDom (Ω : Set (E n)) : Set (CollarPhase n) := {q | q.2.2 • q.1 ∈ Ω}

theorem isOpen_phaseDom {Ω : Set (E n)} (hΩ : IsOpen Ω) : IsOpen (phaseDom Ω) :=
  hΩ.preimage (by fun_prop)

theorem ham_contDiffOn (G : E n → Matrix (Fin n) (Fin n) ℝ) {Ω : Set (E n)}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) Ω) (hdet : ∀ y ∈ Ω, (G y).det ≠ 0) :
    ContDiffOn ℝ ∞ (ham G) (phaseDom Ω) := by
  have hf : ContDiff ℝ ∞ (fun q : CollarPhase n => q.2.2 • q.1) := by fun_prop
  refine collarMetricHamiltonian_smooth G 0 0 (fun i j => ?_) (fun q hq => hdet _ hq)
  exact (hG i j).comp hf.contDiffOn (fun q hq => hq)

/-- Cut-off Hamiltonian data for the metric field `G` over `Ω`. -/
structure FlowSetup (G : E n → Matrix (Fin n) (Fin n) ℝ) (Ω : Set (E n)) where
  H : CollarPhase n → ℝ
  φ : CollarPhase n → ℝ
  O : Set (CollarPhase n)
  K : ℝ≥0
  hH : ContDiff ℝ ∞ H
  hφ : ContDiff ℝ ∞ φ
  hc : HasCompactSupport φ
  hO : IsOpen O
  hOΩ : O ⊆ phaseDom Ω
  hEq : ∀ q ∈ O, H q = ham G q
  hφO : ∀ q ∈ O, φ q = 1
  hK : LipschitzWith K (collarHamiltonianField (collarPhaseJ n) H φ)

variable {G : E n → Matrix (Fin n) (Fin n) ℝ} {Ω : Set (E n)}

namespace FlowSetup

/-- The cut-off Hamiltonian field. -/
abbrev W (S : FlowSetup G Ω) : CollarPhase n → CollarPhase n :=
  collarHamiltonianField (collarPhaseJ n) S.H S.φ

/-- The flow. -/
abbrev flow (S : FlowSetup G Ω) (q : CollarPhase n) (t : ℝ) : CollarPhase n :=
  ODE.globalSolution S.W S.hK q t

/-- Raw (unnormalized) initial data over a point of the face. -/
abbrev raw (y : E n) : CollarPhase n := (collarSurface 0 0 y, collarConormal 0 0 y, 1)

/-- Normalized initial data. -/
abbrev init (G : E n → Matrix (Fin n) (Fin n) ℝ) (y : E n) : CollarPhase n :=
  collarInitialPhase G 0 0 0 (y, 1)

/-- The normal-flow map: start on the face at the tangential part of `y`, flow for time `y 0`. -/
def Ψ (S : FlowSetup G Ω) (y : E n) : E n :=
  (collarCharacteristic G 0 0 0 S.W S.hK (y, 1)).1

theorem hW (S : FlowSetup G Ω) : ContDiff ℝ ∞ S.W :=
  (collarHamiltonianField_properties _ (collarPhaseJ_skew n) S.H S.hH S.φ S.hφ S.hc).1

theorem Ψ_eq (S : FlowSetup G Ω) (y : E n) :
    S.Ψ y = (S.flow (init G y) (y 0)).1 := rfl

/-- Good points: the raw and normalized data lie in `O`, and the flow stays there for `|t| < η`. -/
def Good (S : FlowSetup G Ω) (η : ℝ) (y : E n) : Prop :=
  raw y ∈ S.O ∧ 0 < ham G (raw y) ∧ init G y ∈ S.O ∧ |y 0| < η ∧
    ∀ t : ℝ, |t| < η → S.flow (init G y) t ∈ S.O

end FlowSetup

theorem collarSurface_zero (y : E n) : collarSurface 0 0 y = y - y 0 • axis 0 := by
  simp [collarSurface, collarTangential]

theorem collarConormal_zero (y : E n) : collarConormal 0 0 y = axis 0 := by
  simp [collarConormal]

/-- Existence of a cut-off setup whose good region contains the data over `y₀`. -/
theorem exists_flowSetup (hΩ : IsOpen Ω) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) Ω)
    (hdet : ∀ y ∈ Ω, (G y).det ≠ 0) {y₀ : E n} (hy₀ : y₀ ∈ Ω) (h0 : y₀ 0 = 0) :
    ∃ S : FlowSetup G Ω, FlowSetup.raw y₀ ∈ S.O ∧ FlowSetup.init G y₀ ∈ S.O := by
  have hs : collarSurface 0 0 y₀ = y₀ := by simp [collarSurface_zero, h0]
  have hK : IsCompact ({FlowSetup.raw y₀, FlowSetup.init G y₀} : Set (CollarPhase n)) :=
    (Set.toFinite _).isCompact
  have hKU : ({FlowSetup.raw y₀, FlowSetup.init G y₀} : Set (CollarPhase n)) ⊆ phaseDom Ω := by
    intro q hq
    rcases hq with rfl | rfl
    · simp [phaseDom, FlowSetup.raw, hs, hy₀]
    · simp [phaseDom, FlowSetup.init, collarInitialPhase, hs, hy₀]
  obtain ⟨H, φ, O, hH, hφ, hc, hO, hKO, hOU, hEq, hφO⟩ :=
    exists_cutoff_pair (isOpen_phaseDom hΩ) (ham_contDiffOn G hG hdet) hK hKU
  obtain ⟨-, ⟨K, hKl⟩, -⟩ :=
    collarHamiltonianField_properties _ (collarPhaseJ_skew n) H hH φ hφ hc
  exact ⟨⟨H, φ, O, K, hH, hφ, hc, hO, hOU, hEq, hφO, hKl⟩, hKO (by simp), hKO (by simp)⟩


namespace FlowSetup

variable (S : FlowSetup G Ω)

theorem ham_contDiffAt {q : CollarPhase n} (hq : q ∈ S.O) : ContDiffAt ℝ ∞ (ham G) q := by
  have he : S.H =ᶠ[𝓝 q] ham G := by
    filter_upwards [S.hO.mem_nhds hq] with z hz
    exact S.hEq z hz
  exact S.hH.contDiffAt.congr_of_eventuallyEq he.symm

theorem init_contDiffAt {y : E n} (hr : raw y ∈ S.O) (hp : 0 < ham G (raw y)) :
    ContDiffAt ℝ ∞ (fun z : E n => init G z) y := by
  have h := collarInitialPhase_smoothAt G 0 0 0 (y, 1) (S.ham_contDiffAt hr) hp
  exact h.comp y ((contDiffAt_id).prodMk contDiffAt_const)

theorem good_eventually {y₀ : E n} (h0 : y₀ 0 = 0) (hr : raw y₀ ∈ S.O)
    (hp : 0 < ham G (raw y₀)) (hi : init G y₀ ∈ S.O) :
    ∃ η > 0, ∀ᶠ y in 𝓝 y₀, S.Good η y := by
  have hFev := collar_flow_eventually_in _ S.hK S.hW S.hO hi
  obtain ⟨η, hη, hFη⟩ := Metric.eventually_nhds_iff.mp hFev
  refine ⟨η, hη, ?_⟩
  have hR : Continuous (fun y : E n => raw y) := by
    unfold raw
    exact ((collarSurface_smooth 0 0).continuous).prodMk
      (((collarConormal_smooth 0 0).continuous).prodMk continuous_const)
  have hRO : ∀ᶠ y in 𝓝 y₀, raw y ∈ S.O := hR.continuousAt.eventually (S.hO.mem_nhds hr)
  have hHp : ∀ᶠ y in 𝓝 y₀, 0 < ham G (raw y) :=
    ((S.ham_contDiffAt hr).continuousAt.comp (f := fun y : E n => raw y) hR.continuousAt).eventually
      (lt_mem_nhds hp)
  have hic := (S.init_contDiffAt hr hp).continuousAt
  have hIO : ∀ᶠ y in 𝓝 y₀, init G y ∈ S.O := hic.eventually (S.hO.mem_nhds hi)
  have hT : ∀ᶠ y in 𝓝 y₀, |y 0| < η := by
    have hc : Continuous (fun y : E n => |y 0|) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa [h0] using hη)
  have hD : ∀ᶠ y in 𝓝 y₀, dist (init G y) (init G y₀) < η :=
    hic.eventually (Metric.ball_mem_nhds _ hη)
  filter_upwards [hRO, hHp, hIO, hT, hD] with y h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, h4, fun t ht => ?_⟩
  refine hFη (y := (init G y, t)) ?_
  rw [Prod.dist_eq]
  refine max_lt h5 ?_
  simpa [Real.dist_eq] using ht

end FlowSetup


/-- The quadratic pairing `vᵀ A w`. -/
def gq (A : Matrix (Fin n) (Fin n) ℝ) (v w : E n) : ℝ := ∑ a, ∑ b, A a b * v a * w b

theorem gauss_alg (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (hsym : ∀ a b, A a b = A b a) (P v w : E n) (hv : ∀ a, v a = ∑ j, A⁻¹ a j * P j) :
    gq A v w = ∑ b, P b * w b := by
  have hvec : (fun a => v a) = A⁻¹ *ᵥ (fun j => P j) := by
    funext a; rw [hv a]; simp [Matrix.mulVec, dotProduct]
  have hcol : ∀ b, ∑ a, A a b * v a = P b := by
    intro b
    have h1 : ∑ a, A a b * v a = (A *ᵥ (fun a => v a)) b := by
      simp [Matrix.mulVec, dotProduct, hsym b]
    rw [h1, hvec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  unfold gq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hcol b, Finset.sum_mul]

theorem inner_eq_sum (P w : E n) : inner ℝ P w = ∑ b, P b * w b := by
  simp [PiLp.inner_apply, mul_comm]

theorem collarInitialPhase_vert (y : E n) (s lam : ℝ) :
    collarInitialPhase G 0 0 0 (y + s • axis 0, lam) = collarInitialPhase G 0 0 0 (y, lam) := by
  have hs : collarSurface 0 0 (y + s • axis 0) = collarSurface 0 0 y := by
    rw [collarSurface_zero, collarSurface_zero]
    have : (y + s • axis 0 : E n) 0 = y 0 + s := by simp [axis]
    rw [this, add_smul]; abel
  simp only [collarInitialPhase, hs, collarConormal_zero]

namespace FlowSetup

variable (S : FlowSetup G Ω)

theorem fderiv_init_vert {y : E n} (hr : raw y ∈ S.O) (hp : 0 < ham G (raw y)) :
    fderiv ℝ (collarInitialPhase G 0 0 0) (y, 1) (axis 0, 0) = 0 := by
  have hd := (collarInitialPhase_smoothAt G 0 0 0 (y, 1) (S.ham_contDiffAt hr) hp).differentiableAt
    (by simp)
  have hl : HasDerivAt (fun s : ℝ => ((y, (1 : ℝ)) + s • ((axis 0 : E n), (0 : ℝ))))
      ((axis 0 : E n), (0 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((axis 0 : E n), (0 : ℝ))).const_add (y, (1 : ℝ))
  have h1 := (by simpa using hd.hasFDerivAt :
    HasFDerivAt (collarInitialPhase G 0 0 0) (fderiv ℝ (collarInitialPhase G 0 0 0) (y, 1))
      ((y, (1 : ℝ)) + (0 : ℝ) • ((axis 0 : E n), (0 : ℝ)))).comp_hasDerivAt (0 : ℝ) hl
  have hconst : (collarInitialPhase G 0 0 0 ∘
      fun s : ℝ => ((y, (1 : ℝ)) + s • ((axis 0 : E n), (0 : ℝ)))) =
      fun _ => collarInitialPhase G 0 0 0 (y, 1) := by
    funext s
    simp only [Function.comp, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
    exact collarInitialPhase_vert y s 1
  rw [hconst] at h1
  exact h1.unique (hasDerivAt_const _ _)


theorem char_contDiffAt {η : ℝ} {y : E n} (hg : S.Good η y) :
    ContDiffAt ℝ ∞ (collarCharacteristic G 0 0 0 S.W S.hK) (y, 1) :=
  collarCharacteristic_smoothAt G 0 0 0 S.W S.hK S.hW (y, 1) (S.ham_contDiffAt hg.1) hg.2.1

theorem Ψ_contDiffAt {η : ℝ} {y : E n} (hg : S.Good η y) : ContDiffAt ℝ ∞ S.Ψ y := by
  have h := (S.char_contDiffAt hg).comp y ((contDiffAt_id).prodMk contDiffAt_const)
  exact contDiffAt_fst.comp y h

theorem fderiv_Ψ {η : ℝ} {y : E n} (hg : S.Good η y) (u : E n) :
    fderiv ℝ S.Ψ y u = (fderiv ℝ (collarCharacteristic G 0 0 0 S.W S.hK) (y, 1) (u, 0)).1 := by
  have hd := ((S.char_contDiffAt hg).differentiableAt (by simp)).hasFDerivAt
  have hl : HasFDerivAt (fun z : E n => (z, (1 : ℝ)))
      (ContinuousLinearMap.inl ℝ (E n) ℝ) y := (hasFDerivAt_id y).prodMk (hasFDerivAt_const _ _)
  have h := (ContinuousLinearMap.fst ℝ (E n) ℝ).hasFDerivAt.comp y (hd.comp y hl)
  have h' : HasFDerivAt S.Ψ ((ContinuousLinearMap.fst ℝ (E n) ℝ).comp
      ((fderiv ℝ (collarCharacteristic G 0 0 0 S.W S.hK) (y, 1)).comp
        (ContinuousLinearMap.inl ℝ (E n) ℝ))) y := h
  rw [h'.fderiv]
  rfl

theorem time_eq (y : E n) : collarInitialTime 0 (y, (1 : ℝ)) = y 0 := by
  simp [collarInitialTime]

theorem momentum_pairing {η : ℝ} {y : E n} (hg : S.Good η y) (u : E n) :
    inner ℝ (S.flow (init G y) (y 0)).2.1 (fderiv ℝ S.Ψ y u) = u 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have hη : 0 < η := lt_of_le_of_lt (abs_nonneg _) h4
  have hpath : ∀ t ∈ Ioo (-η) η, S.flow (init G y) t ∈ S.O :=
    fun t ht => h5 t (abs_lt.mpr ⟨ht.1, ht.2⟩)
  have hM : ContDiffOn ℝ ∞ (collarMetricHamiltonian G 0 0) S.O :=
    fun q hq => (S.ham_contDiffAt hq).contDiffWithinAt
  have ht : collarInitialTime 0 (y, (1 : ℝ)) ∈ Ioo (-η) η := by
    rw [time_eq]; exact ⟨(abs_lt.mp h4).1, (abs_lt.mp h4).2⟩
  have h := collarCharacteristic_momentum_pairing G 0 0 0 S.H S.hH S.φ S.hφ S.hc S.hK S.O S.hO
    hM S.hEq S.hφO (y, 1) u h1 h3 h2 (Ioo (-η) η) isOpen_Ioo isPreconnected_Ioo
    ⟨by linarith, hη⟩ hpath ht
  rw [S.fderiv_Ψ ⟨h1, h2, h3, h4, h5⟩ u]
  simpa [time_eq] using h

theorem velocity {η : ℝ} {y : E n} (hg : S.Good η y) :
    fderiv ℝ S.Ψ y (axis 0) = (S.W (S.flow (init G y) (y 0))).1 := by
  rw [S.fderiv_Ψ hg]
  have hi := collarInitialPhase_smoothAt G 0 0 0 (y, 1) (S.ham_contDiffAt hg.1) hg.2.1
  have hd := collar_characteristic_fderiv_general S.W S.hK S.hW (collarInitialPhase G 0 0 0)
    (fderiv ℝ (collarInitialPhase G 0 0 0) (y, 1)) (collarPhaseProjection n)
    (collarInitialTime 0) (y, 1) ((axis 0 : E n), 0) (hi.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (collarCharacteristic G 0 0 0 S.W S.hK) (y, 1) ((axis 0 : E n), 0) = _ at hd
  rw [hd, S.fderiv_init_vert hg.1 hg.2.1]
  have h0 : ((0 : CollarPhase n), (0 : ℝ)) = 0 := rfl
  simp [h0, collarInitialTime, collarPhaseProjection, axis]

theorem flow_mem {η : ℝ} {y : E n} (hg : S.Good η y) : S.flow (init G y) (y 0) ∈ S.O :=
  hg.2.2.2.2 _ hg.2.2.2.1

theorem flow_param (y : E n) (t : ℝ) : (S.flow (init G y) t).2.2 = 1 := by
  rw [collarPhaseFlow_parameter]
  simp [collarInitialPhase]

theorem flow_fst (y : E n) : (S.flow (init G y) (y 0)).1 = S.Ψ y := by
  simp [Ψ, collarCharacteristic, collarPhaseProjection, time_eq]

theorem Ψ_mem {η : ℝ} {y : E n} (hg : S.Good η y) : S.Ψ y ∈ Ω := by
  have h := S.hOΩ (S.flow_mem hg)
  simp only [phaseDom, mem_ofPred_eq, S.flow_param, one_smul, S.flow_fst] at h
  exact h

/-- Gauss lemma: `g(∂_t Ψ, dΨ u) = u 0`. -/
theorem gauss (hsymm : ∀ x ∈ Ω, ∀ i j, G x i j = G x j i)
    (hdet : ∀ x ∈ Ω, (G x).det ≠ 0) {η : ℝ} {y : E n} (hg : S.Good η y) (u : E n) :
    gq (G (S.Ψ y)) (fderiv ℝ S.Ψ y (axis 0)) (fderiv ℝ S.Ψ y u) = u 0 := by
  set q := S.flow (init G y) (y 0) with hq
  have hx : q.2.2 • q.1 = S.Ψ y := by rw [hq, S.flow_param, one_smul, S.flow_fst]
  have hΩ := S.Ψ_mem hg
  have hinvs : ∀ i j, (G (q.2.2 • q.1))⁻¹ i j = (G (q.2.2 • q.1))⁻¹ j i := by
    intro i j
    rw [hx]
    have hT : (G (S.Ψ y))ᵀ = G (S.Ψ y) := by ext a b; exact hsymm _ hΩ b a
    have := congrArg (fun A => A i j) (Matrix.transpose_nonsing_inv (G (S.Ψ y)))
    simp only [hT, Matrix.transpose_apply] at this
    exact this.symm
  have hv : ∀ a, (fderiv ℝ S.Ψ y (axis 0)) a = ∑ j, (G (S.Ψ y))⁻¹ a j * q.2.1 j := by
    intro a
    rw [S.velocity hg, field_position G S.H S.φ S.O S.hO S.hEq S.hφO S.hH q (S.flow_mem hg) hinvs a,
      hx]
  rw [gauss_alg _ (isUnit_iff_ne_zero.mpr (hdet _ hΩ)) (hsymm _ hΩ) q.2.1 _ _ hv,
    ← inner_eq_sum, S.momentum_pairing hg u]

theorem Ψ_face (y : E n) (hy : y 0 = 0) : S.Ψ y = y := by
  have h := collarCharacteristic_on_surface G 0 0 0 S.W S.hK y 1 hy
  simp only [Ψ, h, collarSurface_zero, hy, zero_smul, sub_zero]

end FlowSetup


omit [NeZero n] in
theorem norm_tangential_le' (y : E n) (vert : Fin n) :
    ‖collarTangential vert y‖ ≤ ‖y‖ := by
  have h1 : ‖collarTangential vert y‖ ^ 2 + (y vert) ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have : ∀ i, (collarTangential vert y i) ^ 2 = y i ^ 2 - (if i = vert then y i ^ 2 else 0) := by
      intro i; by_cases h : i = vert
      · subst h; simp [collarTangential, axis]
      · simp [collarTangential, axis, h]
    simp [this, Finset.sum_sub_distrib]
  have : ‖collarTangential vert y‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [sq_nonneg (y vert)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

theorem tangential_mem_ball {y₀ y : E n} {ρ : ℝ} (h0 : y₀ 0 = 0) (hy : y ∈ ball y₀ ρ) :
    y - y 0 • axis 0 ∈ ball y₀ ρ := by
  rw [mem_ball, dist_eq_norm] at hy ⊢
  have he : y - y 0 • axis 0 - y₀ = collarTangential 0 (y - y₀) := by
    simp only [collarTangential, PiLp.sub_apply, h0, sub_zero]; abel
  rw [he]
  exact lt_of_le_of_lt (norm_tangential_le' _ 0) hy

theorem seg_mem_ball {y₀ y : E n} {ρ : ℝ} (h0 : y₀ 0 = 0) (hy : y ∈ ball y₀ ρ) {s : ℝ}
    (hs : s / y 0 ∈ Icc (0 : ℝ) 1) (hy0 : y 0 ≠ 0) :
    y - y 0 • axis 0 + s • axis 0 ∈ ball y₀ ρ := by
  have h := (convex_ball y₀ ρ).add_smul_sub_mem (tangential_mem_ball h0 hy) hy hs
  have he : y - y 0 • axis 0 + (s / y 0) • (y - (y - y 0 • axis 0)) =
      y - y 0 • axis 0 + s • axis 0 := by
    rw [sub_sub_cancel, smul_smul, div_mul_cancel₀ _ hy0]
  rwa [he] at h

/-- Sign transfer along the normal segments. -/
theorem sign_of_deriv_pos {Ψ : E n → E n} {y₀ : E n} {ρ : ℝ} (h0 : y₀ 0 = 0)
    (hface : ∀ y : E n, y 0 = 0 → Ψ y = y)
    (hd : ∀ y ∈ ball y₀ ρ, DifferentiableAt ℝ Ψ y)
    (hpos : ∀ y ∈ ball y₀ ρ, 0 < fderiv ℝ Ψ y (axis 0) 0) {y : E n} (hy : y ∈ ball y₀ ρ) :
    (0 < y 0 → 0 < Ψ y 0) ∧ (y 0 < 0 → Ψ y 0 < 0) := by
  set z := y - y 0 • axis 0 with hz
  have hz0 : z 0 = 0 := by simp [hz, axis]
  let h : ℝ → ℝ := fun s => Ψ (z + s • axis 0) 0
  have hder : ∀ s, z + s • axis 0 ∈ ball y₀ ρ →
      HasDerivAt h (fderiv ℝ Ψ (z + s • axis 0) (axis 0) 0) s := by
    intro s hs
    have hl : HasDerivAt (fun s : ℝ => z + s • (axis 0 : E n)) (axis 0) s := by
      simpa using ((hasDerivAt_id s).smul_const (axis 0 : E n)).const_add z
    have := (EuclideanSpace.proj (0 : Fin n)).hasFDerivAt.comp_hasDerivAt s
      ((hd _ hs).hasFDerivAt.comp_hasDerivAt s hl)
    exact this
  have hh0 : h 0 = 0 := by simp [h, hface z hz0, hz0]
  have hhy : h (y 0) = Ψ y 0 := by simp [h, hz]
  constructor
  · intro hp
    have hmem : ∀ s ∈ Icc 0 (y 0), z + s • axis 0 ∈ ball y₀ ρ := fun s hs =>
      seg_mem_ball h0 hy ⟨div_nonneg hs.1 hp.le, (div_le_one hp).mpr hs.2⟩ hp.ne'
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope h _ hp
      (fun s hs => (hder s (hmem s hs)).continuousAt.continuousWithinAt)
      (fun s hs => hder s (hmem s (Ioo_subset_Icc_self hs)))
    have hpc := hpos _ (hmem c (Ioo_subset_Icc_self hc))
    rw [hcd, hh0, hhy, sub_zero, sub_zero] at hpc
    exact (div_pos_iff_of_pos_right hp).mp hpc
  · intro hn
    have hmem : ∀ s ∈ Icc (y 0) 0, z + s • axis 0 ∈ ball y₀ ρ := fun s hs =>
      seg_mem_ball h0 hy ⟨div_nonneg_of_nonpos hs.2 hn.le, (div_le_one_of_neg hn).mpr hs.1⟩ hn.ne
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope h _ hn
      (fun s hs => (hder s (hmem s hs)).continuousAt.continuousWithinAt)
      (fun s hs => hder s (hmem s (Ioo_subset_Icc_self hs)))
    have hpc := hpos _ (hmem c (Ioo_subset_Icc_self hc))
    rw [hcd, hh0, hhy] at hpc
    have hd' : 0 < 0 - y 0 := by linarith
    have := (div_pos_iff_of_pos_right hd').mp hpc
    linarith


/-- **Euclidean boundary normal chart.** For a smooth symmetric invertible matrix field `G` on an
open set `Ω`, with `G⁻¹₀₀ > 0` at a face point `y₀`, the normal flow from the face `{y 0 = 0}`
gives a smooth local diffeomorphism `Ψ` of a ball around `y₀`, equal to the identity on the face,
preserving the sign of the normal coordinate, with `G(∂₀Ψ, dΨ u) = u 0` (Gauss lemma). -/
theorem euclid_normal_chart (hΩ : IsOpen Ω) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) Ω)
    (hsymm : ∀ x ∈ Ω, ∀ i j, G x i j = G x j i) (hdet : ∀ x ∈ Ω, (G x).det ≠ 0)
    {y₀ : E n} (hy₀ : y₀ ∈ Ω) (h0 : y₀ 0 = 0) (hpos : 0 < (G y₀)⁻¹ 0 0)
    {N : Set (E n)} (hN : N ∈ 𝓝 y₀) :
    ∃ (ρ : ℝ) (Ψ Φ : E n → E n), 0 < ρ ∧ ContDiffOn ℝ ∞ Ψ (ball y₀ ρ) ∧
      IsOpen (Ψ '' ball y₀ ρ) ∧ ContDiffOn ℝ ∞ Φ (Ψ '' ball y₀ ρ) ∧
      (∀ y ∈ ball y₀ ρ, Φ (Ψ y) = y) ∧ Ψ '' ball y₀ ρ ⊆ N ∩ Ω ∧
      (∀ y : E n, y 0 = 0 → Ψ y = y) ∧
      (∀ y ∈ ball y₀ ρ, 0 < y 0 → 0 < Ψ y 0) ∧ (∀ y ∈ ball y₀ ρ, y 0 < 0 → Ψ y 0 < 0) ∧
      (∀ y ∈ ball y₀ ρ, ∀ u : E n,
        gq (G (Ψ y)) (fderiv ℝ Ψ y (axis 0)) (fderiv ℝ Ψ y u) = u 0) := by
  obtain ⟨S, hr, hi⟩ := exists_flowSetup hΩ hG hdet hy₀ h0
  have hs₀ : collarSurface 0 0 y₀ = y₀ := by simp [collarSurface_zero, h0]
  have hp : 0 < ham G (FlowSetup.raw y₀) := by
    rw [ham_apply]
    simp [hs₀, collarConormal_zero, axis]
    linarith
  obtain ⟨η, hη, hgood⟩ := S.good_eventually h0 hr hp hi
  have hg₀ := hgood.self_of_nhds
  have hΨ₀ : S.Ψ y₀ = y₀ := S.Ψ_face y₀ h0
  have hc₀ := S.Ψ_contDiffAt hg₀
  have hfaceD : ∀ u : E n, u 0 = 0 → fderiv ℝ S.Ψ y₀ u = u := by
    intro u hu
    have hl : HasDerivAt (fun s : ℝ => y₀ + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
    have h1 := (by simpa using (hc₀.differentiableAt (by simp)).hasFDerivAt :
      HasFDerivAt S.Ψ (fderiv ℝ S.Ψ y₀) (y₀ + (0 : ℝ) • u)).comp_hasDerivAt (0 : ℝ) hl
    have heq : (S.Ψ ∘ fun s : ℝ => y₀ + s • u) = fun s : ℝ => y₀ + s • u := by
      funext s
      exact S.Ψ_face _ (by simp [h0, hu])
    rw [heq] at h1
    exact h1.unique hl
  set ν := fderiv ℝ S.Ψ y₀ (axis 0) with hνdef
  have hν : 0 < ν 0 := by
    have hm := S.momentum_pairing hg₀ (axis 0)
    rw [h0, FlowSetup.flow, ODE.globalSolution_zero] at hm
    set c := (Real.sqrt (2 * ham G (FlowSetup.raw y₀)))⁻¹ with hc
    have hcpos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hP : (FlowSetup.init G y₀).2.1 = c • (axis 0 : E n) := by
      have : (FlowSetup.init G y₀).2.1 = c • collarConormal 0 0 y₀ := rfl
      rw [this, collarConormal_zero]
    rw [hP, real_inner_smul_left, inner_eq_sum] at hm
    have hsum : ∑ b, (axis 0 : E n) b * ν b = ν 0 := by simp [axis]
    rw [hsum] at hm
    have h1 : (axis 0 : E n) 0 = 1 := by simp [axis]
    rw [h1] at hm
    by_contra hcon
    push Not at hcon
    nlinarith
  have hL : ∀ u : E n, fderiv ℝ S.Ψ y₀ u = (u - u 0 • axis 0) + u 0 • ν := by
    intro u
    have hsplit : u = (u - u 0 • axis 0) + u 0 • axis 0 := by abel
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, hfaceD _ (by simp [axis])]
  have hinj : Function.Injective (fderiv ℝ S.Ψ y₀) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 := congrArg (fun v : E n => v 0) hu
    have ht0 : (u - u 0 • axis 0 : E n) 0 = 0 := by simp [axis]
    simp only [hL, PiLp.add_apply, ht0, zero_add, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at h1
    have hu0 : u 0 = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h hν.ne'
    rw [hfaceD u hu0] at hu
    exact hu
  let f' : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ S.Ψ y₀ : E n →ₗ[ℝ] E n) hinj).toContinuousLinearEquiv
  have hf' : (f' : E n →L[ℝ] E n) = fderiv ℝ S.Ψ y₀ := by ext u; rfl
  have hder : HasFDerivAt S.Ψ (f' : E n →L[ℝ] E n) y₀ := by
    rw [hf']; exact (hc₀.differentiableAt (by simp)).hasFDerivAt
  let e := hc₀.toOpenPartialHomeomorph S.Ψ hder (by simp)
  have he : (e : E n → E n) = S.Ψ := rfl
  have hsrc : y₀ ∈ e.source := hc₀.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hfdc : ContinuousAt (fderiv ℝ S.Ψ) y₀ :=
    (hc₀.fderiv_right (m := 1) (by simp)).continuousAt
  have hinv : ∀ᶠ y in 𝓝 y₀,
      fderiv ℝ S.Ψ y ∈ range ((↑) : (E n ≃L[ℝ] E n) → (E n →L[ℝ] E n)) :=
    hfdc.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨f', hf'⟩)
  have hposev : ∀ᶠ y in 𝓝 y₀, 0 < fderiv ℝ S.Ψ y (axis 0) 0 := by
    have hc : ContinuousAt (fun y => fderiv ℝ S.Ψ y (axis 0) 0) y₀ :=
      (EuclideanSpace.proj (0 : Fin n)).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (E n) (axis 0 : E n)).continuous.continuousAt.comp hfdc)
    exact hc.eventually (lt_mem_nhds hν)
  have hNev : ∀ᶠ y in 𝓝 y₀, S.Ψ y ∈ N :=
    hc₀.continuousAt.preimage_mem_nhds (by rwa [hΨ₀])
  have hsrcev : ∀ᶠ y in 𝓝 y₀, y ∈ e.source := e.open_source.mem_nhds hsrc
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hgood.and (hinv.and (hposev.and (hNev.and hsrcev))))
  refine ⟨ρ, S.Ψ, e.symm, hρ, fun y hy => (S.Ψ_contDiffAt (hball y hy).1).contDiffWithinAt,
    ?_, ?_, ?_, ?_, S.Ψ_face, ?_, ?_, ?_⟩
  · rw [← he]
    exact e.isOpen_image_of_subset_source isOpen_ball (fun y hy => (hball y hy).2.2.2.2)
  · rintro b ⟨y, hy, rfl⟩
    obtain ⟨hgy, ⟨g', hg'⟩, -, -, hsy⟩ := hball y hy
    have hbt : S.Ψ y ∈ e.target := by rw [← he]; exact e.map_source hsy
    have hls : e.symm (S.Ψ y) = y := by rw [← he]; exact e.left_inv hsy
    refine (e.contDiffAt_symm (f₀' := g') hbt ?_ ?_).contDiffWithinAt
    · rw [hls, he, hg']
      exact ((S.Ψ_contDiffAt hgy).differentiableAt (by simp)).hasFDerivAt
    · rw [hls, he]; exact S.Ψ_contDiffAt hgy
  · intro y hy
    rw [← he]; exact e.left_inv (hball y hy).2.2.2.2
  · rintro b ⟨y, hy, rfl⟩
    exact ⟨(hball y hy).2.2.2.1, S.Ψ_mem (hball y hy).1⟩
  · intro y hy
    exact (sign_of_deriv_pos h0 S.Ψ_face
      (fun z hz => (S.Ψ_contDiffAt (hball z hz).1).differentiableAt (by simp))
      (fun z hz => (hball z hz).2.2.1) hy).1
  · intro y hy
    exact (sign_of_deriv_pos h0 S.Ψ_face
      (fun z hz => (S.Ψ_contDiffAt (hball z hz).1).differentiableAt (by simp))
      (fun z hz => (hball z hz).2.2.1) hy).2
  · intro y hy u
    exact S.gauss hsymm hdet (hball y hy).1 u

end LocalCalderon.GlobalN1.C1
