module

public import Proof.LocalCalderon.GlobalG6ZeroExt
public import Proof.LocalCalderon.TransportZT
public import TauCeti.Analysis.PDE.Regularity.FlatBoundary
public import TauCeti.Analysis.PDE.DirichletProblem
import Mathlib

/-! **Euclidean core of G6.** A real weak solution of a divergence-form equation with smooth
positive-definite coefficients on a relatively open subset of the closed half-space, with zero
face trace, has locally `L²` weak second partials near every point (Tau Ceti's flat-boundary
`H²` theorem). -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G6
open Set MeasureTheory Filter TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n

/-- The bilinear-form integrand against a test function, coordinate-wise. -/
theorem matrixBilinearForm_coords (A : Matrix (Fin n) (Fin n) ℝ) (η ξ : E n) :
    TauCeti.PDE.matrixBilinearForm A η ξ = ∑ i, ∑ j, A i j * (η i * ξ j) := by
  rw [TauCeti.PDE.matrixBilinearForm_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem face_null_sets (y₀ : E n) (r : ℝ) :
    (ball y₀ r ∩ range J : Set (E n)) =ᵐ[volume] (ball y₀ r ∩ {y : E n | 0 < y 0}) := by
  filter_upwards [ae_ne_face (n := n)] with x hx
  change x ∈ ball y₀ r ∩ range J ↔ x ∈ ball y₀ r ∩ {y : E n | 0 < y 0}
  rw [mem_inter_iff, mem_inter_iff, mem_range_iff]
  change _ ↔ _ ∧ 0 < x 0
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_ne h2 (Ne.symm hx)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2.le⟩

open TauCeti TauCeti.PDE in
/-- **Euclidean core (P3).** Local `H²` near a point of `T = O ∩ range J` for a real weak
solution of `-∂ᵢ(aᵢⱼ ∂ⱼ u) = G` with zero face trace. -/
theorem core_real {O : Set (E n)} (hO : IsOpen O) {u : E n → ℝ} {d : Fin n → E n → ℝ}
    (hu : LocalL2 (O ∩ range J) u) (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i))
    (hb : ByParts (O ∩ range J) 0 u (d 0)) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun y => a y i j) (O ∩ range J))
    (hpos : ∀ y ∈ O ∩ range J, (a y).PosDef) {G : E n → ℝ} (hG : LocalL2 (O ∩ range J) G)
    (heq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ O ∩ {y | 0 < y 0} →
      ∫ y, ∑ i, ∑ j, a y i j * (fderiv ℝ φ y (axis i) * d j y) = ∫ y, G y * φ y)
    {y₀ : E n} (hy₀ : y₀ ∈ O ∩ range J) :
    ∃ r : ℝ, 0 < r ∧ ball y₀ r ∩ range J ⊆ O ∩ range J ∧ ∀ i j, ∃ z : E n → ℝ,
      MemLp z 2 (volume.restrict (ball y₀ r ∩ range J)) ∧
      HasWeakLineDerivOn volume ⟨ball y₀ r ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩
        (d i) z (axis j) := by
  obtain ⟨ρ3, hρ3, hρ3O⟩ := Metric.isOpen_iff.1 hO y₀ hy₀.1
  set ρ := ρ3 / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hy₀hs : y₀ ∈ hs n := by rw [hs_eq_range_J]; exact hy₀.2
  -- the compact convex half-ball
  set K : Set (E n) := closedBall y₀ (2 * ρ) ∩ hs n with hK
  have hKT : K ⊆ O ∩ range J := by
    rw [← hs_eq_range_J]
    refine inter_subset_inter_left _ ((closedBall_subset_ball ?_).trans hρ3O)
    linarith
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_hs
  have hKcv : Convex ℝ K := (convex_closedBall _ _).inter convex_hs
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_closedBall_inter_hs hy₀hs (by positivity)
  obtain ⟨lam, Lam, C, hE, hL⟩ := exists_elliptic_lipschitz hKc hKcv hKu
    (fun i j => (ha i j).mono hKT) (fun y hy => hpos y (hKT hy))
  -- the open sets
  set Bo : Opens (E n) := ⟨ball y₀ (2 * ρ), isOpen_ball⟩ with hBo
  set Vo : Opens (E n) := ⟨ball y₀ ρ, isOpen_ball⟩ with hVo
  set Ω : Opens (E n) := Bo ⊓ Hn n with hΩ
  have hΩK : (Ω : Set (E n)) ⊆ K := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨ball_subset_closedBall hx1, show 0 ≤ x 0 from le_of_lt hx2⟩
  have hΩUK : (Ω : Set (E n)) ∩ Bo ⊆ K := inter_subset_left.trans hΩK
  have hΩint : Ω ≤ ⟨interior (O ∩ range J), isOpen_interior⟩ := by
    intro x hx
    change x ∈ interior (O ∩ range J)
    rw [interior_inter_range hO]
    refine ⟨hρ3O ?_, hx.2⟩
    exact (ball_subset_ball (by linarith)) hx.1
  have hΩU : (Ω : Set (E n)) ∩ Bo = (Hn n : Set (E n)) ∩ Bo := by
    ext x
    simp only [hΩ, Opens.coe_inf, mem_inter_iff]
    tauto
  have hHn : ∀ x, x ∈ Hn n ↔ (0 : ℝ) < inner ℝ x (axis (0 : Fin n)) := mem_Hn_iff
  -- the `W^{1,2}` representative
  have hmΩ : ∀ {f : E n → ℝ}, LocalL2 (O ∩ range J) f → MemLp f 2 (volume.restrict Ω) :=
    fun hf => (hf K hKT hKc).mono_measure (Measure.restrict_mono hΩK le_rfl)
  obtain ⟨uW, huW1, huW2⟩ := exists_w1p_of_partials (Ω := Ω) (hmΩ hu) (fun i => hmΩ (hd i).1)
    (fun i => (hd i).2.mono hΩint)
  -- the forcing
  have hGΩ := hmΩ hG
  set f : Lp ℝ 2 (volume.restrict (Ω : Set (E n))) := hGΩ.toLp G with hf
  -- closure of `Ω`
  have hclΩ : closure (Ω : Set (E n)) ⊆ K := by
    refine (closure_mono (show (Ω : Set (E n)) ⊆ closedBall y₀ (2 * ρ) ∩ hs n from hΩK)).trans ?_
    exact (isClosed_closedBall.inter isClosed_hs).closure_subset
  have hcont : ContinuousOn a K :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ((ha i j).mono hKT).continuousOn
  have hIntg : MemLp (fun x => energyIntegrand (a x) ((0 : E n → E n) x) ((0 : E n → ℝ) x)) ⊤
      (volume.restrict (Ω : Set (E n))) :=
    memLp_energyIntegrand_of_continuousOn (hKc.of_isClosed_subset isClosed_closure hclΩ)
      (hcont.mono hclΩ) continuousOn_const continuousOn_const
  -- the weak equation
  have hweak : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 uW v =
      ∫ x in (Ω : Set (E n)), f x * W1p.value (v : W1p volume Ω 2) x := by
    rw [forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hIntg]
    intro φ
    have hφs : tsupport (φ : E n → ℝ) ⊆ Ω := φ.tsupport_subset
    have hφO : tsupport (φ : E n → ℝ) ⊆ O ∩ {y | 0 < y 0} := by
      refine hφs.trans fun x hx => ⟨hρ3O ((ball_subset_ball (by linarith)) hx.1), hx.2⟩
    rw [energyFormH1_zero_zero_eq_setIntegral, W1p.gradient_ofTestFunctionₗ]
    have hgr := gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
    have hdj : ∀ᵐ x ∂(volume.restrict (Ω : Set (E n))), ∀ j, W1p.gradient uW x j = d j x :=
      ae_all_iff.2 huW2
    calc ∫ x in (Ω : Set (E n)), matrixBilinearForm (a x)
          (gradientTestFunctionLp 2 φ x) (W1p.gradient uW x)
        = ∫ x in (Ω : Set (E n)), ∑ i, ∑ j, a x i j * (fderiv ℝ φ x (axis i) * d j x) := by
          refine integral_congr_ae ?_
          filter_upwards [hgr, hdj] with x hx1 hx2
          rw [matrixBilinearForm_coords, hx1]
          simp only [hx2, gradient, toDual_symm_apply_coord]
      _ = ∫ x, ∑ i, ∑ j, a x i j * (fderiv ℝ φ x (axis i) * d j x) := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
          have : x ∉ tsupport (φ : E n → ℝ) := fun h => hx (hφs h)
          simp [fderiv_of_notMem_tsupport ℝ this]
      _ = ∫ x, G x * φ x := heq φ φ.contDiff φ.hasCompactSupport hφO
      _ = ∫ x in (Ω : Set (E n)), G x * φ x := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
          have : x ∉ tsupport (φ : E n → ℝ) := fun h => hx (hφs h)
          simp [image_eq_zero_of_notMem_tsupport this]
      _ = ∫ x in (Ω : Set (E n)), f x * φ x := by
          refine integral_congr_ae ?_
          filter_upwards [hGΩ.coeFn_toLp] with x hx
          rw [hf, hx]
  -- `W^{1,2}_0` cut-offs
  have hcut : ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Bo →
      ∃ v : W1p0 volume Ω 2, W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (E n))]
        fun x => ψ x * W1p.value uW x := fun ψ hψ hψc hψB =>
    exists_w1p0_mul hO hu hd hb (B := Bo)
      ((ball_subset_ball (by linarith)).trans hρ3O) huW1 hψ hψc hψB
  have hVc : IsCompact (closure (Vo : Set (E n))) :=
    (isCompact_closedBall y₀ ρ).of_isClosed_subset isClosed_closure
      (closure_ball_subset_closedBall)
  have hVU : closure (Vo : Set (E n)) ⊆ Bo :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  obtain ⟨W, hW⟩ := UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_halfSpace
    (mu := volume) (Omega := Ω) (H := Hn n) (U := Bo) (V := Vo) (b := 0) (c := 0) (f := f)
    (u := uW) (axis_ne_zero 0) hHn hΩU (hE.mono_set hΩUK) (hL.mono hΩUK) MemLp.zero MemLp.zero
    hweak hcut hVc hVU
  have hF : HasWeakFDerivOn volume (Ω ⊓ Vo) (W1p.gradient (Wkp.lowerOrder 1 W))
      (Wkp.iteratedGradient 1 W) := by
    simpa [Wkp.iteratedGradient_zero] using Wkp.hasWeakFDerivOn_iteratedGradient 0 W
  rw [hW] at hF
  have hle : (⟨ball y₀ ρ ∩ {y | 0 < y 0}, isOpen_ball.inter isOpen_pos⟩ : Opens (E n)) ≤ Ω ⊓ Vo := by
    rintro x ⟨hx1, hx2⟩
    exact ⟨⟨(ball_subset_ball (by linarith)) hx1, hx2⟩, hx1⟩
  have hle' : ((Ω ⊓ Vo : Opens (E n)) : Set (E n)) ⊆ Ω := fun x hx => hx.1
  refine ⟨ρ, hρ0, inter_subset_inter_left _ ((ball_subset_ball (by linarith)).trans hρ3O),
    fun i j => ?_⟩
  have h1 := (hF.hasWeakLineDerivOn (axis j)).clm_comp (EuclideanSpace.proj i : E n →L[ℝ] ℝ)
  have h2 : (fun x => (EuclideanSpace.proj i : E n →L[ℝ] ℝ)
      (W1p.gradient (W1p.restrictL (inf_le_left : Ω ⊓ Vo ≤ Ω) uW) x)) =ᵐ[volume.restrict
        ((Ω ⊓ Vo : Opens (E n)) : Set (E n))] d i := by
    filter_upwards [W1p.gradient_restrictL_ae (inf_le_left : Ω ⊓ Vo ≤ Ω) uW,
      ae_restrict_of_ae_restrict_of_subset hle' (huW2 i)] with x hx1 hx2
    rw [hx1]; exact hx2
  refine ⟨fun x => (EuclideanSpace.proj i : E n →L[ℝ] ℝ)
    ((Wkp.iteratedGradient 1 W x : E n →L[ℝ] E n) (axis j)), ?_, (h1.congr_ae h2).mono hle⟩
  have hm := Lp.memLp (Wkp.iteratedGradient 1 W)
  have := ((EuclideanSpace.proj i : E n →L[ℝ] ℝ).comp
    (ContinuousLinearMap.apply ℝ (E n) (axis j) : (E n →L[ℝ] E n) →L[ℝ] E n)).comp_memLp' hm
  have hset : (((Ω ⊓ Vo : Opens (E n)) : Set (E n))) = ball y₀ ρ ∩ {y | 0 < y 0} := by
    ext x
    constructor
    · rintro ⟨⟨_, hx2⟩, hx3⟩; exact ⟨hx3, hx2⟩
    · intro hx; exact hle hx
  rw [Measure.restrict_congr_set (face_null_sets y₀ ρ), ← hset]
  exact this

end LocalCalderon.G6
