module

public import Proof.LocalCalderon.GlobalG7Wkp
public import Proof.LocalCalderon.GlobalG6Core
import Mathlib

/-! **G7, one bootstrap step at the flat boundary.** For a real weak solution of
`-∂ᵢ(aᵢⱼ ∂ⱼ u) = G` on a relatively open subset of the closed half-space with zero face trace,
smooth ambient coefficients positive definite near the half-ball, and `G ∈ W^{k,2}` of the open
half-ball of radius `r`, the solution is in `W^{k+2,2}` of every smaller open half-ball
(Tau Ceti's flat-boundary higher-order regularity theorem). -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon.G7
open Set MeasureTheory Filter TopologicalSpace _root_.Metric LocalCalderon.G6
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]

local notation "J" => 𝓡∂ n

/-- The open half-ball `ball y₀ r ∩ {0 < y 0}`. -/
def half (y₀ : E n) (r : ℝ) : Opens (E n) := (⟨ball y₀ r, isOpen_ball⟩ : Opens (E n)) ⊓ Hn n

theorem coe_half (y₀ : E n) (r : ℝ) :
    ((half y₀ r : Opens (E n)) : Set (E n)) = ball y₀ r ∩ {y | 0 < y 0} := rfl

theorem half_mono {y₀ : E n} {r r' : ℝ} (h : r' ≤ r) : half y₀ r' ≤ half y₀ r :=
  fun _ hx => ⟨ball_subset_ball h hx.1, hx.2⟩

theorem half_subset_closedBall_inter_hs (y₀ : E n) (r : ℝ) :
    ((half y₀ r : Opens (E n)) : Set (E n)) ⊆ closedBall y₀ r ∩ hs n :=
  fun _ hx => ⟨ball_subset_closedBall hx.1, show 0 ≤ _ from le_of_lt hx.2⟩

theorem closure_half_subset (y₀ : E n) (r : ℝ) :
    closure ((half y₀ r : Opens (E n)) : Set (E n)) ⊆ closedBall y₀ r ∩ hs n :=
  (closure_mono (half_subset_closedBall_inter_hs y₀ r)).trans
    (isClosed_closedBall.inter isClosed_hs).closure_subset

theorem isCompact_closure_half (y₀ : E n) (r : ℝ) :
    IsCompact (closure ((half y₀ r : Opens (E n)) : Set (E n))) :=
  ((isCompact_closedBall y₀ r).inter_right isClosed_hs).of_isClosed_subset isClosed_closure
    (closure_half_subset y₀ r)

open TauCeti TauCeti.PDE in
/-- **One real bootstrap step.** -/
theorem step_real {O : Set (E n)} (hO : IsOpen O) {u : E n → ℝ} {d : Fin n → E n → ℝ}
    (hu : LocalL2 (O ∩ range J) u) (hd : ∀ i, WeakPartial (O ∩ range J) i u (d i))
    (hb : ByParts (O ∩ range J) 0 u (d 0)) {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (fun y => a y i j))
    {y₀ : E n} (hy₀ : y₀ ∈ range J) {r r' : ℝ} (hr' : 0 < r') (hrr : r' < r)
    (hrO : closedBall y₀ r ⊆ O)
    (hpos : ∀ y ∈ closedBall y₀ r ∩ range J, (a y).PosDef)
    {G : E n → ℝ} {k : ℕ} (hG : WK (half y₀ r) k G)
    (heq : ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ ball y₀ r ∩ {y | 0 < y 0} →
      ∫ y, ∑ i, ∑ j, a y i j * (fderiv ℝ φ y (axis i) * d j y) = ∫ y, G y * φ y) :
    WK (half y₀ r') (k + 2) u := by
  have hr0 : 0 < r := hr'.trans hrr
  have hy₀hs : y₀ ∈ hs n := by rw [hs_eq_range_J]; exact hy₀
  set K : Set (E n) := closedBall y₀ r ∩ hs n with hK
  have hKT : K ⊆ O ∩ range J := by
    rw [← hs_eq_range_J]; exact inter_subset_inter_left _ hrO
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_hs
  have hKcv : Convex ℝ K := (convex_closedBall _ _).inter convex_hs
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_closedBall_inter_hs hy₀hs hr0
  obtain ⟨lam, Lam, C, hE, -⟩ := exists_elliptic_lipschitz hKc hKcv hKu
    (fun i j => (ha i j).contDiffOn.of_le (by exact_mod_cast le_top))
    (fun y hy => hpos y (by rw [← hs_eq_range_J]; exact hy))
  set Bo : Opens (E n) := ⟨ball y₀ r, isOpen_ball⟩ with hBo
  set Vo : Opens (E n) := ⟨ball y₀ r', isOpen_ball⟩ with hVo
  set Ω : Opens (E n) := half y₀ r with hΩ
  have hΩK : (Ω : Set (E n)) ⊆ K := half_subset_closedBall_inter_hs y₀ r
  have hΩUK : (Ω : Set (E n)) ∩ Bo ⊆ K := inter_subset_left.trans hΩK
  have hΩint : Ω ≤ ⟨interior (O ∩ range J), isOpen_interior⟩ := by
    intro x hx
    change x ∈ interior (O ∩ range J)
    rw [interior_inter_range hO]
    exact ⟨hrO (ball_subset_closedBall hx.1), hx.2⟩
  have hΩU : (Ω : Set (E n)) ∩ Bo = (Hn n : Set (E n)) ∩ Bo := by
    ext x
    simp only [hΩ, half, Opens.coe_inf, mem_inter_iff]
    tauto
  have hHn : ∀ x, x ∈ Hn n ↔ (0 : ℝ) < inner ℝ x (axis (0 : Fin n)) := mem_Hn_iff
  have hmΩ : ∀ {f : E n → ℝ}, LocalL2 (O ∩ range J) f → MemLp f 2 (volume.restrict Ω) :=
    fun hf => (hf K hKT hKc).mono_measure (Measure.restrict_mono hΩK le_rfl)
  obtain ⟨uW, huW1, huW2⟩ := exists_w1p_of_partials (Ω := Ω) (hmΩ hu) (fun i => hmΩ (hd i).1)
    (fun i => (hd i).2.mono hΩint)
  obtain ⟨F, hF⟩ := hG
  have hclΩ : closure (Ω : Set (E n)) ⊆ K := closure_half_subset y₀ r
  have hcont : ContinuousOn a K :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (ha i j).continuous.continuousOn
  have hIntg : MemLp (fun x => energyIntegrand (a x) ((0 : E n → E n) x) ((0 : E n → ℝ) x)) ⊤
      (volume.restrict (Ω : Set (E n))) :=
    memLp_energyIntegrand_of_continuousOn (hKc.of_isClosed_subset isClosed_closure hclΩ)
      (hcont.mono hclΩ) continuousOn_const continuousOn_const
  have hweak : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 uW v =
      ∫ x in (Ω : Set (E n)), Wkp.value k F x * W1p.value (v : W1p volume Ω 2) x := by
    rw [forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hIntg]
    intro φ
    have hφs : tsupport (φ : E n → ℝ) ⊆ Ω := φ.tsupport_subset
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
      _ = ∫ x, G x * φ x := heq φ φ.contDiff φ.hasCompactSupport hφs
      _ = ∫ x in (Ω : Set (E n)), G x * φ x := by
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
          have : x ∉ tsupport (φ : E n → ℝ) := fun h => hx (hφs h)
          simp [image_eq_zero_of_notMem_tsupport this]
      _ = ∫ x in (Ω : Set (E n)), Wkp.value k F x * φ x := by
          refine integral_congr_ae ?_
          filter_upwards [hF] with x hx
          rw [hx]
  have hcut : ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Bo →
      ∃ v : W1p0 volume Ω 2, W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set (E n))]
        fun x => ψ x * W1p.value uW x := fun ψ hψ hψc hψB =>
    exists_w1p0_mul hO hu hd hb (B := Bo) (ball_subset_closedBall.trans hrO) huW1 hψ hψc hψB
  have hVc : IsCompact (closure (Vo : Set (E n))) :=
    (isCompact_closedBall y₀ r').of_isClosed_subset isClosed_closure
      (closure_ball_subset_closedBall)
  have hVU : closure (Vo : Set (E n)) ⊆ Bo :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hrr)
  obtain ⟨W, hW⟩ := UniformlyEllipticOn.exists_value_eq_value_restrictL_of_halfSpace
    (mu := volume) (Omega := Ω) (H := Hn n) (U := Bo) (V := Vo) (F := F) (u := uW)
    (axis_ne_zero 0) hHn hΩU (hE.mono_set hΩUK) k
    (fun i j => (ha i j).contDiffOn.of_le (by exact_mod_cast le_top)) hweak hcut hVc hVU
  have hle : half y₀ r' ≤ Ω ⊓ Vo := fun x hx => ⟨⟨ball_subset_ball hrr.le hx.1, hx.2⟩, hx.1⟩
  refine ⟨Wkp.restrictL hle (k + 2) W, ?_⟩
  have h1 := Wkp.value_restrictL_ae hle (k + 2) W
  rw [hW] at h1
  have h2 := W1p.value_restrictL_ae (inf_le_left : Ω ⊓ Vo ≤ Ω) uW
  have hsub1 : ((half y₀ r' : Opens (E n)) : Set (E n)) ⊆ ((Ω ⊓ Vo : Opens (E n)) : Set (E n)) :=
    hle
  have hsub2 : ((half y₀ r' : Opens (E n)) : Set (E n)) ⊆ (Ω : Set (E n)) :=
    fun x hx => (hle hx).1
  filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hsub1 h2,
    ae_restrict_of_ae_restrict_of_subset hsub2 huW1] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

end LocalCalderon.G7
