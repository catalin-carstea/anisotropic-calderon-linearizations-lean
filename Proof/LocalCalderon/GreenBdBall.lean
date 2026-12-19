module

public import Proof.LocalCalderon.GreenBdCoercive
public import Proof.LocalCalderon.InhomSolve
public import Proof.LocalCalderon.InhomEllipticity
import Proof.LocalCalderon.InhomUniform
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.DirichletAbstract
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GB
open LocalCalderon.Thm21.Inhom
open MeasureTheory Set TopologicalSpace Filter LocalCalderon.Thm21.Cross
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate

variable {n : ℕ}

private theorem gb_nrm_app (κ : E n → ℂ) (L : Op n) (χ : E n → ℂ) (x : E n) :
    (PU.Nrm κ L).app χ x = (κ x)⁻¹ * L.app χ x := by
  simp only [Op.app, Op.jet, PU.Nrm, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
    ← mul_assoc, mul_neg]

/-- Uniform small-ball transpose Dirichlet inverses with operator norm `O(r²)`. -/
theorem uniform_ball_right_inverse_norm (i₀ : Fin n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ r₀ > (0 : ℝ), ∀ y ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ R : Lp ℂ 2 (volume.restrict (Metric.ball y r)) →L[ℂ]
          Lp ℂ 2 (volume.restrict (Metric.ball y r)),
        ‖R‖ ≤ C₀ * r ^ 2 ∧ ∀ f χ, TestFn (Metric.ball y r) χ →
          (∫ x in Metric.ball y r, R f x * L.app χ x) = ∫ x in Metric.ball y r, f x * χ x := by
  obtain ⟨S, hS, hSU, δ, hδ, hballs⟩ := compact_ball_neighborhood hK hKU
  obtain ⟨κ, hκ, hκ0, _, hb, hc, m, hm, hpr⟩ := PU.Nrm_data hL
  let L' := PU.Nrm κ L
  let b := L'.b
  let c := L'.c
  have hmC : ∀ i k, ContDiffOn ℝ ∞ (fun x => (m x i k : ℂ)) U :=
    fun i k => Complex.ofRealCLM.contDiff.comp_contDiffOn (hm.1 i k)
  have hdmC : ∀ i k, ContDiffOn ℝ ∞ (d1 (fun x => (m x i k : ℂ)) k) U :=
    fun i k => PU.contDiffOn_d1 U.isOpen (hmC i k) k
  have hDC : ∀ i, ContinuousOn (fun x => divergenceLower m b x i) S := fun i =>
    ((hb i).continuousOn.add (continuousOn_finsetSum Finset.univ fun k _ =>
      (hdmC i k).continuousOn)).mono hSU
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn
    (continuousOn_finsetSum Finset.univ fun i _ => (hDC i).norm)
  let M := max M₀ 0
  have hM : ∀ x ∈ S, ∀ i, ‖divergenceLower m b x i‖ ≤ M := by
    intro x hx i
    have hs0 := Finset.sum_nonneg (s := Finset.univ) (fun j _ => norm_nonneg (divergenceLower m b x j))
    have hs1 := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖divergenceLower m b x j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have hs2 := hM₀ x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hs0] at hs2
    exact hs1.trans (hs2.trans (le_max_left _ _))
  obtain ⟨Q₀, hQ₀⟩ := (indicator_good hc hS hSU).2
  let Q := max Q₀ 0
  have hQ : ∀ᵐ x ∂volume.restrict S, ‖c x‖ ≤ Q := by
    filter_upwards [ae_restrict_of_ae (s := S) hQ₀, ae_restrict_mem hS.measurableSet] with x hx hxs
    rw [indicator_of_mem hxs] at hx
    exact hx.trans (le_max_left _ _)
  obtain ⟨lam, hlam, hell⟩ := compact_uniform_ellipticity
    (fun i k => (hm.1 i k).continuousOn.mono hSU) hS (fun x hx => hm.2 x (hSU hx))
  let C := (n : ℝ) * (M ^ 2 / (2 * lam)) + Q
  have hC : 0 ≤ C := by dsimp [C, Q]; positivity
  let r₀ := min δ (min (1 / 2 : ℝ) (lam / (16 * (C + 1))))
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨T₀, hT₀⟩ := hS.exists_bound_of_continuousOn ((hκ.inv hκ0).continuousOn.mono hSU)
  let T := max T₀ 0
  have hT : ∀ x ∈ S, ‖(κ x)⁻¹‖ ≤ T := fun x hx => (hT₀ x hx).trans (le_max_left _ _)
  let C₀ := T * (4 * (lam / 8)⁻¹)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, T]; positivity
  refine ⟨C₀, hC₀, r₀, lt_min hδ (lt_min (by norm_num) (by positivity)), ?_⟩
  intro y hy r hr hrr
  have hrδ : r ≤ δ := hrr.le.trans (min_le_left _ _)
  have hrhalf : r ≤ 1 / 2 := hrr.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrC : r ≤ lam / (16 * (C + 1)) := hrr.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrSq : 4 * r ^ 2 ≤ 1 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hrhalf)]
  have hsmall : C * (4 * r ^ 2) ≤ lam / 4 := by
    have h1 := (le_div_iff₀ (show 0 < 16 * (C + 1) by positivity)).mp hrC
    have h2 : r ^ 2 ≤ r := by nlinarith [mul_nonneg hr.le (show 0 ≤ 1 - r by linarith)]
    calc
      C * (4 * r ^ 2) ≤ C * (4 * r) := by gcongr
      _ ≤ lam / 4 := by nlinarith
  let B := Metric.ball y r
  have hB : IsOpen B := Metric.isOpen_ball
  have hBS : B ⊆ S :=
    Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall hrδ).trans (hballs y hy))
  have hBU : B ⊆ (U : Set (E n)) := hBS.trans hSU
  have hBf : volume B ≠ ⊤ :=
    ne_of_lt ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall y r).measure_lt_top)
  have hmono : volume.restrict B ≤ volume.restrict S := Measure.restrict_mono hBS le_rfl
  have hAm : ∀ i k, MemLp (fun x => (m x i k : ℂ)) ⊤ (volume.restrict B) := fun i k =>
    (PU.lInfLoc_of_continuousOn (hmC i k).continuousOn S hSU hS).mono_measure hmono
  have hAdm : ∀ i k, MemLp (d1 (fun x => (m x i k : ℂ)) k) ⊤ (volume.restrict B) := fun i k =>
    (PU.lInfLoc_of_continuousOn (hdmC i k).continuousOn S hSU hS).mono_measure hmono
  have hbm : ∀ i, MemLp (fun x => b x i) ⊤ (volume.restrict B) := fun i =>
    (PU.lInfLoc_of_continuousOn (hb i).continuousOn S hSU hS).mono_measure hmono
  have hcm : MemLp c ⊤ (volume.restrict B) := (hc S hSU hS).mono_measure hmono
  have hDm : ∀ i, MemLp (fun x => divergenceLower m b x i) ⊤ (volume.restrict B) := fun i =>
    (PU.lInfLoc_of_continuousOn (hDC i) S Subset.rfl hS).mono_measure hmono
  let N : Op n := ⟨fun x => cplx (m x), b, c⟩
  have hN : N.Admissible B :=
    ⟨fun i k => (hmC i k).mono hBU, fun i => (hb i).mono hBU,
      fun K' hK' hKc => hc K' (hK'.trans hBU) hKc, fun _ => 1, m,
      contDiffOn_const, fun _ _ => one_ne_zero,
      ⟨fun i k => (hm.1 i k).mono hBU, fun x hx => hm.2 x (hBU hx)⟩,
      fun x _ => (one_smul ℂ (cplx (m x))).symm⟩
  let A := formOperator hBf m (divergenceLower m b) c hAm hDm hcm
  have hcoer : ∀ u, lam / 8 * ‖u‖ ^ 2 ≤ RCLike.re ⟪A u, u⟫_ℂ := by
    intro u
    have hg := garding_formOperator hBf m (divergenceLower m b) c hAm hDm hcm hlam
      ((ae_restrict_mem hB.measurableSet).mono fun x hx => hell x (hBS hx))
      ((ae_restrict_mem hB.measurableSet).mono fun x hx => hM x (hBS hx))
      (ae_mono hmono hQ) u
    let D := ∑ i, ‖euclidCoord hBf (some i) u‖ ^ 2
    let V := ‖euclidCoord hBf none u‖ ^ 2
    have hDG : ‖euclidCoord hBf (some i₀) u‖ ^ 2 ≤ D :=
      Finset.single_le_sum (f := fun i => ‖euclidCoord hBf (some i) u‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i₀)
    have hPV : V ≤ 4 * r ^ 2 * D := (poincare_euclidH10 i₀ y hr.le hBf u).trans
      (mul_le_mul_of_nonneg_left hDG (by positivity))
    have hV : V ≤ D := hPV.trans (mul_le_of_le_one_left (hDG.trans' (sq_nonneg _)) hrSq)
    have hCV : C * V ≤ lam / 4 * D := calc
      _ ≤ C * (4 * r ^ 2 * D) := mul_le_mul_of_nonneg_left hPV hC
      _ = (C * (4 * r ^ 2)) * D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (hDG.trans' (sq_nonneg _))
    have hRe : RCLike.re ⟪A u, u⟫_ℂ = (⟪u, A u⟫_ℂ).re := inner_re_symm _ _
    rw [hRe, jet_norm_sq]
    change lam / 8 * (V + D) ≤ (⟪u, A u⟫_ℂ).re
    change lam / 2 * D ≤ (⟪u, A u⟫_ℂ).re + C * V at hg
    nlinarith [mul_le_mul_of_nonneg_left hV hlam.le]
  obtain ⟨R, hRnorm, hR⟩ := right_inverse_of_coercive_form_norm i₀ y hr.le hBf N A (show 0 < lam / 8 by positivity) hcoer
    (formOperator_pairing hB hBf m b c (fun i k => (hmC i k).mono hBU) hAm hAdm hbm hcm hDm
      (goodOp_app hN hB))
  have hi : MemLp (fun x => (κ x)⁻¹) ⊤ (volume.restrict B) :=
    (PU.lInfLoc_of_continuousOn (hκ.inv hκ0).continuousOn S hSU hS).mono_measure hmono
  have hmul : ‖boundedMultiplier hi‖ ≤ T := by
    apply ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _)
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ae_boundedMultiplier hi f, ae_restrict_mem hB.measurableSet] with x hx hxb
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hT x (hBS hxb)) (norm_nonneg _)
  refine ⟨boundedMultiplier hi ∘L R, ?_, ?_⟩
  · calc
      _ ≤ ‖boundedMultiplier hi‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ T * ((4 * (lam / 8)⁻¹) * r ^ 2) :=
        mul_le_mul hmul hRnorm (norm_nonneg _) (le_max_right _ _)
      _ = _ := by dsimp [C₀]; ring
  · intro f χ hχ
    refine (integral_congr_ae ?_).trans (hR f χ hχ)
    filter_upwards [ae_boundedMultiplier hi (R f), ae_restrict_mem hB.measurableSet] with x hx hxb
    have he : N.app χ x = (PU.Nrm κ L).app χ x := by
      simp only [N, Op.app, Op.jet, hpr x (hBU hxb), b, c, L']
    change (boundedMultiplier hi (R f)) x * L.app χ x = R f x * N.app χ x
    rw [hx, he, gb_nrm_app]
    ring

end LocalCalderon.Thm21.GB
