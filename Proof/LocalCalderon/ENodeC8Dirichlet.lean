module

public import Proof.LocalCalderon.InhomBall
import Proof.LocalCalderon.InhomUniform
import Proof.LocalCalderon.InhomPoincare
public import Proof.LocalCalderon.ENodeC8Src
import Proof.LocalCalderon.InhomTransfer
import Proof.LocalCalderon.ProductUCPTranspose
import Proof.LocalCalderon.DirichletAbstract
import Mathlib

/-! Dirichlet subtraction on open subsets of small balls.
The proof adapts InhomJets.poincare_euclidH10 and InhomBall.uniform_subball_right_inverse
from the C7 local inhomogeneous construction. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set TopologicalSpace Filter LocalCalderon.Thm21.Cross
open scoped ContDiff ENNReal InnerProductSpace ComplexConjugate

variable {n : ℕ}

theorem poincare_euclidH10_subball (i : Fin n) (y : E n) {r : ℝ} (hr : 0 ≤ r)
    {B : Set (E n)} (hsub : B ⊆ Metric.ball y r)
    (hB : volume B ≠ ⊤) (u : euclidH10 B hB) :
    ‖euclidCoord hB none u‖ ^ 2 ≤ 4 * r ^ 2 * ‖euclidCoord hB (some i) u‖ ^ 2 := by
  have hclosed : IsClosed {w : euclidH10 B hB |
      ‖euclidCoord hB none w‖ ^ 2 ≤ 4 * r ^ 2 * ‖euclidCoord hB (some i) w‖ ^ 2} :=
    isClosed_le ((euclidCoord hB none).continuous.norm.pow 2)
      (continuous_const.mul ((euclidCoord hB (some i)).continuous.norm.pow 2))
  refine closure_minimal ?_ hclosed (dense_euclidJet hB u)
  rintro _ ⟨v, rfl⟩
  change ‖euclidCoord hB none (toEuclidH10 hB v)‖ ^ 2 ≤
    4 * r ^ 2 * ‖euclidCoord hB (some i) (toEuclidH10 hB v)‖ ^ 2
  rw [L2_norm_sq, L2_norm_sq]
  have ht : TestFn B v := v.2
  have hv0 := integral_congr_ae ((ae_coord_toEuclidH10 hB none v).mono fun x hx =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  have hvi := integral_congr_ae ((ae_coord_toEuclidH10 hB (some i) v).mono fun x hx =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  rw [hv0, hvi]
  change (∫ x in B, ‖v.val x‖ ^ 2) ≤
    4 * r ^ 2 * ∫ x in B, ‖d1 v.val i x‖ ^ 2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (ht.2.2 h)), norm_zero]; norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [PU.d1_eq_zero_of_eventuallyEq (ev_zero_of_notMem (fun h => hx (ht.2.2 h))) i,
          norm_zero]; norm_num)]
  exact poincare_ball_coordinate i y hr ht.1 ht.2.1 (ht.2.2.trans (hsub.trans Metric.ball_subset_closedBall))

private theorem nrm_app (κ : E n → ℂ) (L : Op n) (χ : E n → ℂ) (x : E n) :
    (PU.Nrm κ L).app χ x = (κ x)⁻¹ * L.app χ x := by
  simp only [Op.app, Op.jet, PU.Nrm, Matrix.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
    ← mul_assoc, mul_neg]

/-- A radius uniform on the compact set for the bounded transpose Dirichlet solution operators. -/
theorem uniform_subball_right_inverse (i₀ : Fin n) {L : Op n} {U : Opens (E n)}
    (hL : L.Admissible U) {K : Set (E n)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ r₀ > (0 : ℝ), ∀ y ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
      ∀ (B : Set (E n)), IsOpen B → B ⊆ Metric.ball y r →
      ∃ R : Lp ℂ 2 (volume.restrict B) →L[ℂ] Lp ℂ 2 (volume.restrict B),
        ∀ f χ, TestFn B χ → (∫ x in B, R f x * L.app χ x) = ∫ x in B, f x * χ x := by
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
  refine ⟨r₀, lt_min hδ (lt_min (by norm_num) (by positivity)), ?_⟩
  intro y hy r hr hrr B hB hsub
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
  have hBS : B ⊆ S :=
    hsub.trans (Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall hrδ).trans (hballs y hy)))
  have hBU : B ⊆ (U : Set (E n)) := hBS.trans hSU
  have hBf : volume B ≠ ⊤ :=
    ne_of_lt ((measure_mono (hsub.trans Metric.ball_subset_closedBall)).trans_lt (isCompact_closedBall y r).measure_lt_top)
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
    have hPV : V ≤ 4 * r ^ 2 * D := (poincare_euclidH10_subball i₀ y hr.le hsub hBf u).trans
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
  obtain ⟨R, hR⟩ := right_inverse_of_coercive_form hBf N A (show 0 < lam / 8 by positivity) hcoer
    (formOperator_pairing hB hBf m b c (fun i k => (hmC i k).mono hBU) hAm hAdm hbm hcm hDm
      (goodOp_app hN hB))
  have hi : MemLp (fun x => (κ x)⁻¹) ⊤ (volume.restrict B) :=
    (PU.lInfLoc_of_continuousOn (hκ.inv hκ0).continuousOn S hSU hS).mono_measure hmono
  refine ⟨boundedMultiplier hi ∘L R, ?_⟩
  intro f χ hχ
  refine (integral_congr_ae ?_).trans (hR f χ hχ)
  filter_upwards [ae_boundedMultiplier hi (R f), ae_restrict_mem hB.measurableSet] with x hx hxb
  have he : N.app χ x = (PU.Nrm κ L).app χ x := by
    simp only [N, Op.app, Op.jet, hpr x (hBU hxb), b, c, L']
  change (boundedMultiplier hi (R f)) x * L.app χ x = R f x * N.app χ x
  rw [hx, he, nrm_app]
  ring

end LocalCalderon.Thm21.Inhom

namespace LocalCalderon.Thm21.Geom.C8
open MeasureTheory Set TopologicalSpace Src
open LocalCalderon LocalCalderon.Thm21

variable {n : ℕ}

/-- Particular solutions on separated products with a small bounded second domain,
including annuli. -/
theorem particular_subball (i₀ : Fin n) {L₁ L₂ : Op n} {U : Opens (E n)}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {K : Set (E n)}
    (hK : IsCompact K) (hKU : K ⊆ U) {src : P n → ℂ}
    (hs : L2LocOn (UU U) src)
    (hsA : ∀ φ, TestOn (UU U) φ → ∫ p, src p * inX L₁.appT φ p = 0) :
    ∃ r₀ > 0, ∀ y ∈ K, ∀ r ∈ Ioo 0 r₀, ∀ A B : Set (E n),
      IsOpen A → IsOpen B → closure A ⊆ K → B ⊆ Metric.ball y r →
      closure A ×ˢ closure B ⊆ UU U →
      ∃ F : P n → ℂ, MemLp F 2 (volume.restrict (A ×ˢ B)) ∧ WeakSrc L₁ L₂ src (A ×ˢ B) F := by
  obtain ⟨r₀, hr₀, rightInv⟩ := Inhom.uniform_subball_right_inverse i₀ h₂ hK hKU
  refine ⟨r₀, hr₀, fun y hy r hr A B hA hB hAK hBr hsep => ?_⟩
  have hAB : A ×ˢ B ⊆ closure A ×ˢ closure B := prod_mono subset_closure subset_closure
  have hBF : closure B ⊆ Metric.closedBall y r :=
    (closure_mono hBr).trans Metric.closure_ball_subset_closedBall
  have hAcomp := hK.of_isClosed_subset isClosed_closure hAK
  have hBcomp := (isCompact_closedBall y r).of_isClosed_subset isClosed_closure hBF
  have hsAB : MemLp src 2 (volume.restrict (A ×ˢ B)) :=
    (hs _ hsep (hAcomp.prod hBcomp)).mono_measure (Measure.restrict_mono hAB le_rfl)
  have hAf : volume A ≠ ⊤ := ne_of_lt ((measure_mono (subset_closure.trans hAK)).trans_lt hK.measure_lt_top)
  have hBf : volume B ≠ ⊤ :=
    ne_of_lt ((measure_mono (subset_closure.trans hBF)).trans_lt (isCompact_closedBall y r).measure_lt_top)
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · refine ⟨0, MemLp.zero, fun _ _ _ => MemLp.zero, fun φ hφ => ?_⟩
    have hφ0 : φ = 0 := by
      ext p
      by_contra hne
      have h := hφ.2.2 (subset_tsupport φ hne)
      simp [hAe] at h
    simp [hφ0]
  obtain ⟨a, ha⟩ := hAne
  have hBU : B ⊆ U := fun b hb => (hsep (a := (a, b)) ⟨subset_closure ha, subset_closure hb⟩).1.2
  obtain ⟨R, hR⟩ := rightInv y hy r hr.1 hr.2 B hB hBr
  obtain ⟨F, hF, heq⟩ := Inhom.solve_product_of_fibre_solver hA hB hAf hBf
    (Inhom.admissible_subset h₁ (subset_closure.trans (hAK.trans hKU))) (Inhom.admissible_subset h₂ hBU)
    R hR hsAB (fun φ hφ => hsA φ (testOn_mono hφ (hAB.trans hsep)))
  exact ⟨F, hF, fun _ hsub _ => hF.mono_measure (Measure.restrict_mono hsub le_rfl), heq⟩

end LocalCalderon.Thm21.Geom.C8
