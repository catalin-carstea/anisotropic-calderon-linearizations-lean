module

public import Proof.LocalCalderon.CollarBGUChristoffelJets
public import Proof.LocalCalderon.CollarBGUMetric
public import Proof.LocalCalderon.CollarBridge
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter TauCeti TauCeti.Manifold
open scoped ContDiff Topology
variable {n : ℕ}

local instance metric_form_normed (n : ℕ) :
    NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

local instance metric_form_space (n : ℕ) :
    NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

local instance velocity_op_normed (n : ℕ) :
    NormedAddCommGroup (E n →L[ℝ] E n) := inferInstance

local instance velocity_op_space (n : ℕ) :
    NormedSpace ℝ (E n →L[ℝ] E n) := inferInstance

local instance spray_op_normed (n : ℕ) :
    NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] E n) := inferInstance

local instance spray_op_space (n : ℕ) :
    NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] E n) := inferInstance

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

def metricBasis (n : ℕ) (p : Fin n × Fin n) :
    ℝ →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    ((EuclideanSpace.proj p.1 : E n →L[ℝ] ℝ).smulRight (EuclideanSpace.proj p.2))

/-- Bounds on the matrix entries' jets give operator-norm bounds on the
continuous bilinear form jets. -/
theorem norm_metric_bilinear_jet_le (G : GMetric n) (x : E n) (j : ℕ) (b : ℝ)
    (h : ∀ i l, ‖iteratedFDeriv ℝ j (fun y => G.g y i l) x‖ ≤ b) :
    ‖iteratedFDeriv ℝ j (gcl G) x‖ ≤ (∑ p : Fin n × Fin n, ‖metricBasis n p‖) * b := by
  have he : gcl G = fun y => ∑ p : Fin n × Fin n, metricBasis n p (G.g y p.1 p.2) := by
    funext y
    rw [Fintype.sum_prod_type]
    simp only [gcl, bil, metricBasis, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  rw [he]
  refine (norm_iteratedFDeriv_sum_comp_left_le Finset.univ (metricBasis n)
    (fun p _ => ((G.smooth p.1 p.2).of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffAt)).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p.1 p.2) (norm_nonneg _)

/-- Uniform Christoffel jets on the region where a global extension agrees
with the original metric. -/
theorem uniform_christoffel_operator_jets (a : ℝ) (ha : 0 < a) (B : ℕ → ℝ) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (k : MetricField n) (G : GMetric n),
      EqOn G.g k (ball 0 (5 / 8)) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn k x v v) →
      (∀ j i l, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y i l) x‖ ≤ B j) →
      ∀ j, ∀ x ∈ ball (0 : E n) (5 / 8),
        ‖iteratedFDeriv ℝ j (christoffelSecondKind (gcl G)) x‖ ≤ C j := by
  let b := fun j => ∑ l ∈ Finset.range (j + 2), |B l|
  let A := fun j => (∑ p : Fin n × Fin n, ‖metricBasis n p‖) * b j
  choose C hC h using fun j : ℕ =>
    exists_norm_iteratedFDeriv_christoffelSecondKind_opNorm_le (E := E n) j (A := A j) ha
  refine ⟨C, hC, ?_⟩
  intro k G hG hell hb j x hx
  have hx₁ : x ∈ ball (0 : E n) 1 := ball_subset_ball (by norm_num) hx
  refine h j (gcl G) (((contDiff_gcl G).of_le (by simp : (j + 1 : ℕ∞ω) ≤ ∞)).contDiffAt)
    (fun v => ?_) (fun l hl => ?_) j le_rfl
  · rw [gcl_apply]
    have heq := hG hx
    simpa only [gIn, gInner, heq] using hell x hx₁ v
  · apply norm_metric_bilinear_jet_le
    intro i m
    have he : (fun y => G.g y i m) =ᶠ[𝓝 x] fun y => k y i m :=
      (hG.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).mono
        (fun y hy => congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i m) hy)
    rw [(he.iteratedFDeriv (𝕜 := ℝ) l).self_of_nhds]
    exact (hb l i m x hx₁).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun z _ => abs_nonneg (B z)) (Finset.mem_range.mpr (by omega))))

/-- Bounds on the metric family give bounds for all positive jets of the rescaled spray. -/
theorem uniform_scaled_spray_jet_bounds (a : ℝ) (ha : 0 < a) (B : ℕ → ℝ) (δ : ℝ) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (k : MetricField n) (G : GMetric n),
      EqOn G.g k (ball 0 (5 / 8)) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n, a * ‖v‖ ^ 2 ≤ gIn k x v v) →
      (∀ j i l, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y i l) x‖ ≤ B j) →
      ∀ j, 1 ≤ j → ∀ z : E n × E n,
        z.1 ∈ ball (0 : E n) (5 / 8) → ‖z.2‖ ≤ 1 →
        ‖iteratedFDeriv ℝ j (scaledSpray k δ) z‖ ≤ C j := by
  obtain ⟨C, hC, H⟩ := uniform_christoffel_operator_jets (n := n) a ha B
  let S := (E n →L[ℝ] E n →L[ℝ] E n) × E n
  let : FiniteDimensional ℝ (E n →L[ℝ] E n) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (E n →L[ℝ] E n →L[ℝ] E n) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ S := inferInstanceAs (FiniteDimensional ℝ ((E n →L[ℝ] E n →L[ℝ] E n) × E n))
  let : ProperSpace S := FiniteDimensional.proper ℝ S
  let K := closedBall (0 : S) (max (C 0) 1)
  let F : S → E n × E n := fun z => δ • (z.2, -z.1 z.2 z.2)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_snd.prodMk ((contDiff_fst.clm_apply contDiff_snd).clm_apply contDiff_snd).neg).const_smul δ
  have hK : IsCompact K := isCompact_closedBall _ _
  choose c hc hFc using fun j : ℕ =>
    hK.exists_norm_iteratedFDeriv_comp_le_mul_pow (𝕜 := ℝ) (E := E n × E n) (m := j)
      isOpen_univ (subset_univ _) ((hF.of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffOn)
  let L j := 1 + ∑ l ∈ Finset.range (j + 1), C l
  have hL j : 1 ≤ L j := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hC _)
  refine ⟨fun j => (c j * L j) ^ j, fun j => pow_nonneg (mul_nonneg (zero_le_one.trans (hc j))
    (zero_le_one.trans (hL j))) _, ?_⟩
  intro k G hG hell hb j hj z hz hvel
  let Γ := christoffelSecondKind (gcl G)
  let g : E n × E n → S := fun p => (Γ p.1, p.2)
  have hΓ : ContDiff ℝ ∞ Γ := contDiff_iff_contDiffAt.mpr fun x =>
    contDiffAt_christoffelSecondKind (m := ∞) (n := ∞) (contDiff_gcl G).contDiffAt
      (by simp) (gcl_nondeg G x)
  have hg : ContDiff ℝ ∞ g := (hΓ.comp contDiff_fst).prodMk contDiff_snd
  have hgz : g z ∈ K := by
    change g z ∈ closedBall (0 : S) (max (C 0) 1)
    apply (mem_closedBall_zero_iff (a := g z)).mpr
    change max ‖Γ z.1‖ ‖z.2‖ ≤ _
    have h := H k G hG hell hb 0 z.1 hz
    rw [norm_iteratedFDeriv_zero] at h
    exact max_le (h.trans (le_max_left _ _)) (hvel.trans (le_max_right _ _))
  have hgb l (hl : 1 ≤ l) (hlj : l ≤ j) :
      ‖iteratedFDeriv ℝ l g z‖ ≤ L j ^ l := by
    have hZ : ‖iteratedFDeriv ℝ l (Γ ∘ Prod.fst) z‖ ≤ C l := by
      let P := ContinuousLinearMap.fst ℝ (E n) (E n)
      change ‖iteratedFDeriv ℝ l (Γ ∘ P) z‖ ≤ C l
      rw [P.iteratedFDeriv_comp_right hΓ z (by simp)]
      exact ((iteratedFDeriv ℝ l Γ z.1).norm_compContinuousLinearMap_le _).trans (by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hp : ‖P‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)
        simpa only [mul_one] using
          mul_le_mul (H k G hG hell hb l z.1 hz) hp (pow_nonneg (norm_nonneg _) _) (hC l))
    have hP : ‖iteratedFDeriv ℝ l (Prod.snd : E n × E n → E n) z‖ ≤ 1 :=
      by
        let P := ContinuousLinearMap.snd ℝ (E n) (E n)
        change ‖iteratedFDeriv ℝ l P z‖ ≤ _
        rcases Nat.eq_or_lt_of_le hl with hh | hh
        · subst l
          rw [norm_iteratedFDeriv_one, P.fderiv]
          exact ContinuousLinearMap.norm_snd_le _ _ _
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hh
          rw [hm, P.iteratedFDeriv_add_two, norm_zero]
          exact zero_le_one
    have hnorm : ‖iteratedFDeriv ℝ l g z‖ ≤ L j := by
      rw [show iteratedFDeriv ℝ l g z =
        (iteratedFDeriv ℝ l (Γ ∘ Prod.fst) z).prod
          (iteratedFDeriv ℝ l (Prod.snd : E n × E n → E n) z) from
        iteratedFDeriv_prodMk (hΓ.comp contDiff_fst).contDiffAt contDiff_snd.contDiffAt (by simp)]
      apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans (hL j))
      intro u
      rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
      apply max_le
      · exact ((iteratedFDeriv ℝ l (Γ ∘ Prod.fst) z).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (hZ.trans (by
            have := Finset.single_le_sum (fun z _ => hC z) (Finset.mem_range.mpr (by omega) : l ∈ Finset.range (j + 1))
            dsimp [L]
            linarith)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      · exact ((iteratedFDeriv ℝ l (Prod.snd : E n × E n → E n) z).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (hP.trans (hL j)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    exact hnorm.trans (le_self_pow₀ (hL j) (by omega))
  have he : scaledSpray k δ =ᶠ[𝓝 z] F ∘ g := by
    have hh : Prod.fst ⁻¹' ball (0 : E n) (5 / 8) ∈ 𝓝 z :=
      (isOpen_ball.preimage continuous_fst).mem_nhds hz
    filter_upwards [hh] with p hp
    have hΓ' (i l m : Fin n) := christoffel_eq_of_eventuallyEq
      (hG.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp)) i l m
    change δ • (p.2, -chr k p.1 p.2 p.2) = δ • (p.2, -Γ p.1 p.2 p.2)
    rw [show Γ p.1 p.2 p.2 = chr G.g p.1 p.2 p.2 from christoffelSecondKind_gcl G _ _ _]
    simp only [chr, hΓ']
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
  exact hFc j g z hgz ((hg.of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffAt) (L j) hgb j hj le_rfl

end LocalCalderon.Thm21.Geom.BG
