module

public import Proof.LocalCalderon.CollarBGUFirstJet
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.BG
open LocalCalderon.Thm21 Set Metric Filter TauCeti
open scoped ContDiff Topology
variable {n : ℕ}

local instance sq_metric_form_normed (n : ℕ) :
    NormedAddCommGroup (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance
local instance sq_metric_form_space (n : ℕ) :
    NormedSpace ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := inferInstance

/-- The squared distance has uniform positive-order jet bounds on the
short-pair domain, including its diagonal. -/
theorem uniform_squared_distance_jets (Λ : ℝ) (B : ℕ → ℝ) (hΛ : 0 < Λ) :
    ∃ r > (0 : ℝ), ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ k : MetricField n,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => k x a b) (ball 0 1)) →
      (∀ x ∈ ball (0 : E n) 1, (k x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ v : E n,
        Λ⁻¹ * ‖v‖ ^ 2 ≤ gIn k x v v ∧ gIn k x v v ≤ Λ * ‖v‖ ^ 2) →
      (∀ j a b, ∀ x ∈ ball (0 : E n) 1, ‖iteratedFDeriv ℝ j (fun y => k y a b) x‖ ≤ B j) →
      let d2 := fun q : E n × E n => cdist k (ball 0 1) q.1 q.2 ^ 2
      ContDiffOn ℝ ∞ d2 (shortPairs n r) ∧
        ∀ j, 1 ≤ j → ∀ p ∈ shortPairs n r, ‖iteratedFDeriv ℝ j d2 p‖ ≤ C j := by
  obtain ⟨r, hr, C, hC, H⟩ := uniform_smooth_distance_coordinates (n := n) Λ B hΛ
  let S := (E n →L[ℝ] E n →L[ℝ] ℝ) × E n
  let : FiniteDimensional ℝ (E n →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (E n →L[ℝ] E n →L[ℝ] ℝ) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ S := inferInstanceAs (FiniteDimensional ℝ ((E n →L[ℝ] E n →L[ℝ] ℝ) × E n))
  let : ProperSpace S := FiniteDimensional.proper ℝ S
  let A j := (∑ p : Fin n × Fin n, ‖metricBasis n p‖) * |B j|
  have hA (j : ℕ) : 0 ≤ A j := by dsimp [A]; positivity
  let K := closedBall (0 : S) (max (A 0) (2 * r))
  let Q : S → ℝ := fun u => u.1 u.2 u.2
  have hQ : ContDiff ℝ ∞ Q := (contDiff_fst.clm_apply contDiff_snd).clm_apply contDiff_snd
  have hK : IsCompact K := isCompact_closedBall _ _
  choose M hM hMQ using fun j : ℕ =>
    hK.exists_norm_iteratedFDeriv_comp_le_mul_pow (𝕜 := ℝ) (E := E n × E n) (m := j)
      isOpen_univ (subset_univ _) ((hQ.of_le (by simp : (j : ℕ∞ω) ≤ ∞)).contDiffOn)
  let L j := 1 + ∑ l ∈ Finset.range (j + 1), (A l + C l)
  have hL j : 1 ≤ L j := le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => add_nonneg (hA l) (hC l))
  refine ⟨r, hr, fun j => (M j * L j) ^ j, fun j => pow_nonneg
    (mul_nonneg (zero_le_one.trans (hM j)) (zero_le_one.trans (hL j))) j, ?_⟩
  intro k hs hm he hb
  obtain ⟨G, V, hG, hV, hv, hd⟩ := H k hs hm he hb
  have hcoer x hx v := (mul_nonneg (inv_nonneg.mpr hΛ.le) (sq_nonneg ‖v‖)).trans (he x hx v).1
  have hsq := squared_distance_contDiffOn k hs hcoer V hV (fun p hp => (hd p hp).1)
  refine ⟨hsq, ?_⟩
  intro j hj p hp
  let g : E n × E n → S := fun q => (gcl G q.1, V q)
  have hx : p.1 ∈ ball (0 : E n) (5 / 8) := ball_subset_ball (by norm_num) hp.1
  have hx₁ : p.1 ∈ ball (0 : E n) 1 := ball_subset_ball (by norm_num) hp.1
  have heq := (hG.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx))
  have hgcl l : ‖iteratedFDeriv ℝ l (gcl G) p.1‖ ≤ A l := by
    apply norm_metric_bilinear_jet_le
    intro i j'
    have hloc : (fun x => G.g x i j') =ᶠ[𝓝 p.1] fun x => k x i j' :=
      heq.mono fun x h => congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j') h
    rw [(hloc.iteratedFDeriv (𝕜 := ℝ) l).self_of_nhds]
    exact (hb l i j' p.1 hx₁).trans (le_abs_self (B l))
  have hgK : g p ∈ K := by
    change g p ∈ closedBall (0 : S) _
    apply (mem_closedBall_zero_iff (a := g p)).mpr
    change max ‖gcl G p.1‖ ‖V p‖ ≤ _
    have h0 := hgcl 0
    rw [norm_iteratedFDeriv_zero] at h0
    exact max_le (h0.trans (le_max_left _ _)) (((hd p hp).2.2.1.trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hp.2).le (by norm_num))).trans (le_max_right _ _))
  have hV' := hV.contDiffAt ((isOpen_shortPairs n r).mem_nhds hp)
  have hgf : ContDiff ℝ ∞ (gcl G ∘ (Prod.fst : E n × E n → E n)) :=
    (contDiff_gcl G).comp contDiff_fst
  have hg : ContDiffAt ℝ ∞ g p := hgf.contDiffAt.prodMk hV'
  have hjets l (hl : 1 ≤ l) (hlj : l ≤ j) : ‖iteratedFDeriv ℝ l g p‖ ≤ L j ^ l := by
    have hleft : ‖iteratedFDeriv ℝ l (gcl G ∘ (Prod.fst : E n × E n → E n)) p‖ ≤ A l := by
      let P := ContinuousLinearMap.fst ℝ (E n) (E n)
      change ‖iteratedFDeriv ℝ l (gcl G ∘ P) p‖ ≤ _
      rw [P.iteratedFDeriv_comp_right (contDiff_gcl G) p (by simp)]
      refine ((iteratedFDeriv ℝ l (gcl G) p.1).norm_compContinuousLinearMap_le _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simpa only [mul_one] using mul_le_mul (hgcl l)
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ (E n) (E n)))
        (pow_nonneg (norm_nonneg _) _) (hA l)
    have hAl : A l + C l ≤ L j := by
      have hh := Finset.single_le_sum (fun i _ => add_nonneg (hA i) (hC i))
        (Finset.mem_range.mpr (by omega) : l ∈ Finset.range (j + 1))
      dsimp [L]
      linarith
    have hL' : ‖iteratedFDeriv ℝ l g p‖ ≤ L j := by
      rw [show iteratedFDeriv ℝ l g p = _ from
        iteratedFDeriv_prodMk hgf.contDiffAt hV' (by simp)]
      apply ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans (hL j))
      intro u
      rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def]
      apply max_le
      · exact ((iteratedFDeriv ℝ l (gcl G ∘ Prod.fst) p).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right (hleft.trans ((le_add_of_nonneg_right (hC l)).trans hAl))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      · exact ((iteratedFDeriv ℝ l V p).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right ((hv l hl p hp).trans ((le_add_of_nonneg_left (hA l)).trans hAl))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    exact hL'.trans (le_self_pow₀ (hL j) (by omega))
  have hformula : (fun q : E n × E n => cdist k (ball 0 1) q.1 q.2 ^ 2) =ᶠ[𝓝 p] Q ∘ g := by
    filter_upwards [(isOpen_shortPairs n r).mem_nhds hp] with q hq
    have hmain : q.1 ∈ ball (0 : E n) (5 / 8) := ball_subset_ball (by norm_num) hq.1
    change cdist k (ball 0 1) q.1 q.2 ^ 2 = gcl G q.1 (V q) (V q)
    rw [(hd q hq).1, gNorm, Real.sq_sqrt (hcoer _ (ball_subset_ball (by norm_num) hq.1) _),
      gcl_apply]
    simp only [gIn, gInner, hG hmain]
  change ‖iteratedFDeriv ℝ j (fun q : E n × E n => cdist k (ball 0 1) q.1 q.2 ^ 2) p‖ ≤ _
  rw [(hformula.iteratedFDeriv (𝕜 := ℝ) j).self_of_nhds]
  exact hMQ j g p hgK (hg.of_le (by simp)) (L j) hjets j hj le_rfl

end LocalCalderon.Thm21.Geom.BG
