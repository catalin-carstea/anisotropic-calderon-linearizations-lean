module

public import Proof.LocalCalderon.GreenB0Col
import Mathlib

/-! B0, step 9: the kernel is locally `L²` off the diagonal. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.GK0
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 Metric
open scoped ContDiff Topology ENNReal NNReal

variable {n : ℕ} {L : Op n} {U : Opens (E n)} {R : (E n → ℂ) → E n → ℂ}

theorem memLp_two_of_lintegral {μ : Measure (P n)} {g : P n → ℂ} (hg : AEStronglyMeasurable g μ)
    (h : ∫⁻ p, ‖g p‖ₑ ^ (2 : ℝ) ∂μ < ⊤) : MemLp g 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  refine (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hg).2 ?_
  simpa using h

theorem lintegral_sq_le_of_eLpNorm {μ : Measure (E n)} {a : E n → ℂ}
    (ha : AEStronglyMeasurable a μ) {B : ℝ} (h : eLpNorm a 2 μ ≤ ENNReal.ofReal B) :
    ∫⁻ y, ‖a y‖ₑ ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal B ^ (2 : ℝ) := by
  have := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) ha
  simp only [NNReal.coe_ofNat] at this
  rw [← this]
  exact ENNReal.rpow_le_rpow (by simpa using h) (by norm_num)

/-- A box around an off-diagonal point on which the kernel is square integrable. -/
theorem B0Hyp.offBox (hn : 2 ≤ n) (H : B0Hyp L U R) {x₀ y₀ : E n} (hx₀ : x₀ ∈ U)
    (hy₀ : y₀ ∈ U) (hne : x₀ ≠ y₀) :
    ∃ O ∈ 𝓝 (x₀, y₀), MemLp (gK R) 2 (volume.restrict O) := by
  have := factN hn
  have := factNN hn
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 U.isOpen x₀ hx₀
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.1 U.isOpen y₀ hy₀
  have hd : 0 < dist x₀ y₀ := dist_pos.2 hne
  set ρ := min (min ε₁ ε₂) (dist x₀ y₀) / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 8 * ρ ≤ ε₁ := by
    have := min_le_left (min ε₁ ε₂) (dist x₀ y₀); have := min_le_left ε₁ ε₂; linarith
  have hρ2 : 8 * ρ ≤ ε₂ := by
    have := min_le_left (min ε₁ ε₂) (dist x₀ y₀); have := min_le_right ε₁ ε₂; linarith
  have hρd : 8 * ρ ≤ dist x₀ y₀ := by
    have := min_le_right (min ε₁ ε₂) (dist x₀ y₀); linarith
  set A' := closedBall y₀ (2 * ρ) with hA'
  have hA'c : IsCompact A' := isCompact_closedBall _ _
  have hA'U : A' ⊆ U := (closedBall_subset_ball (by linarith)).trans hb₂
  let W : Opens (E n) := ⟨(U : Set (E n)) ∩ A'ᶜ, U.isOpen.inter isClosed_closedBall.isOpen_compl⟩
  let V : Opens (E n) := ⟨ball x₀ ρ, isOpen_ball⟩
  have hVcl : closure (V : Set (E n)) ⊆ closedBall x₀ ρ := closure_ball_subset_closedBall
  have hVc : IsCompact (closure (V : Set (E n))) :=
    (isCompact_closedBall x₀ ρ).of_isClosed_subset isClosed_closure hVcl
  have hVW : closure (V : Set (E n)) ⊆ W := by
    intro x hx
    have hx' := hVcl hx
    rw [mem_closedBall] at hx'
    refine ⟨hb₁ (mem_ball.2 (by linarith)), fun hxA => ?_⟩
    rw [hA', mem_closedBall] at hxA
    have := dist_triangle x₀ x y₀
    rw [dist_comm] at hx'
    linarith
  have hS := H.solOp hA'c hA'U
  have hr : (2 : ℝ≥0) ≤ n := by exact_mod_cast hn
  have hWr : ∀ f : E n → ℂ, MemLp f 2 (volume.restrict A') → ∀ K ⊆ (W : Set (E n)),
      IsCompact K → MemLp (A'.indicator f) ((n : ℝ≥0) : ℝ≥0∞) (volume.restrict K) := by
    intro f _ K hKW hK
    have h0 : A'.indicator f =ᵐ[volume.restrict K] 0 := by
      filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
      exact indicator_of_notMem (hKW hy).2 f
    exact MemLp.zero.ae_eq h0.symm
  obtain ⟨B, hP⟩ := ptBd_of_solOp hn H.adm hA'c hS le_rfl (W := W) inter_subset_left hr
    (nr_lt hn) hWr V hVc hVW
  -- the box
  refine ⟨ball x₀ (ρ / 2) ×ˢ ball y₀ ρ,
    prod_mem_nhds (ball_mem_nhds _ (by positivity)) (ball_mem_nhds _ hρ0), ?_⟩
  have hs : ball x₀ (ρ / 2) ⊆ interior (closure (V : Set (E n))) :=
    interior_maximal ((ball_subset_ball (by linarith)).trans subset_closure) isOpen_ball
  have ht : ball y₀ ρ ⊆ interior A' :=
    interior_maximal ((ball_subset_closedBall).trans (closedBall_subset_closedBall (by linarith)))
      isOpen_ball
  have hQm : MeasurableSet (ball x₀ (ρ / 2) ×ˢ ball y₀ ρ) :=
    measurableSet_ball.prod measurableSet_ball
  have hGm := gK_aesm hA'c W.isOpen hP hVW (prod_mono hs ht) hQm
  refine memLp_two_of_lintegral hGm ?_
  have hfin_s : volume (ball x₀ (ρ / 2)) < ⊤ := measure_ball_lt_top
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _
    (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hGm.eNorm.pow_const _)]
  have hrow : ∀ x ∈ ball x₀ (ρ / 2),
      ∫⁻ y in ball y₀ ρ, ‖gK R (x, y)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal B ^ (2 : ℝ) := by
    intro x hx
    have hxV : x ∈ closure (V : Set (E n)) := interior_subset (hs hx)
    obtain ⟨a, ha, hab, -, hae, -⟩ := row_rep hA'c (by norm_num) hP hVW hxV
    have h22 : (2 : ℝ≥0∞).conjExponent = 2 := ENNReal.HolderConjugate.conjExponent_eq
    rw [h22] at ha hab
    calc ∫⁻ y in ball y₀ ρ, ‖gK R (x, y)‖ₑ ^ (2 : ℝ)
        = ∫⁻ y in ball y₀ ρ, ‖a y‖ₑ ^ (2 : ℝ) := by
          refine setLIntegral_congr_fun_ae measurableSet_ball ?_
          filter_upwards [hae] with y hy hyt
          rw [hy (ht hyt)]
      _ ≤ ∫⁻ y in A', ‖a y‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_set (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by linarith)))
      _ ≤ ENNReal.ofReal B ^ (2 : ℝ) := lintegral_sq_le_of_eLpNorm ha.aestronglyMeasurable hab
  calc ∫⁻ x in ball x₀ (ρ / 2), ∫⁻ y in ball y₀ ρ, ‖gK R (x, y)‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ _x in ball x₀ (ρ / 2), ENNReal.ofReal B ^ (2 : ℝ) :=
        setLIntegral_mono measurable_const hrow
    _ = ENNReal.ofReal B ^ (2 : ℝ) * volume (ball x₀ (ρ / 2)) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        ENNReal.ofReal_ne_top) hfin_s

theorem memLp_restrict_biUnion {g : P n → ℂ} {O : P n → Set (P n)} (t : Finset (P n))
    (h : ∀ p ∈ t, MemLp g 2 (volume.restrict (O p))) :
    MemLp g 2 (volume.restrict (⋃ p ∈ t, O p)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    refine MemLp.mono_measure (Measure.restrict_union_le _ _) ?_
    exact (h a (Finset.mem_insert_self _ _)).add_measure
      (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

/-- **Off-diagonal local `L²`.** -/
theorem B0Hyp.offDiag_l2 (hn : 2 ≤ n) (H : B0Hyp L U R) :
    L2LocOn (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ offDiag) (gK R) := by
  intro Q hQ hQc
  have hbox : ∀ p ∈ Q, ∃ O ∈ 𝓝 p, MemLp (gK R) 2 (volume.restrict O) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hQ hp
    obtain ⟨x, y⟩ := p
    exact H.offBox hn h1 h2 h3
  choose O hO hOm using hbox
  classical
  let O' : P n → Set (P n) := fun p => if h : p ∈ Q then O p h else univ
  obtain ⟨t, htQ, hcov⟩ := hQc.elim_nhds_subcover O' fun p hp => by
    simp only [O', dite_eq_left hp]; exact hO p hp
  refine (memLp_restrict_biUnion t fun p hp => ?_).mono_measure (Measure.restrict_mono hcov le_rfl)
  simp only [O', dite_eq_left (htQ p hp)]
  exact hOm p (htQ p hp)

end LocalCalderon.Thm21.GK0
