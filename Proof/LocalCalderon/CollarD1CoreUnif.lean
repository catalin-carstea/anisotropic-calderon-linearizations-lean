module

public import Proof.LocalCalderon.CollarD1CoreAsm1
import Mathlib

/-! # D1 core: uniform bounds from compactness -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.Construct
open Set Filter Topology
open scoped ContDiff NNReal Matrix
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
set_option linter.unusedVariables false

theorem continuousOn_finset_sum' {X : Type*} [TopologicalSpace X] {ι : Type*} {s : Set X}
    {f : ι → X → ℝ} {t : Finset ι} (h : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem unif_bound {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : E n × ℝ → F) {O : Set (E n × ℝ)} (hO : IsOpen O) (hG : ContDiffOn ℝ ∞ G O)
    {ρ' L : ℝ} (hsub : Metric.closedBall (0 : E n) ρ' ×ˢ Icc (0 : ℝ) L ⊆ O) (k : ℕ) :
    ∃ C, ∀ x : E n, ∀ lam : ℝ, ‖x‖ ≤ ρ' → lam ∈ Icc (0 : ℝ) L →
      ‖iteratedFDeriv ℝ k (fun z => G (z, lam)) x‖ ≤ C := by
  have hK : IsCompact (Metric.closedBall (0 : E n) ρ' ×ˢ Icc (0 : ℝ) L) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv hO hG hK hsub k
  refine ⟨C, fun x lam hx hl => ?_⟩
  have hq : (x, lam) ∈ Metric.closedBall (0 : E n) ρ' ×ˢ Icc (0 : ℝ) L :=
    ⟨mem_closedBall_zero_iff.mpr hx, hl⟩
  exact (norm_iteratedFDeriv_slice_le hO hG (hsub hq) k).trans (hC _ hq)

theorem elliptic_unif {n : ℕ} {U : Set (E n)} {g : MetricField n} (hg : SmoothElliptic U g)
    {ρ' : ℝ} (hsub : Metric.closedBall (0 : E n) ρ' ⊆ U) :
    ∃ m > (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : E n) ρ', ∀ v : E n, m * ‖v‖ ^ 2 ≤ gIn g z v v := by
  let S : Set (E n × E n) := Metric.closedBall (0 : E n) ρ' ×ˢ Metric.sphere (0 : E n) 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hcont : ContinuousOn (fun q : E n × E n => gIn g q.1 q.2 q.2) S := by
    have hg1 : ∀ i j, ContinuousOn (fun z => g z i j) (Metric.closedBall (0 : E n) ρ') :=
      fun i j => ((hg.1 i j).mono hsub).continuousOn
    unfold gIn gInner
    refine continuousOn_finset_sum' fun i _ => continuousOn_finset_sum' fun j _ => ?_
    refine ((((hg1 i j).comp continuousOn_fst (fun q (hq : q ∈ S) => (show q.1 ∈ Metric.closedBall (0 : E n) ρ' from hq.1))).mul ?_).mul ?_)
    · exact (continuous_apply i |>.comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_snd)).continuousOn
    · exact (continuous_apply j |>.comp (PiLp.continuous_ofLp 2 _ |>.comp continuous_snd)).continuousOn
  by_cases hne : S.Nonempty
  · obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne hcont
    have hq' : q.1 ∈ Metric.closedBall (0 : E n) ρ' ∧ q.2 ∈ Metric.sphere (0 : E n) 1 := hq
    have hpos : 0 < gIn g q.1 q.2 q.2 := by
      have hP := hg.2 q.1 (hsub hq'.1)
      have hv : q.2 ≠ 0 := by
        intro h; have := hq'.2; rw [h] at this; simp at this
      have := hP.dotProduct_mulVec_pos (x := fun i => q.2 i) (by
        intro h; apply hv; ext i; exact congrFun h i)
      unfold gIn
      rw [D1.gInner_eq]
      simpa [star_trivial] using this
    refine ⟨_, hpos, fun z hz v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [gIn, gInner]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul]; simp [hn.ne']
      have h1 : gIn g q.1 q.2 q.2 ≤ gIn g z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
        hmin (show (z, ‖v‖⁻¹ • v) ∈ S from ⟨hz, by simpa using hu⟩)
      have h2 : gIn g z v v = ‖v‖ ^ 2 * gIn g z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
        unfold gIn gInner
        simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        field_simp
      rw [h2]
      calc gIn g q.1 q.2 q.2 * ‖v‖ ^ 2 = ‖v‖ ^ 2 * gIn g q.1 q.2 q.2 := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine ⟨1, one_pos, fun z hz v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp [gIn, gInner]
    · exfalso
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul]; simp [hn.ne']
      exact hne ⟨(z, ‖v‖⁻¹ • v), hz, by simpa using hu⟩

end LocalCalderon.Thm21.Geom.Construct
