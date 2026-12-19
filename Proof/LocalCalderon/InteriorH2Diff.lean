module

public import Proof.LocalCalderon.InteriorH2L2
import Mathlib

/-! The energy estimate for differences of mollifications. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.IH
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal ComplexConjugate

variable {n : ℕ}

/-- Data of the core regularity theorem: an `L²` solution of the divergence form equation on the
open set `O`. -/
structure T1Hyp (m : E n → Matrix (Fin n) (Fin n) ℝ) (v G : E n → ℂ) (H : Fin n → E n → ℂ)
    (O : Set (E n)) : Prop where
  hm : MCoef m
  hv : MemLp v 2 volume
  hG : MemLp G 2 volume
  hH : ∀ i, MemLp (H i) 2 volume
  weak : ∀ φ : E n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O → WeakAt m v G H φ

theorem psi_contDiff {ρ : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : E n) : ContDiff ℝ ∞ (psi ρ x) :=
  Complex.ofRealCLM.contDiff.comp (hρ.comp (contDiff_const.sub contDiff_id))

theorem tsupport_psi_subset {ρ : E n → ℝ} {r : ℝ} (h : tsupport ρ ⊆ Metric.closedBall 0 r) (x : E n) :
    tsupport (psi ρ x) ⊆ Metric.closedBall x r := by
  refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
  have h1 : ρ (x - y) ≠ 0 := by simpa [psi] using hy
  have h2 := h (subset_tsupport _ h1)
  rw [Metric.mem_closedBall, dist_zero_right] at h2
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
  exact h2

theorem psi_compact {ρ : E n → ℝ} {r : ℝ} (h : tsupport ρ ⊆ Metric.closedBall 0 r) (x : E n) :
    HasCompactSupport (psi ρ x) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r)
    ((subset_tsupport _).trans (tsupport_psi_subset h x))

theorem exists_bound (hm : MCoef m) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x i k, |m x i k| ≤ M := by
  have : ∀ i k, ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |m x i k| ≤ B := fun i k => by
    obtain ⟨B, hB⟩ := (hm.compact i k).exists_bound_of_continuous (hm.smooth i k).continuous
    refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
    have := hB x
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  choose B hB0 hB using this
  refine ⟨∑ i, ∑ k, B i k, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hB0 i k,
    fun x i k => ?_⟩
  refine (hB i k x).trans ?_
  calc B i k ≤ ∑ k', B i k' :=
        Finset.single_le_sum (f := fun k' => B i k') (fun k' _ => hB0 i k') (Finset.mem_univ k)
    _ ≤ ∑ i', ∑ k', B i' k' :=
        Finset.single_le_sum (f := fun i' => ∑ k', B i' k')
          (fun i' _ => Finset.sum_nonneg fun k' _ => hB0 i' k') (Finset.mem_univ i)

theorem flux_sub {a b : E n → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (i : Fin n) :
    flux m (fun z => a z - b z) i = fun z => flux m a i z - flux m b i z := by
  funext z
  unfold flux
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d1_sub ((ha.differentiable (by simp)) z) ((hb.differentiable (by simp)) z), mul_sub]

theorem contDiff_Hmol (hm : MCoef m) {ρ : E n → ℝ} (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ ∞ ρ)
    {v : E n → ℂ} (hv : MemLp v 2 volume) {H : Fin n → E n → ℂ} (hH : ∀ i, MemLp (H i) 2 volume)
    (i : Fin n) : ContDiff ℝ ∞ (Hmol m ρ v H i) := by
  have hvl : LocallyIntegrable v volume := hv.locallyIntegrable (by norm_num)
  have h1 := contDiff_mol hρc hρ ((hH i).locallyIntegrable (by norm_num))
  have h2 : ContDiff ℝ ∞ (fun x => ∑ k, cm m ρ v i k x) :=
    ContDiff.sum fun k _ => contDiff_cm hm hρc hρ hvl i k
  have h3 := contDiff_mol hρc hρ ((memLp_nuv_mul hm hv i).locallyIntegrable (by norm_num))
  exact (h1.add h2).sub h3

theorem weak_kern (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {x : E n}
    (hx : Metric.closedBall x δ ⊆ O) :
    WeakAt m v G H (psi (kern δ hδ j) x) := by
  have hts : tsupport (kern (n := n) δ hδ j) ⊆ Metric.closedBall 0 δ := by
    rw [ContDiffBump.tsupport_normed_eq]
    exact Metric.closedBall_subset_closedBall (bumpSeq_rOut_le δ hδ j)
  exact H1.weak _ (psi_contDiff (kern_smooth δ hδ j) x) (psi_compact hts x)
    ((tsupport_psi_subset hts x).trans hx)

theorem identity_kern (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {x : E n}
    (hx : Metric.closedBall x δ ⊆ O) :
    -∑ i, d1 (flux m (mol (kern δ hδ j) v) i) i x = mol (kern δ hδ j) G x +
      ∑ i, d1 (Hmol m (kern δ hδ j) v H i) i x :=
  identity_at H1.hm (kern_compact δ hδ j) (kern_smooth δ hδ j)
    (H1.hv.locallyIntegrable (by norm_num)) (H1.hG.locallyIntegrable (by norm_num))
    (fun i => (H1.hH i).locallyIntegrable (by norm_num)) x (weak_kern H1 hδ j hx)

theorem diff_estimate (H1 : T1Hyp m v G H O) {δ : ℝ} (hδ : 0 < δ) {ζ : E n → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) {M Bz B1 lam : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x i k, |m x i k| ≤ M) (hBz : 0 ≤ Bz) (hB1 : 0 ≤ B1) (hz : ∀ x, |ζ x| ≤ Bz)
    (hdz : ∀ x i, |d1 ζ i x| ≤ B1) (hlam : 0 < lam)
    (hc : ∀ x ∈ tsupport ζ, ∀ ξ : Fin n → ℝ, lam * ∑ k, ξ k ^ 2 ≤ qf m x ξ)
    (hO : ∀ x ∈ tsupport ζ, Metric.closedBall x δ ⊆ O) (j l : ℕ) :
    ∫ x, ζ x ^ 2 * ∑ k, ‖d1 (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) k x‖ ^ 2 ≤
      (4 * pwC n lam M Bz B1 / (3 * lam)) * ∫ x in tsupport ζ,
        (‖mol (kern δ hδ j) v x - mol (kern δ hδ l) v x‖ ^ 2 +
          ‖mol (kern δ hδ j) G x - mol (kern δ hδ l) G x‖ ^ 2 +
          ∑ i, ‖Hmol m (kern δ hδ j) v H i x - Hmol m (kern δ hδ l) v H i x‖ ^ 2) := by
  have hm := H1.hm
  have hvl : LocallyIntegrable v volume := H1.hv.locallyIntegrable (by norm_num)
  have hGl : LocallyIntegrable G volume := H1.hG.locallyIntegrable (by norm_num)
  have hwj := contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hvl
  have hwl := contDiff_mol (kern_compact (n := n) δ hδ l) (kern_smooth δ hδ l) hvl
  have hGj := contDiff_mol (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) hGl
  have hGlc := contDiff_mol (kern_compact (n := n) δ hδ l) (kern_smooth δ hδ l) hGl
  have hHj := contDiff_Hmol hm (kern_compact (n := n) δ hδ j) (kern_smooth δ hδ j) H1.hv H1.hH
  have hHl := contDiff_Hmol hm (kern_compact (n := n) δ hδ l) (kern_smooth δ hδ l) H1.hv H1.hH
  refine energy_estimate hm hM0 hM hζ hζc hBz hB1 hz hdz hlam hc
    (w := fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z)
    (G' := fun z => mol (kern δ hδ j) G z - mol (kern δ hδ l) G z)
    (H' := fun i z => Hmol m (kern δ hδ j) v H i z - Hmol m (kern δ hδ l) v H i z)
    (hwj.sub hwl) (hGj.continuous.sub hGlc.continuous) (fun i => (hHj i).sub (hHl i)) ?_
  intro x hx
  have ej := identity_kern H1 hδ j (hO x hx)
  have el := identity_kern H1 hδ l (hO x hx)
  have hfd : ∀ a : E n → ℂ, ContDiff ℝ ∞ a → ∀ i, DifferentiableAt ℝ (flux m a i) x :=
    fun a ha i => ((contDiff_flux hm ha i).differentiable (by simp)) x
  have e1 : ∀ i, d1 (flux m (fun z => mol (kern δ hδ j) v z - mol (kern δ hδ l) v z) i) i x =
      d1 (flux m (mol (kern δ hδ j) v) i) i x - d1 (flux m (mol (kern δ hδ l) v) i) i x := by
    intro i
    rw [flux_sub hwj hwl i]
    exact d1_sub (hfd _ hwj i) (hfd _ hwl i) i
  have e2 : ∀ i, d1 (fun z => Hmol m (kern δ hδ j) v H i z - Hmol m (kern δ hδ l) v H i z) i x =
      d1 (Hmol m (kern δ hδ j) v H i) i x - d1 (Hmol m (kern δ hδ l) v H i) i x := fun i =>
    d1_sub ((hHj i).differentiable (by simp) x) ((hHl i).differentiable (by simp) x) i
  simp only [e1, e2, Finset.sum_sub_distrib]
  linear_combination ej - el

end LocalCalderon.Thm21.IH
