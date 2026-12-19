module

public import Proof.LocalCalderon.GlobalN1C1Stmt
public import Proof.LocalCalderon.GlobalN1C1Flow
import Proof.LocalCalderon.Volume
import Proof.LocalCalderon.TransportExt
import Mathlib

/-!
# N1.C1: existence of boundary normal charts

Proof of `exists_boundary_normal_chart : ExistsBoundaryNormalChartStmt n M`. In the chart
`e = extChartAt (𝓡∂ n) x` the coefficients `coeff g x` are extended to a smooth symmetric field
near `e x`, the Euclidean normal flow of `GlobalN1C1Flow` is applied, and the chart is
`φ = e.symm ∘ Ψ` on `ball y₀ ρ ∩ halfSpace n`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology _root_.Metric

namespace LocalCalderon.GlobalN1.C1
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- Smooth symmetric extension of the chart coefficients near a point of the chart target. -/
theorem exists_coeff_ext (g : Metric n M) (x : M) {y₀ : E n} {r : ℝ} (hr : 0 < r)
    (hsub : ball y₀ r ∩ range (𝓡∂ n) ⊆ (extChartAt (𝓡∂ n) x).target) :
    ∃ G : E n → Matrix (Fin n) (Fin n) ℝ, (∀ i j, ContDiff ℝ ∞ (fun y => G y i j)) ∧
      (∀ y i j, G y i j = G y j i) ∧
      ∀ y ∈ ball y₀ (r / 4) ∩ range (𝓡∂ n), G y = coeff g x y := by
  let χ : ContDiffBump y₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hF : ∀ i j, ContDiffOn ℝ ∞ (fun y => χ y * coeff g x y i j) (range (𝓡∂ n)) := by
    intro i j y hy
    by_cases hb : y ∈ ball y₀ r
    · have hmem : (extChartAt (𝓡∂ n) x).target ∈ 𝓝[range (𝓡∂ n)] y :=
        mem_of_superset (inter_range_mem_nhdsWithin isOpen_ball hb) hsub
      have hc := (coeff_contDiffOn g x i j) y (hsub ⟨hb, hy⟩)
      exact ((χ.contDiff.contDiffWithinAt).mul hc).mono_of_mem_nhdsWithin hmem
    · have hns : y ∉ tsupport χ := by
        rw [χ.tsupport_eq]; intro h; apply hb
        rw [mem_closedBall] at h; rw [mem_ball]
        have : χ.rOut = r / 2 := rfl
        linarith
      have hz : (fun y => χ y * coeff g x y i j) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hns] with z hz
        simp [hz]
      exact contDiffWithinAt_const.congr_of_eventuallyEq (nhdsWithin_le_nhds hz)
        hz.self_of_nhds
  choose F hFs hFe using fun i j => exists_contDiff_eqOn_range' (hF i j)
  refine ⟨fun y i j => (F i j y + F j i y) / 2, fun i j => ((hFs i j).add (hFs j i)).div_const 2,
    fun y i j => by ring, ?_⟩
  rintro y ⟨hb, hy⟩
  have hχ : χ y = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall]; exact le_of_lt hb)
  have hb' : y ∈ ball y₀ r := ball_subset_ball (by linarith) hb
  have hsym := (coeff_posDef g x (hsub ⟨hb', hy⟩)).1
  ext i j
  have h1 := hFe i j hy
  have h2 := hFe j i hy
  simp only at h1 h2
  show (F i j y + F j i y) / 2 = _
  rw [h1, h2, hχ, one_mul, one_mul]
  have := hsym.apply i j
  simp only [star_trivial] at this
  rw [this]; ring


theorem inner_expand (g : Metric n M) (q : M) (D : E n →L[ℝ] TangentSpace (𝓡∂ n) q)
    (v w : E n) :
    g.inner q (D v) (D w) =
      ∑ a, ∑ b, g.inner q (D (axis a)) (D (axis b)) * v a * w b := by
  conv_lhs => rw [eq_sum_axis v, eq_sum_axis w]
  simp only [map_sum, map_smul]
  simp [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem halfSpace_convex : Convex ℝ (halfSpace n) := by
  intro a ha b hb s t hs ht _
  change 0 ≤ (s • a + t • b) 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)

theorem halfSpace_eq_range : halfSpace n = range (𝓡∂ n) := by
  rw [range_modelWithCornersEuclideanHalfSpace]; rfl

theorem uniqueDiffOn_ball_half {y₀ : E n} {ρ : ℝ} (hρ : 0 < ρ) (h0 : 0 ≤ y₀ 0) :
    UniqueDiffOn ℝ (ball y₀ ρ ∩ halfSpace n) := by
  refine uniqueDiffOn_convex ((convex_ball _ _).inter halfSpace_convex) ?_
  refine ⟨y₀ + (ρ / 2) • (axis 0 : E n), ?_⟩
  have hO : IsOpen (ball y₀ ρ ∩ {z : E n | 0 < z 0}) :=
    isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  have hs : ball y₀ ρ ∩ {z : E n | 0 < z 0} ⊆ ball y₀ ρ ∩ halfSpace n :=
    fun z hz => ⟨hz.1, show 0 ≤ z 0 from le_of_lt hz.2⟩
  refine interior_maximal hs hO ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp [axis, abs_of_pos hρ]
    linarith
  · simp [axis]
    linarith


theorem boundaryNormalChart_nonempty (g : Metric n M) (Γ : Set M) (hΓ : Patch n Γ) (x : M)
    (hx : x ∈ Γ) : Nonempty (BoundaryNormalChart g Γ x) := by
  set e := extChartAt (𝓡∂ n) x with he_def
  set y₀ := e x with hy₀_def
  have hxb : x ∈ (𝓡∂ n).boundary M := hΓ.2.1 hx
  have h0 : y₀ 0 = 0 := by
    have h := (ModelWithCorners.isBoundaryPoint_iff (I := 𝓡∂ n) (x := x)).mp hxb
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h
    exact h.symm
  obtain ⟨t, ht, htΓ⟩ := isOpen_induced_iff.mp hΓ.2.2
  have hxt : x ∈ t := by
    have : (⟨x, hxb⟩ : (𝓡∂ n).boundary M) ∈ ((↑) ⁻¹' Γ : Set ((𝓡∂ n).boundary M)) := hx
    rw [← htΓ] at this; exact this
  have htΓ' : ∀ z ∈ t, z ∈ (𝓡∂ n).boundary M → z ∈ Γ := by
    intro z hz hzb
    have : (⟨z, hzb⟩ : (𝓡∂ n).boundary M) ∈ ((↑) ⁻¹' t : Set ((𝓡∂ n).boundary M)) := hz
    rw [htΓ] at this; exact this
  have hnhds : e.target ∩ e.symm ⁻¹' t ∈ 𝓝[range (𝓡∂ n)] y₀ :=
    inter_mem (extChartAt_target_mem_nhdsWithin x)
      (nhdsWithin_le_nhds (extChartAt_preimage_mem_nhds' (mem_extChartAt_source x)
        (ht.mem_nhds hxt)))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  obtain ⟨G, hGs, hGsym, hGeq⟩ := exists_coeff_ext g x hr (fun y hy => (hsub hy).1)
  have hy₀r : y₀ ∈ range (𝓡∂ n) := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hy₀b : y₀ ∈ ball y₀ (r / 4) ∩ range (𝓡∂ n) := ⟨mem_ball_self (by positivity), hy₀r⟩
  have hpd : (G y₀).PosDef := by
    rw [hGeq y₀ hy₀b]; exact coeff_posDef g x (mem_extChartAt_target x)
  have hGc : Continuous (fun y => (G y).det) :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => (hGs i j).continuous)
  set Ω := ball y₀ (r / 4) ∩ {y | (G y).det ≠ 0} with hΩ_def
  have hΩ : IsOpen Ω := isOpen_ball.inter (hGc.isOpen_preimage _ isOpen_compl_singleton)
  obtain ⟨ρ, Ψ, Φ, hρ, hΨs, hΨo, hΦs, hΦΨ, hΨsub, hface, hpos, hneg, hgauss⟩ :=
    euclid_normal_chart hΩ (fun i j => (hGs i j).contDiffOn) (fun y _ i j => hGsym y i j)
      (fun y hy => hy.2) ⟨mem_ball_self (by positivity), hpd.det_pos.ne'⟩ h0
      hpd.inv.diag_pos univ_mem
  set S := ball y₀ ρ ∩ halfSpace n with hS_def
  have hΨS : ∀ y ∈ S, 0 ≤ Ψ y 0 := by
    rintro y ⟨hy, hy0⟩
    rcases (show 0 ≤ y 0 from hy0).lt_or_eq with h | h
    · exact (hpos y hy h).le
    · rw [hface y h.symm]; exact h.le
  have hΨmem : ∀ y ∈ ball y₀ ρ, Ψ y ∈ ball y₀ (r / 4) := fun y hy => (hΨsub ⟨y, hy, rfl⟩).2.1
  have hΨrange : ∀ y ∈ S, Ψ y ∈ range (𝓡∂ n) := fun y hy => by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hΨS y hy
  have hball_sub : ball y₀ (r / 4) ⊆ ball y₀ r := ball_subset_ball (by linarith)
  have hΨtgt : ∀ y ∈ S, Ψ y ∈ e.target ∧ e.symm (Ψ y) ∈ t := fun y hy =>
    hsub ⟨hball_sub (hΨmem y hy.1), hΨrange y hy⟩
  have hGΨ : ∀ y ∈ S, G (Ψ y) = coeff g x (Ψ y) := fun y hy =>
    hGeq _ ⟨hΨmem y hy.1, hΨrange y hy⟩
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_ball_half hρ (le_of_eq h0.symm)
  -- the pulled-back metric
  have hpull : ∀ y ∈ S, ∀ i k, pullMetricWithin g (e.symm ∘ Ψ) S y i k =
      gq (G (Ψ y)) (fderiv ℝ Ψ y (axis i)) (fderiv ℝ Ψ y (axis k)) := by
    intro y hy i k
    have hdΨ : DifferentiableAt ℝ Ψ y :=
      (hΨs.contDiffAt (isOpen_ball.mem_nhds hy.1)).differentiableAt (by simp)
    have hg : MDifferentiableWithinAt 𝓘(ℝ, E n) (𝓡∂ n) e.symm (range (𝓡∂ n)) (Ψ y) := by
      have hmem : e.target ∈ 𝓝[range (𝓡∂ n)] (Ψ y) :=
        mem_of_superset (inter_range_mem_nhdsWithin isOpen_ball
          (hball_sub (hΨmem y hy.1))) (fun z hz => (hsub hz).1)
      exact (((contMDiffOn_extChartAt_symm (n := ∞) x) (Ψ y) (hΨtgt y hy).1).mono_of_mem_nhdsWithin
        hmem).mdifferentiableWithinAt (by simp)
    have hf : MDifferentiableWithinAt 𝓘(ℝ, E n) 𝓘(ℝ, E n) Ψ S y :=
      mdifferentiableWithinAt_iff_differentiableWithinAt.mpr hdΨ.differentiableWithinAt
    have hcomp := mfderivWithin_comp y hg hf (fun z hz => hΨrange z hz)
      (hUD y hy).uniqueMDiffWithinAt
    have hΨd : ∀ v, mfderivWithin 𝓘(ℝ, E n) 𝓘(ℝ, E n) Ψ S y v = fderiv ℝ Ψ y v := by
      intro v
      rw [mfderivWithin_eq_fderivWithin, hdΨ.fderivWithin (hUD y hy)]
      rfl
    have hD : ∀ v : E n, mfderivWithin 𝓘(ℝ, E n) (𝓡∂ n) (e.symm ∘ Ψ) S y v =
        mfderivWithin 𝓘(ℝ, E n) (𝓡∂ n) e.symm (range (𝓡∂ n)) (Ψ y) (fderiv ℝ Ψ y v) := by
      intro v
      rw [hcomp]
      exact congrArg (mfderivWithin 𝓘(ℝ, E n) (𝓡∂ n) e.symm (range (𝓡∂ n)) (Ψ y)) (hΨd v)
    unfold pullMetricWithin
    rw [hD, hD]
    refine (inner_expand g (e.symm (Ψ y))
      (mfderivWithin 𝓘(ℝ, E n) (𝓡∂ n) e.symm (range (𝓡∂ n)) (Ψ y))
      (fderiv ℝ Ψ y (axis i)) (fderiv ℝ Ψ y (axis k))).trans ?_
    rw [hGΨ y hy]
    rfl
  have hsrc : ∀ y ∈ S, e.symm (Ψ y) ∈ e.source := fun y hy => e.map_target (hΨtgt y hy).1
  have hright : ∀ y ∈ S, e (e.symm (Ψ y)) = Ψ y := fun y hy => e.right_inv (hΨtgt y hy).1
  have himage : (e.symm ∘ Ψ) '' S = e.source ∩ e ⁻¹' (Ψ '' ball y₀ ρ) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hsrc y hy, y, hy.1, (hright y hy).symm⟩
    · rintro ⟨hz, y, hy, hyz⟩
      have hzr : e z ∈ range (𝓡∂ n) := extChartAt_target_subset_range x (e.map_source hz)
      rw [range_modelWithCornersEuclideanHalfSpace] at hzr
      have hy0 : 0 ≤ y 0 := by
        by_contra hc
        have := hneg y hy (lt_of_not_ge hc)
        rw [hyz] at this
        exact absurd hzr (not_le.mpr this)
      refine ⟨y, ⟨hy, hy0⟩, ?_⟩
      change e.symm (Ψ y) = z
      rw [hyz]; exact e.left_inv hz
  have hint_tgt : ∀ y ∈ S, 0 < Ψ y 0 → Ψ y ∈ interior e.target := by
    intro y hy hp
    have hO : IsOpen (ball y₀ r ∩ {z : E n | 0 < z 0}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
    have hs : ball y₀ r ∩ {z : E n | 0 < z 0} ⊆ e.target := by
      intro z hz
      refine (hsub ⟨hz.1, ?_⟩).1
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact show 0 ≤ z 0 from le_of_lt hz.2
    exact interior_maximal hs hO ⟨hball_sub (hΨmem y hy.1), hp⟩
  have hinterior_iff : ∀ y ∈ S, (e.symm (Ψ y) ∈ (𝓡∂ n).interior M ↔
      Ψ y ∈ interior e.target) := by
    intro y hy
    have h := ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ n) (n := ∞)
      (by simp) (chart_mem_atlas (EuclideanHalfSpace n) x)
      (x := e.symm (Ψ y)) (by rw [← extChartAt_source (𝓡∂ n)]; exact hsrc y hy)
    change _ ↔ e (e.symm (Ψ y)) ∈ interior e.target at h
    rw [hright y hy] at h
    exact h
  refine ⟨{
    U := ball y₀ ρ
    φ := e.symm ∘ Ψ
    ψ := Φ ∘ e
    y₀ := y₀
    isOpen_U := isOpen_ball
    y₀_mem := mem_ball_self hρ
    y₀_face := h0
    φ_y₀ := by
      change e.symm (Ψ y₀) = x
      rw [hface y₀ h0]; exact extChartAt_to_inv x
    smooth_φ := ?_
    smooth_ψ := ?_
    left_inv := ?_
    isOpen_image := ?_
    face_mem_boundary := ?_
    face_mem_patch := ?_
    interior_mem := ?_
    normal_norm := ?_
    normal_orth := ?_
    smooth_h := ?_ }⟩
  · exact (contMDiffOn_extChartAt_symm x).comp
      (contMDiffOn_iff_contDiffOn.mpr (hΨs.mono inter_subset_left)) (fun y hy => (hΨtgt y hy).1)
  · refine (contMDiffOn_iff_contDiffOn.mpr hΦs).comp ((contMDiffOn_extChartAt (x := x)).mono ?_) ?_
    · rintro _ ⟨y, hy, rfl⟩
      rw [← extChartAt_source (𝓡∂ n)]; exact hsrc y hy
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, hy.1, (hright y hy).symm⟩
  · intro y hy
    change Φ (e (e.symm (Ψ y))) = y
    rw [hright y hy, hΦΨ y hy.1]
  · rw [himage]; exact isOpen_extChartAt_preimage' x hΨo
  · intro y hy hy0
    rw [← ModelWithCorners.compl_interior]
    intro hint
    have := interior_mono (extChartAt_target_subset_range x) ((hinterior_iff y hy).mp hint)
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at this
    have h2 : Ψ y 0 = 0 := by rw [hface y hy0]; exact hy0
    exact absurd h2 (ne_of_gt this)
  · intro y hy hy0
    refine htΓ' _ (hΨtgt y hy).2 ?_
    rw [← ModelWithCorners.compl_interior]
    intro hint
    have := interior_mono (extChartAt_target_subset_range x) ((hinterior_iff y hy).mp hint)
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at this
    have h2 : Ψ y 0 = 0 := by rw [hface y hy0]; exact hy0
    exact absurd h2 (ne_of_gt this)
  · intro y hy hy0
    exact (hinterior_iff y hy).mpr (hint_tgt y hy (hpos y hy.1 hy0))
  · intro y hy
    rw [hpull y hy, hgauss y hy.1]
    simp [axis]
  · intro y hy i hi
    rw [hpull y hy, hgauss y hy.1]
    exact axis_apply_zero_of_ne hi
  · intro i k
    refine ContDiffOn.congr ?_ (fun y hy => hpull y hy i k)
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) (ball y₀ ρ) :=
      hΨs.fderiv_of_isOpen isOpen_ball (by simp)
    have hcomp : ∀ v : E n, ∀ a, ContDiffOn ℝ ∞ (fun y => fderiv ℝ Ψ y v a) (ball y₀ ρ) :=
      fun v a => by
        have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) a).contDiff.comp_contDiffOn
          (hd.clm_apply (contDiffOn_const (c := v)))
        exact this
    refine (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_).mono inter_subset_left
    exact (((hGs a b).comp_contDiffOn hΨs).mul (hcomp _ a)).mul (hcomp _ b)


end LocalCalderon.GlobalN1.C1

namespace LocalCalderon.GlobalN1
open scoped ContDiff Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- **C1.** Existence of one-sided Riemannian boundary normal charts. -/
theorem exists_boundary_normal_chart : ExistsBoundaryNormalChartStmt n M :=
  fun g Γ hΓ x hx => C1.boundaryNormalChart_nonempty g Γ hΓ x hx

end LocalCalderon.GlobalN1

