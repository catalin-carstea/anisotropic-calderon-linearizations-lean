module

public import Proof.LocalCalderon.GlobalCapGlue
public import Proof.LocalCalderon.GlobalCapMetricMk
import Mathlib

/-! Positive definite extensions of the metric along the cap embedding. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap

open Set Filter Bundle ContinuousLinearMap _root_.Metric
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n

/-- Extend the chart coefficients, then symmetrize and restrict the extension
to a neighborhood where it is positive definite. -/
theorem exists_local_positive_push {Γ : Set M} (c : Cap n Γ) (g : Metric n M) (x : M) :
    ∃ (O : Set M) (S : M → BilinE n), IsOpen O ∧ c.emb x ∈ O ∧
      SmoothOn (bilinPull n) S O ∧
      (∀ y ∈ O, ∀ v w, S y v w = S y w v) ∧
      (∀ y ∈ O, ∀ v, v ≠ 0 → 0 < S y v v) ∧
      ∀ x', c.emb x' ∈ O →
        (bilinPull n).P (mfderiv J J c.emb x') (S (c.emb x')) = g.inner x' := by
  let e := extChartAt J x
  let field : M → BilinE n := fun y => g.inner y
  have hs := smoothOn_of_metric g
  have hrep : ContDiffOn ℝ ∞ (fieldRep (bilinPull n) field x)
      ((J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∩ range J) := by
    have h := hs x
    rwa [preimage_univ, inter_univ, extChartAt_target] at h
  have hN : (J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∈ 𝓝 (e x) := by
    refine ((chartAt (EuclideanHalfSpace n) x).open_target.preimage (J).continuous_symm).mem_nhds ?_
    have h := mem_extChartAt_target (I := J) x
    rw [extChartAt_target] at h
    exact h.1
  obtain ⟨a, r, hr, -, ha, heq⟩ := exists_contDiff_extension_halfSpace hrep hN
  let b : LocalCalderon.E n → BilinE n := fun z => (1 / 2 : ℝ) • (a z + flipL n (a z))
  have hb : ContDiff ℝ ∞ b := (ha.add ((flipL n).contDiff.comp ha)).const_smul _
  have hsym (z v w) : b z v w = b z w v := by
    simp only [b, smul_apply, add_apply, flipL_apply, smul_eq_mul]
    ring
  have hbEq {z} (hz : z ∈ ball (e x) r) (hzt : z ∈ e.target) :
      b z = fieldRep (bilinPull n) field x z := by
    unfold b
    rw [show a z = fieldRep (bilinPull n) field x z from
      heq ⟨hz, extChartAt_target_subset_range x hzt⟩]
    ext v w
    simp only [smul_apply, add_apply, flipL_apply, fieldRep, bilinPull_apply, smul_eq_mul]
    rw [show field (e.symm z) (frameL x z w) (frameL x z v) =
      field (e.symm z) (frameL x z v) (frameL x z w) from g.symm _ _ _]
    ring
  have hxzt : e x ∈ e.target := mem_extChartAt_target x
  have hpos (v : LocalCalderon.E n) (hv : v ≠ 0) : 0 < b (e x) v v := by
    rw [hbEq (mem_ball_self hr) hxzt]
    simp only [fieldRep, bilinPull_apply]
    obtain ⟨A, hA⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := J) (x := x) hxzt
    apply g.pos
    have hframe : Function.Injective (frameL x (e x)) := by
      unfold frameL
      rw [← hA]
      exact A.injective
    exact fun h => hv (hframe (h.trans (map_zero _).symm))
  let N := ball (e x) r ∩ {z | ∀ v, v ≠ 0 → 0 < b z v v}
  have hN' : N ∈ 𝓝 (e x) :=
    inter_mem (ball_mem_nhds _ hr) (hb.continuous.continuousAt.eventually (eventually_posDef hpos))
  obtain ⟨O, hO, hxO, Ψ, -, hΨN, hinj, hSm, hpush⟩ :=
    exists_local_push (bilinPull n) c x hb hN' (fun _ hz hzt => hbEq hz.1 hzt)
  refine ⟨O, pullField (bilinPull n) b Ψ, hO, hxO, hSm, ?_, ?_, hpush⟩
  · intro y _ v w
    exact hsym _ _ _
  · intro y hy v hv
    have hne : mfderiv J 𝓘(ℝ, LocalCalderon.E n) Ψ y v ≠ 0 :=
      fun h => hv (hinj y hy (h.trans (map_zero _).symm))
    exact (hΨN y hy).2 _ hne

/-- Glue positive local extensions with the original metric as background
off the embedded manifold. -/
theorem exists_capMetric_aux [CompactSpace M] {Γ : Set M} (c : Cap n Γ) (g : Metric n M) :
    ∃ g' : Metric n M, CapMetric c g g' := by
  classical
  choose O S hO hxO hSm hSym hPos hPush using exists_local_positive_push c g
  let field : M → BilinE n := fun y => g.inner y
  have hK : IsCompact (range c.emb) := isCompact_range c.smooth.continuous
  have hcover : range c.emb ⊆ ⋃ x, O x := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.mpr ⟨x, hxO x⟩
  obtain ⟨t, ρ, hsub, hnone, hsm⟩ :=
    exists_glue (bilinPull n) hK O hO hcover S hSm field (smoothOn_of_metric g)
  let F : M → BilinE n := fun y => ρ none y • field y + ∑ k : t, ρ (some k) y • S k y
  let term (y : M) (i : Option t) : BilinE n :=
    match i with
    | none => ρ none y • field y
    | some k => ρ (some k) y • S k y
  have hF (y : M) : F y = ∑ i : Option t, term y i := by
    rw [Fintype.sum_option]
  have hterm_symm (y : M) (i : Option t) (v w : LocalCalderon.E n) :
      term y i v w = term y i w v := by
    cases i with
    | none =>
      simp only [term, smul_apply, smul_eq_mul]
      rw [show field y v w = field y w v from g.symm _ _ _]
    | some k =>
      by_cases hk : ρ (some k) y = 0
      · simp [term, hk]
      · simp only [term, smul_apply, smul_eq_mul]
        rw [hSym k y (hsub k (subset_tsupport _ hk))]
  have hterm_pos (y : M) (i : Option t) (v : LocalCalderon.E n) (hv : v ≠ 0)
      (hi : 0 < ρ i y) : 0 < term y i v v := by
    cases i with
    | none => exact mul_pos hi (g.pos y v hv)
    | some k => exact mul_pos hi (hPos k y (hsub k (subset_tsupport _ hi.ne')) v hv)
  have hsym (y : M) (v w : LocalCalderon.E n) : F y v w = F y w v := by
    rw [hF]
    simpa only [sum_apply] using
      Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm_symm y i v w)
  have hpos (y : M) (v : LocalCalderon.E n) (hv : v ≠ 0) : 0 < F y v v := by
    rw [hF]
    simp only [sum_apply]
    have hnzero : ∃ i : Option t, 0 < ρ i y := by
      by_contra! h
      have h0 : ∀ i : Option t, ρ i y = 0 := fun i => le_antisymm (h i) (ρ.nonneg' i y)
      have h1 := ρ.sum_eq_one (mem_univ y)
      simp [finsum_eq_sum_of_fintype, h0] at h1
    obtain ⟨i, hi⟩ := hnzero
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, hterm_pos y i v hv hi⟩
    by_cases hj : ρ j y = 0
    · cases j <;> simp [term, hj]
    · exact (hterm_pos y j v hv ((ρ.nonneg' j y).lt_of_ne (Ne.symm hj))).le
  let g' := mkMetric F hsym hpos hsm
  refine ⟨g', fun x v w => ?_⟩
  have hmain := glue_pull (bilinPull n) ρ hnone S field (mem_range_self x)
    (mfderiv J J c.emb x) (field x) (fun k hk => hPush k x (hsub k (subset_tsupport _ hk)))
  have heval := congrArg (fun h : BilinE n => h v w) hmain
  change F (c.emb x) (mfderiv J J c.emb x v) (mfderiv J J c.emb x w) = g.inner x v w
  exact heval

end LocalCalderon.Global.Cap

namespace LocalCalderon.Global
open scoped ContDiff Manifold

variable (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- The cap admits a smooth metric extending the given metric. -/
theorem exists_capMetric : exists_capMetricStmt n M := by
  intro _ _ _ _ _ _ Γ c g
  exact Cap.exists_capMetric_aux c g

end LocalCalderon.Global
