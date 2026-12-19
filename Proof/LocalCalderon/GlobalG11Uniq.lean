module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! # G11, step 3: a.e. uniqueness of kernels off the diagonal

Two kernels that are `L²_loc` off the diagonal and define the same operator on
compactly supported `L²` data of `U` agree a.e. on `(U × U) ∖ diag`. -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
namespace LocalCalderon.Global.G11
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ}

theorem slice_memLp {A B : Set (E n)} {F : Thm21.P n → ℂ}
    (hF : MemLp F 2 ((volume.restrict A).prod (volume.restrict B))) :
    ∀ᵐ x ∂(volume.restrict A), MemLp (fun y => F (x, y)) 2 (volume.restrict B) := by
  have hm := hF.aestronglyMeasurable
  have hI := (memLp_two_iff_integrable_sq_norm hm).1 hF
  filter_upwards [hI.prod_right_ae, hm.prodMk_left] with x h1 h2
  exact (memLp_two_iff_integrable_sq_norm h2).2 h1

/-- Rectangle step. -/
theorem rect_ae_eq {U A B : Set (E n)} {G G' : Thm21.P n → ℂ}
    (hG : MemLp G 2 ((volume.restrict A).prod (volume.restrict B)))
    (hG' : MemLp G' 2 ((volume.restrict A).prod (volume.restrict B)))
    (hB : IsCompact B) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (h : ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f → tsupport f ⊆ U →
      ∀ᵐ x ∂(volume.restrict U), Thm21.kernelOp U G f x = Thm21.kernelOp U G' f x) :
    ∀ᵐ z ∂((volume.restrict A).prod (volume.restrict B)), G z = G' z := by
  have hBm : MeasurableSet B := hB.isClosed.measurableSet
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 2 (volume.restrict B))
  let f : ℕ → E n → ℂ := fun k => B.indicator (d k)
  have hf : ∀ k, MemLp (f k) 2 volume := fun k =>
    (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 (Lp.memLp (d k))
  have hfc : ∀ k, HasCompactSupport (f k) := fun k =>
    HasCompactSupport.intro hB (fun x hx => indicator_of_notMem hx _)
  have hfs : ∀ k, tsupport (f k) ⊆ U := fun k =>
    (closure_minimal (support_indicator_subset) hB.isClosed).trans hBU
  have hker : ∀ (F : Thm21.P n → ℂ) k x, Thm21.kernelOp U F (f k) x =
      ∫ y in B, F (x, y) * d k y := by
    intro F k x
    unfold Thm21.kernelOp
    have : (fun y => F (x, y) * f k y) = B.indicator (fun y => F (x, y) * d k y) := by
      funext y; by_cases hy : y ∈ B <;> simp [f, hy]
    rw [this, setIntegral_indicator hBm, inter_eq_right.2 hBU]
  have hkey : ∀ k, ∀ᵐ x ∂(volume.restrict A),
      ∫ y in B, (G (x, y) - G' (x, y)) * d k y = 0 := by
    intro k
    have h1 := ae_restrict_of_ae_restrict_of_subset hAU (h (f k) (hf k) (hfc k) (hfs k))
    filter_upwards [h1, slice_memLp hG, slice_memLp hG'] with x hx sG sG'
    rw [hker, hker] at hx
    have i1 : Integrable (fun y => G (x, y) * d k y) (volume.restrict B) :=
      sG.integrable_mul (Lp.memLp (d k))
    have i2 : Integrable (fun y => G' (x, y) * d k y) (volume.restrict B) :=
      sG'.integrable_mul (Lp.memLp (d k))
    simp only [sub_mul]
    rw [integral_sub i1 i2, hx, sub_self]
  have hslice : ∀ᵐ x ∂(volume.restrict A), ∀ᵐ y ∂(volume.restrict B), G (x, y) = G' (x, y) := by
    filter_upwards [ae_all_iff.2 hkey, slice_memLp hG, slice_memLp hG'] with x hk sG sG'
    have hw : MemLp (fun y => G (x, y) - G' (x, y)) 2 (volume.restrict B) := sG.sub sG'
    let hh : Lp ℂ 2 (volume.restrict B) :=
      ((hw.star : MemLp (fun y => star (G (x, y) - G' (x, y))) 2 (volume.restrict B))).toLp _
    have hpair : ∀ e : Lp ℂ 2 (volume.restrict B),
        ⟪hh, e⟫_ℂ = ∫ y in B, (G (x, y) - G' (x, y)) * e y := by
      intro e
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hw.star : MemLp
        (fun y => star (G (x, y) - G' (x, y))) 2 (volume.restrict B))] with y hy
      simp only [hh]
      rw [hy]
      simp [RCLike.inner_apply, mul_comm]
    have h0 : ∀ e : Lp ℂ 2 (volume.restrict B), ⟪hh, e⟫_ℂ = 0 := by
      intro e
      refine hd.induction_on e (isClosed_eq (innerSL ℂ hh).continuous continuous_const) ?_
      intro k
      show ⟪hh, d k⟫_ℂ = 0
      rw [hpair]; exact hk k
    have : hh = 0 := inner_self_eq_zero.1 (h0 hh)
    have hae : (hh : E n → ℂ) =ᵐ[volume.restrict B] 0 := by rw [this]; exact Lp.coeFn_zero _ _ _
    filter_upwards [hae, MemLp.coeFn_toLp (hw.star : MemLp
        (fun y => star (G (x, y) - G' (x, y))) 2 (volume.restrict B))] with y h1 h2
    simp only [hh] at h1
    rw [h2] at h1
    have h3 : star (G (x, y) - G' (x, y)) = 0 := h1
    have : G (x, y) - G' (x, y) = 0 := star_eq_zero.1 h3
    exact sub_eq_zero.1 this
  -- from slices to the product
  have hGm := hG.aestronglyMeasurable
  have hGm' := hG'.aestronglyMeasurable
  have e1 : ∀ᵐ z ∂((volume.restrict A).prod (volume.restrict B)), G z = hGm.mk G z := hGm.ae_eq_mk
  have e2 : ∀ᵐ z ∂((volume.restrict A).prod (volume.restrict B)), G' z = hGm'.mk G' z :=
    hGm'.ae_eq_mk
  have s1 := Measure.ae_ae_of_ae_prod e1
  have s2 := Measure.ae_ae_of_ae_prod e2
  have hm : MeasurableSet {z | hGm.mk G z = hGm'.mk G' z} :=
    hGm.stronglyMeasurable_mk.measurableSet_eq_fun hGm'.stronglyMeasurable_mk
  have : ∀ᵐ z ∂((volume.restrict A).prod (volume.restrict B)), hGm.mk G z = hGm'.mk G' z := by
    refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
    filter_upwards [hslice, s1, s2] with x a b c
    filter_upwards [a, b, c] with y a' b' c'
    rw [← b', ← c', a']
  filter_upwards [this, e1, e2] with z a b c
  rw [b, c, a]

/-- Countable cover of `(U × U) ∖ diag` by products of disjoint compact balls. -/
theorem offDiag_cover {U : Set (E n)} (hU : IsOpen U) :
    ∃ (t : Set (Thm21.P n)), t.Countable ∧ t ⊆ (U ×ˢ U) ∩ Thm21.offDiag ∧
      ∃ r : Thm21.P n → ℝ, (∀ p ∈ t, 0 < r p) ∧
        (∀ p ∈ t, Metric.closedBall p.1 (r p) ⊆ U ∧ Metric.closedBall p.2 (r p) ⊆ U ∧
          Disjoint (Metric.closedBall p.1 (r p)) (Metric.closedBall p.2 (r p))) ∧
        (U ×ˢ U) ∩ Thm21.offDiag ⊆
          ⋃ p ∈ t, Metric.closedBall p.1 (r p) ×ˢ Metric.closedBall p.2 (r p) := by
  set X : Set (Thm21.P n) := (U ×ˢ U) ∩ Thm21.offDiag with hX
  have hex : ∀ p ∈ X, ∃ r : ℝ, 0 < r ∧ Metric.closedBall p.1 r ⊆ U ∧
      Metric.closedBall p.2 r ⊆ U ∧ Disjoint (Metric.closedBall p.1 r) (Metric.closedBall p.2 r) := by
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
    have hxy' : x ≠ y := fun h => hxy h
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨ε₂, hε₂, h₂⟩ := Metric.isOpen_iff.1 hU y hy
    have hd : 0 < dist x y := dist_pos.2 hxy'
    refine ⟨min (min (ε₁ / 2) (ε₂ / 2)) (dist x y / 3), by positivity, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_ball (by
        have := min_le_left (min (ε₁ / 2) (ε₂ / 2)) (dist x y / 3)
        have := min_le_left (ε₁ / 2) (ε₂ / 2); linarith)).trans h₁
    · exact (Metric.closedBall_subset_ball (by
        have := min_le_left (min (ε₁ / 2) (ε₂ / 2)) (dist x y / 3)
        have := min_le_right (ε₁ / 2) (ε₂ / 2); linarith)).trans h₂
    · refine Metric.closedBall_disjoint_closedBall ?_
      have := min_le_right (min (ε₁ / 2) (ε₂ / 2)) (dist x y / 3)
      linarith
  choose! r hr using hex
  obtain ⟨t, htX, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := X) (f := fun p => Metric.closedBall p.1 (r p) ×ˢ Metric.closedBall p.2 (r p))
    (fun p hp => mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (Metric.closedBall_mem_nhds _ (hr p hp).1)
        (Metric.closedBall_mem_nhds _ (hr p hp).1)))
  exact ⟨t, htc, htX, r, fun p hp => (hr p (htX hp)).1,
    fun p hp => (hr p (htX hp)).2, hcov⟩

theorem kernel_ae_unique {U : Set (E n)} (hU : IsOpen U) {G G' : Thm21.P n → ℂ}
    (hG : Thm21.L2LocOn ((U ×ˢ U) ∩ Thm21.offDiag) G)
    (hG' : Thm21.L2LocOn ((U ×ˢ U) ∩ Thm21.offDiag) G')
    (h : ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f → tsupport f ⊆ U →
      ∀ᵐ x ∂(volume.restrict U), Thm21.kernelOp U G f x = Thm21.kernelOp U G' f x) :
    ∀ᵐ p ∂((volume : Measure (Thm21.P n)).restrict ((U ×ˢ U) ∩ Thm21.offDiag)), G p = G' p := by
  obtain ⟨t, htc, htX, r, hr0, hrU, hcov⟩ := offDiag_cover hU
  have : Countable t := htc.to_subtype
  have hcov' : (U ×ˢ U) ∩ Thm21.offDiag ⊆
      ⋃ p : t, Metric.closedBall (p : Thm21.P n).1 (r p) ×ˢ Metric.closedBall (p : Thm21.P n).2 (r p) := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := Set.mem_iUnion₂.1 (hcov hz)
    exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, hzp⟩
  refine ae_restrict_of_ae_restrict_of_subset hcov' ?_
  rw [ae_restrict_iUnion_iff]
  intro p
  obtain ⟨hA, hB, hdisj⟩ := hrU p.1 p.2
  have hsub : Metric.closedBall (p : Thm21.P n).1 (r p) ×ˢ Metric.closedBall (p : Thm21.P n).2 (r p) ⊆
      (U ×ˢ U) ∩ Thm21.offDiag := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    refine ⟨⟨hA ha, hB hb⟩, fun hab => ?_⟩
    have : a = b := hab
    exact Set.disjoint_left.1 hdisj ha (this ▸ hb)
  have hK : IsCompact (Metric.closedBall (p : Thm21.P n).1 (r p) ×ˢ
      Metric.closedBall (p : Thm21.P n).2 (r p)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hvol : (volume : Measure (Thm21.P n)).restrict (Metric.closedBall (p : Thm21.P n).1 (r p) ×ˢ
      Metric.closedBall (p : Thm21.P n).2 (r p)) =
      (volume.restrict (Metric.closedBall (p : Thm21.P n).1 (r p))).prod
        (volume.restrict (Metric.closedBall (p : Thm21.P n).2 (r p))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hvol]
  refine rect_ae_eq ?_ ?_ (isCompact_closedBall _ _) hA hB h
  · rw [← hvol]; exact hG _ hsub hK
  · rw [← hvol]; exact hG' _ hsub hK

theorem greenKernel_ae_unique {L : Thm21.Op n} {U : Opens (E n)} {G G' : Thm21.P n → ℂ}
    (hG : Thm21.GreenKernel L U G) (hG' : Thm21.GreenKernel L U G')
    (h : ∀ f : E n → ℂ, MemLp f 2 volume → HasCompactSupport f → tsupport f ⊆ (U : Set (E n)) →
      ∀ᵐ x ∂(volume.restrict (U : Set (E n))),
        Thm21.kernelOp (U : Set (E n)) G f x = Thm21.kernelOp (U : Set (E n)) G' f x) :
    ∀ᵐ p ∂((volume : Measure (Thm21.P n)).restrict
      (((U : Set (E n)) ×ˢ (U : Set (E n))) ∩ Thm21.offDiag)), G p = G' p :=
  kernel_ae_unique U.isOpen hG.offDiag_l2 hG'.offDiag_l2 h

end LocalCalderon.Global.G11
