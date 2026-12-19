module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeGlueMetric
import Proof.LocalCalderon.InhomCurry
import Proof.LocalCalderon.Thm21CrossEnergy
import Mathlib

/-! Local `L²` bounds for the moments of the E1 errors (E3). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
variable {n : ℕ}

theorem e3_slice_pair {μ ν : Measure (E n)} [SigmaFinite ν]
    {R : P n → ℂ} {v : E n → ℂ}
    (hR : MemLp R 2 (μ.prod ν)) (hv : MemLp v 2 ν) :
    MemLp (fun x => ∫ y, R (x, y) * v y ∂ν) 2 μ := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hv' : MemLp (fun y => star (v y)) 2 ν := by
    apply hv.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    exact ae_of_all _ fun y => by simp
  let g := hv'.toLp (fun y => star (v y))
  have h1 : MemLp (fun x => innerSL ℂ g (inhomCurryLp 2 ν R x)) 2 μ :=
    (innerSL ℂ g).comp_memLp' (hR.memLp_inhomCurryLp (by simp))
  refine MemLp.ae_eq ?_ h1
  filter_upwards [hR.ae_memLp_prod_right] with x hx
  simp only [Function.comp_apply, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv'.coeFn_toLp, coeFn_inhomCurryLp hx] with y hy hxy
  change g y = _ at hy
  rw [RCLike.inner_apply, hy, hxy, starRingEnd_apply, star_star, mul_comm]

/-- Integrating the first error against a continuous local solution preserves local (L^2). -/
theorem e3_mom1_l2 (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (v : E n → ℂ) (hv : ContinuousOn v S.C.Ω) :
    L2Loc (interior S.C.Y) (mom1 R₁ v) := by
  intro A hAY hA
  obtain ⟨D, hD, hDΩc, hnear⟩ := S.C.near_collar
  have hDΩ := hDΩc.trans S.C.Ωc_sub
  have hAΩ : A ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hAY hy))
  let Q : Set (P n) := (D ×ˢ A) ∩ {p | S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2)}
  have hDA := hD.prod hA
  have hdist : ContinuousOn (fun p : P n => S.C.ed p.1 p.2) (D ×ˢ A) :=
    fun p hp => (S.C.enode_ed_continuousAt (hDΩ hp.1) (hAΩ hp.2)).continuousWithinAt
  have hr : ContinuousOn (fun p : P n => ENNReal.ofReal (3 * S.C.r m s p.2)) (D ×ˢ A) :=
    ENNReal.continuous_ofReal.continuousOn.comp
      ((S.C.enode_r_continuousOn m s).const_mul 3 |>.comp continuous_snd.continuousOn
        (fun p hp => interior_subset (hAY hp.2))) (mapsTo_univ _ _)
  have hQ : IsCompact Q := hDA.of_isClosed_subset
    ((hdist.prodMk hr).preimage_isClosed_of_isClosed hDA.isClosed isClosed_le_prod) inter_subset_left
  have hQT : Q ⊆ S.C.innerTube := fun p hp =>
    ⟨hAY hp.1.2, hp.2.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff S.C.R_pos).2 (hsmall p.2 (interior_subset (hAY hp.1.2))))⟩
  have hSupp (x y : E n) (hy : y ∈ A) (hne : R₁ (x, y) ≠ 0) : (x, y) ∈ Q := by
    obtain ⟨hy', -, -, hd⟩ := h.1 (x, y) hne
    have hlt := hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [S.C.R_pos])).2
      (show 3 * S.C.r m s y < 2 * S.C.R by linarith [hsmall y (interior_subset hy'), S.C.R_pos]))
    rw [S.C.enode_ed_symm] at hlt
    exact ⟨⟨(hnear y (interior_subset hy') x hlt).1, hy⟩, hd⟩
  have hR : MemLp R₁ 2 (volume.restrict (D ×ˢ A)) := by
    have hi : MemLp (Q.indicator R₁) 2 volume :=
      (memLp_indicator_iff_restrict hQ.measurableSet.nullMeasurableSet).2 (h.2.2.1 Q hQT hQ)
    refine MemLp.ae_eq ?_ (hi.restrict (D ×ˢ A))
    filter_upwards [ae_restrict_mem hDA.measurableSet] with p hp
    by_cases hpQ : p ∈ Q
    · simp [hpQ]
    · have hz : R₁ p = 0 := by by_contra hn; exact hpQ (hSupp p.1 p.2 hp.2 hn)
      simp [hpQ, hz]
  have hvD : MemLp v 2 (volume.restrict D) := by
    have : IsFiniteMeasure (volume.restrict D) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hD.measure_lt_top⟩
    have hcont := hv.mono hDΩ
    obtain ⟨M, hM⟩ := hD.bddAbove_image hcont.norm
    exact MemLp.of_bound (hcont.aestronglyMeasurable hD.measurableSet) M
      (ae_restrict_of_forall_mem hD.measurableSet fun x hx => hM (mem_image_of_mem _ hx))
  rw [Cross.volume_restrict_rect] at hR
  refine MemLp.ae_eq ?_ (e3_slice_pair (hR.comp_measurePreserving
    (Measure.measurePreserving_swap (μ := volume.restrict A) (ν := volume.restrict D))) hvD)
  filter_upwards [ae_restrict_mem hA.measurableSet] with y hy
  change (∫ x in D, R₁ (x, y) * v x) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rfl
  intro x hx
  have hz : R₁ (x, y) = 0 := by
    by_contra hn
    exact hx (hSupp x y hy hn).1.1
  simp [hz]


/-- The region `{x ∈ D, y ∈ Q, d(x,y) ≤ 3r(y)}` is compact. -/
theorem e3_Z_compact (C : Collar n) (m : ℕ) (s : ℝ) {D Q : Set (E n)} (hD : IsCompact D)
    (hDΩ : D ⊆ C.Ω) (hQ : IsCompact Q) (hQY : Q ⊆ C.Y) :
    IsCompact ((D ×ˢ Q) ∩ {p : P n | C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2)}) := by
  have hDQ := hD.prod hQ
  have hdist : ContinuousOn (fun p : P n => C.ed p.1 p.2) (D ×ˢ Q) :=
    fun p hp => (C.enode_ed_continuousAt (hDΩ hp.1) (C.Y_sub_Ω (hQY hp.2))).continuousWithinAt
  have hr : ContinuousOn (fun p : P n => ENNReal.ofReal (3 * C.r m s p.2)) (D ×ˢ Q) :=
    ENNReal.continuous_ofReal.continuousOn.comp
      ((C.enode_r_continuousOn m s).const_mul 3 |>.comp continuous_snd.continuousOn
        (fun p hp => hQY hp.2)) (mapsTo_univ _ _)
  exact hDQ.of_isClosed_subset
    ((hdist.prodMk hr).preimage_isClosed_of_isClosed hDQ.isClosed isClosed_le_prod)
    inter_subset_left

theorem e3_Z_tube (C : Collar n) (m : ℕ) (s : ℝ) {D Q : Set (E n)} (hQY : Q ⊆ interior C.Y)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) :
    (D ×ˢ Q) ∩ {p : P n | C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2)} ⊆ C.innerTube :=
  fun p hp => ⟨hQY hp.1.2, hp.2.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff C.R_pos).2 (hsmall p.2 (interior_subset (hQY hp.1.2))))⟩

/-- `d(x,y) ≤ 3r(y)` with `y ∈ Y` gives `d(x,y) < 2R`. -/
theorem e3_lt_two_R (C : Collar n) (m : ℕ) (s : ℝ) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {x y : E n} (hy : y ∈ C.Y) (h : C.ed x y ≤ ENNReal.ofReal (3 * C.r m s y)) :
    C.ed x y < ENNReal.ofReal (2 * C.R) :=
  h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2
    (by linarith [hsmall y hy, C.R_pos]))

/-- An `L²` function on a compact `Z` that vanishes off `Z` is `L²` on any set. -/
theorem e3_memLp_of_support {μ : Measure (P n)} {Z X : Set (P n)} (hZ : MeasurableSet Z)
    {R : P n → ℂ} (hR : MemLp R 2 (μ.restrict Z)) (hs : ∀ p ∈ X, R p ≠ 0 → p ∈ Z)
    (hX : MeasurableSet X) : MemLp R 2 (μ.restrict X) := by
  have hi : MemLp (Z.indicator R) 2 μ :=
    (memLp_indicator_iff_restrict hZ.nullMeasurableSet).2 hR
  refine MemLp.ae_eq ?_ (hi.restrict X)
  filter_upwards [ae_restrict_mem hX] with p hp
  by_cases hpZ : p ∈ Z
  · simp [hpZ]
  · have hz : R p = 0 := by by_contra hn; exact hpZ (hs p hp hn)
    simp [hpZ, hz]

/-- The commutator part of the second moment is locally `L²` on `Y₀`. -/
theorem e3_mom2c_l2 (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s Cc : ℝ)
    (H R₁ R₂ : P n → ℂ) (h : S.Errors θ₀ m s Cc H R₁ R₂)
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R)
    (u : E n → ℂ) (hu : ContinuousOn u S.C.Ω) :
    L2Loc S.C.Y₀ (fun x => ∫ y, R₂ (x, y) * u y) := by
  intro A hAY hA
  set T := tsupport S.C.χ
  have hTY : T ⊆ interior S.C.Y := S.C.χ_supp
  have hT : IsCompact T := S.C.Y_compact.of_isClosed_subset (isClosed_tsupport _)
    (hTY.trans interior_subset)
  have hAΩ : A ⊆ S.C.Ω := fun y hy =>
    S.C.Y_sub_Ω (interior_subset (S.C.Y₀_sub_int (hAY hy)))
  have hTΩ : T ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hTY hy))
  set Q := (A ×ˢ T) ∩ {p : P n | S.C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * S.C.r m s p.2)}
  have hQ : IsCompact Q := e3_Z_compact S.C m s hA hAΩ hT (hTY.trans interior_subset)
  have hQT : Q ⊆ S.C.innerTube := e3_Z_tube S.C m s hTY hsmall
  have hSupp (x y : E n) (hx : x ∈ A) (hne : R₂ (x, y) ≠ 0) : (x, y) ∈ Q := by
    obtain ⟨hy', -, -, hd⟩ := h.2.1 (x, y) hne
    have hlt := e3_lt_two_R S.C m s hsmall (interior_subset hy') hd
    have h1 : S.C.χ y = 1 := S.C.near_one x (hAY hx) y hlt
    exact ⟨⟨hx, subset_tsupport _ (by rw [Function.mem_support, h1]; norm_num)⟩, hd⟩
  have hR : MemLp R₂ 2 (volume.restrict (A ×ˢ T)) :=
    e3_memLp_of_support hQ.measurableSet (h.2.2.2.1 Q hQT hQ)
      (fun p hp hne => hSupp p.1 p.2 hp.1 hne) (hA.prod hT).measurableSet
  have huT : MemLp u 2 (volume.restrict T) := by
    have : IsFiniteMeasure (volume.restrict T) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hT.measure_lt_top⟩
    have hcont := hu.mono hTΩ
    obtain ⟨M, hM⟩ := hT.bddAbove_image hcont.norm
    exact MemLp.of_bound (hcont.aestronglyMeasurable hT.measurableSet) M
      (ae_restrict_of_forall_mem hT.measurableSet fun x hx => hM (mem_image_of_mem _ hx))
  rw [Cross.volume_restrict_rect] at hR
  refine MemLp.ae_eq ?_ (e3_slice_pair hR huT)
  filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  have hz : R₂ (x, y) = 0 := by
    by_contra hn
    exact hy (hSupp x y hx hn).1.2
  simp [hz]

end LocalCalderon.Thm21.Geom
