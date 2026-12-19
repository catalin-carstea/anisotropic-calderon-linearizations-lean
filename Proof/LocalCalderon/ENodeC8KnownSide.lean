module

public import Proof.LocalCalderon.ENodeC8Level
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology Metric
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A sublevel through the centre of a small ball is star-convex about a
point translated in a strictly inward direction. -/
theorem sublevel_star_ball {p v : V} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (hv : ‖v‖ ≤ 1) {f : V → ℝ} (hf : f p = 0) {L : V →L[ℝ] ℝ}
    (hLv : L v ≤ -10 * ε)
    (hrem : ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      |(f x - L x) - (f y - L y)| ≤ ε * ‖x - y‖) :
    let z := p + (r / 2) • v
    z ∈ ball p r ∩ {q | f q < 0} ∧ StarConvex ℝ z (ball p r ∩ {q | f q < 0}) := by
  let z := p + (r / 2) • v
  have hp : p ∈ ball p r := mem_ball_self hr
  have hpz : ‖z - p‖ ≤ r / 2 := by
    rw [show z - p = (r / 2) • v by simp [z], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hv
  have hz : z ∈ ball p r := mem_ball_iff_norm.mpr (hpz.trans_lt (by linarith))
  have he := (abs_le.mp (hrem z hz p hp)).2
  have hLz : L z = L p + r / 2 * L v := by simp [z]
  have hfz : f z ≤ -4 * ε * r := by
    have h1 := mul_le_mul_of_nonneg_left hpz hε.le
    have h2 := mul_le_mul_of_nonneg_left hLv (show 0 ≤ r / 2 by positivity)
    nlinarith
  have hzneg : f z < 0 := hfz.trans_lt (by nlinarith [mul_pos hε hr])
  refine ⟨⟨hz, hzneg⟩, ?_⟩
  intro q hq a b ha hb hab
  let w := a • z + b • q
  have hw : w ∈ ball p r := convex_ball p r hz hq.1 ha hb hab
  refine ⟨hw, ?_⟩
  have hza : w - z = b • (q - z) := by
    calc
      w - z = a • z + b • q - (a + b) • z := by rw [hab, one_smul]
      _ = b • (q - z) := by module
  have hqb : w - q = a • (z - q) := by
    calc
      w - q = a • z + b • q - (a + b) • q := by rw [hab, one_smul]
      _ = a • (z - q) := by module
  have hd : ‖z - q‖ ≤ 2 * r := by
    rw [show z - q = (z - p) + (p - q) by abel]
    have hpq := mem_ball_iff_norm.mp hq.1
    rw [norm_sub_rev] at hpq
    linarith [norm_add_le (z - p) (p - q)]
  have h₁ := (abs_le.mp (hrem w hw z hz)).2
  rw [hza, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, norm_sub_rev] at h₁
  have h₂ := (abs_le.mp (hrem w hw q hq.1)).2
  rw [hqb, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at h₂
  have hqneg : f q < 0 := hq.2
  change f w < 0
  have hLw : L w = a * L z + b * L q := by simp [w]
  have herr : ε * (b * ‖z - q‖) ≤ ε * (b * (2 * r)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hb) hε.le
  have herr' : ε * (a * ‖z - q‖) ≤ ε * (a * (2 * r)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd ha) hε.le
  have h₁' := mul_le_mul_of_nonneg_left (h₁.trans herr) ha
  have h₂' := mul_le_mul_of_nonneg_left (h₂.trans herr') hb
  have hmix : f w ≤ a * f z + b * f q + 4 * ε * r * a * b := by
    calc
      f w = a * (f w - L w) + b * (f w - L w) + L w := by
        rw [← add_mul, hab, one_mul]; ring
      _ ≤ a * f z + b * f q + 4 * ε * r * a * b := by rw [hLw] at *; linarith
  have hb1 : b ≤ 1 := by linarith
  have herr'' : 4 * ε * r * a * b ≤ 4 * ε * r * a := mul_le_of_le_one_right (by positivity) hb1
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have : a = 1 := by linarith
    simpa [w, this] using hzneg
  have hz' := mul_le_mul_of_nonneg_left hfz ha
  have hq' : b * f q < 0 := mul_neg_of_pos_of_neg hb' hqneg
  nlinarith


/-- The union of two local sublevels has a connected neighbourhood basis
when both defining functions have a common inward direction. -/
theorem connected_sublevel_basis {p v : V} (hv : ‖v‖ ≤ 1)
    {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : f p = 0) (hg0 : 0 ≤ g p)
    (hfv : fderiv ℝ f p v < 0) (hgv : fderiv ℝ g p v < 0) :
    ∀ N ∈ 𝓝 p, ∃ r > 0, ball p r ⊆ N ∧
      IsConnected (ball p r ∩ ({q | f q < 0} ∪ {q | g q < 0})) ∧
      (ball p r ∩ {q | f q < 0}).Nonempty := by
  let ε := min (-(fderiv ℝ f p v)) (-(fderiv ℝ g p v)) / 10
  have hε : 0 < ε := div_pos (lt_min (neg_pos.mpr hfv) (neg_pos.mpr hgv)) (by norm_num)
  have hfv' : fderiv ℝ f p v ≤ -10 * ε := by
    have := min_le_left (-(fderiv ℝ f p v)) (-(fderiv ℝ g p v))
    dsimp [ε]
    linarith
  have hgv' : fderiv ℝ g p v ≤ -10 * ε := by
    have := min_le_right (-(fderiv ℝ f p v)) (-(fderiv ℝ g p v))
    dsimp [ε]
    linarith
  intro N hN
  have hevent {u : V → ℝ} (hu : ContDiff ℝ ∞ u) :
      ∀ᶠ x in 𝓝 p, ‖fderiv ℝ u x - fderiv ℝ u p‖ < ε := by
    have hc := (hu.continuous_fderiv (by simp)).sub
      (continuous_const : Continuous fun _ : V => fderiv ℝ u p)
    exact hc.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  have hcase : ∀ᶠ x in 𝓝 p, g p = 0 ∨ 0 < g x := by
    rcases eq_or_lt_of_le hg0 with h | h
    · exact Filter.Eventually.of_forall fun _ => Or.inl h.symm
    · exact (hg.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds h)).mono (fun _ hx => Or.inr hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hN (Filter.Eventually.and (hevent hf) ((hevent hg).and hcase)))
  have rem {u : V → ℝ} (hu : ContDiff ℝ ∞ u)
      (hb : ∀ x ∈ ball p r, ‖fderiv ℝ u x - fderiv ℝ u p‖ < ε) :
      ∀ x ∈ ball p r, ∀ y ∈ ball p r,
        |(u x - fderiv ℝ u p x) - (u y - fderiv ℝ u p y)| ≤ ε * ‖x - y‖ := by
    intro x hx y hy
    have hdiff (q : V) : HasFDerivAt (fun w => u w - fderiv ℝ u p w)
        (fderiv ℝ u q - fderiv ℝ u p) q :=
      ((hu.differentiable (by simp) q).hasFDerivAt).sub (fderiv ℝ u p).hasFDerivAt
    simpa only [Real.norm_eq_abs] using (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun q _ => (hdiff q).hasFDerivWithinAt) (fun q hq => (hb q hq).le) hy hx
  obtain ⟨hzf, hstarf⟩ := sublevel_star_ball hε hr hv hf0 hfv'
    (rem hf (fun q hq => (hball hq).2.1))
  refine ⟨r, hr, fun q hq => (hball hq).1, ?_, ⟨_, hzf⟩⟩
  by_cases hgzero : g p = 0
  · obtain ⟨-, hstarg⟩ := sublevel_star_ball hε hr hv hgzero hgv'
      (rem hg (fun q hq => (hball hq).2.2.1))
    rw [inter_union_distrib_left]
    exact ((hstarf.union hstarg).isPathConnected (Or.inl hzf)).isConnected
  · have he : ball p r ∩ ({q | f q < 0} ∪ {q | g q < 0}) = ball p r ∩ {q | f q < 0} := by
      ext q
      constructor
      · rintro ⟨hq, hfq | hgq⟩
        · exact ⟨hq, hfq⟩
        · exact False.elim ((lt_asymm hgq) ((hball hq).2.2.2.resolve_left hgzero))
      · exact fun h => ⟨h.1, Or.inl h.2⟩
    rw [he]
    exact (hstarf.isPathConnected hzf).isConnected


open MeasureTheory TopologicalSpace
open LocalCalderon LocalCalderon.Thm21 Src

/-- The known set in local propagation may be replaced by any representative of its germ. -/
theorem srcProp_eventuallyEq {n : ℕ} {L₁ L₂ : Op n} {src : P n → ℂ} {p : P n}
    {S T : Set (P n)} (h : ∀ᶠ q in 𝓝 p, q ∈ S ↔ q ∈ T)
    (hS : SrcProp L₁ L₂ src p S) : SrcProp L₁ L₂ src p T := by
  intro N₀ hN₀
  let D := N₀ ∩ {q | q ∈ S ↔ q ∈ T}
  have hD : D ∈ 𝓝 p := inter_mem hN₀ h
  obtain ⟨N, hN, hND, hext⟩ := hS D hD
  have hDS : interior D ∩ S ⊆ interior N₀ ∩ T := fun q hq =>
    ⟨interior_mono inter_subset_left hq.1, (interior_subset hq.1).2.mp hq.2⟩
  have hNT : interior N ∩ T ⊆ interior N ∩ S := fun q hq =>
    ⟨hq.1, (hND (interior_subset hq.1)).2.mpr hq.2⟩
  refine ⟨N, hN, hND.trans inter_subset_left, fun F hF => ?_⟩
  obtain ⟨G, hG, heq⟩ := hext F (weakSrc_mono hF hDS)
  exact ⟨G, hG, ae_restrict_of_ae_restrict_of_subset hNT heq⟩

/-- If the smooth branches have a common inward direction, propagation from an active
branch at the level determines agreement with the given solution on their union. -/
theorem srcProp_union_sublevels {n : ℕ} {L₁ L₂ : Op n} {U : Opens (E n)} {src : P n → ℂ}
    (h₁ : L₁.Admissible U) (h₂ : L₂.Admissible U) {p v : P n} (hp : p ∈ UU U)
    (hv : ‖v‖ ≤ 1) {f g : P n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf0 : f p = 0) (hg0 : 0 ≤ g p)
    (hfv : fderiv ℝ f p v < 0) (hgv : fderiv ℝ g p v < 0)
    (hprop : SrcProp L₁ L₂ src p {q | f q < 0}) :
    SrcProp L₁ L₂ src p ({q | f q < 0} ∪ {q | g q < 0}) := by
  have hfo : IsOpen {q | f q < 0} := isOpen_lt hf.continuous continuous_const
  have hgo : IsOpen {q | g q < 0} := isOpen_lt hg.continuous continuous_const
  refine srcProp_superset h₁ h₂ hfo (hfo.union hgo) subset_union_left ?_ hprop
  intro N hN
  obtain ⟨r, hr, hball, hconn, hne⟩ :=
    connected_sublevel_basis hv hf hg hf0 hg0 hfv hgv (N ∩ UU U)
      (inter_mem hN ((UU_open U).mem_nhds hp))
  exact ⟨ball p r, ball_mem_nhds _ hr, isOpen_ball, hball.trans inter_subset_left,
    hball.trans inter_subset_right, hconn, hne⟩

end LocalCalderon.Thm21.Geom.C8
