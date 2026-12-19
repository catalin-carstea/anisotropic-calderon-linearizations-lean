module

public import Proof.LocalCalderon.GlobalT12DefiningMetric
public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalCapExt
import Proof.LocalCalderon.GlobalG2
import Proof.LocalCalderon.GlobalG10aGlobal
import Proof.LocalCalderon.GlobalT1FormB4
import Proof.LocalCalderon.Volume
import Mathlib
import TauCeti.Geometry.Manifold.Boundary.Basic

/-! # T12: orthogonal flow coordinates in a preferred manifold chart -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.T12

open Set Filter
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "K" => 𝓘(ℝ, E n)
local notation "Rr" => 𝓘(ℝ, ℝ)

private theorem extended_chart_deriv_ne_zero {t : M → ℝ} (ht : ContMDiff J Rr ∞ t)
    (p : M) {x : M} (hx : x ∈ (extChartAt J p).source) (hne : mfderiv J Rr t x ≠ 0)
    {T : E n → ℝ} (hT : ContDiff ℝ ∞ T)
    {r : ℝ} (hr : 0 < r)
    (hAgree : EqOn T (t ∘ (extChartAt J p).symm)
      (Metric.ball (extChartAt J p x) r ∩ range J)) :
    fderiv ℝ T (extChartAt J p x) ≠ 0 := by
  let e := extChartAt J p
  let a := e x
  have haT : a ∈ e.target := e.map_source hx
  have haJ : a ∈ range J := extChartAt_target_subset_range p haT
  have hU := (J).uniqueDiffOn a haJ
  have hagree : T =ᶠ[𝓝[range J] a] t ∘ e.symm := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a hr), self_mem_nhdsWithin]
      with y hy hyJ
    exact hAgree ⟨hy, hyJ⟩
  have hd : HasFDerivWithinAt T (fderiv ℝ T a) (range J) a :=
    (hT.differentiable (by simp) a).hasFDerivAt.hasFDerivWithinAt
  have hd' : HasFDerivWithinAt (t ∘ e.symm) (fderiv ℝ T a) (range J) a :=
    hd.congr_of_eventuallyEq hagree.symm (hAgree ⟨Metric.mem_ball_self hr, haJ⟩).symm
  have hmd : mfderivWithin K Rr (t ∘ e.symm) (range J) a = fderiv ℝ T a := by
    rw [mfderivWithin_eq_fderivWithin, hd'.fderivWithin hU]
    ext u
    rfl
  have hchain := mfderiv_comp_mfderivWithin a
    (ht.mdifferentiableAt (x := e.symm a) (by simp))
    (mdifferentiableWithinAt_extChartAt_symm haT)
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hU)
  rw [hmd] at hchain
  intro hz
  have hD := isInvertible_mfderivWithin_extChartAt_symm (I := J) haT
  apply hne
  ext u
  obtain ⟨w, hw⟩ := hD.surjective u
  have he := congrArg (fun D : E n →L[ℝ] ℝ => D w) (hz.symm.trans hchain)
  change (0 : ℝ) = mfderiv J Rr t (e.symm a)
    (mfderivWithin K J e.symm (range J) a w) at he
  rw [hw, e.left_inv hx] at he
  exact he.symm

private theorem inward_derivative_pos {a : E n} (ha : a 0 = 0)
    {Ω : Set (E n)} (hΩ : IsOpen Ω) (haΩ : a ∈ Ω)
    {T : E n → ℝ} (hT : ContDiff ℝ ∞ T) (hD : fderiv ℝ T a ≠ 0)
    (hface : ∀ x ∈ Ω, x 0 = 0 → T x = 0)
    (hnn : ∀ x ∈ Ω, 0 ≤ x 0 → 0 ≤ T x) :
    0 < partialD 0 T a := by
  have hmin : IsLocalMinOn T (range J) a := by
    filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds haΩ), self_mem_nhdsWithin]
      with x hx hJ
    rw [hface a haΩ ha]
    exact hnn x hx (mem_range_iff.mp hJ)
  have hcurve : HasDerivAt (fun s : ℝ => a + s • (axis 0 : E n)) (axis 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis 0 : E n)).const_add a
  have htangent : axis 0 ∈ posTangentConeAt (range J) a := by
    refine hcurve.mem_posTangentConeAt (by simp) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mem_range_iff.mpr (by simpa [ha, axis] using (show (0 : ℝ) < x from hx).le)
  have hTd := hT.differentiable (by simp) a
  have hn := hmin.hasFDerivWithinAt_nonneg hTd.hasFDerivAt.hasFDerivWithinAt htangent
  refine lt_of_le_of_ne hn (fun he => hD ?_)
  ext u
  rw [defining_fderiv_face ha hΩ haΩ hTd hface, ← he, zero_mul]
  rfl

/-- The differential of a boundary defining function in the original preferred chart
has a nonzero normal entry and zero tangential entries at each boundary point. -/
theorem defining_chart_differential_at_face {t : M → ℝ} (ht : ContMDiff J Rr ∞ t)
    (htzero : EqOn t 0 ((J).boundary M)) (p : M) {y : E n}
    (hy : y ∈ (extChartAt J p).target) (hy₀ : y 0 = 0)
    (hne : mfderiv J Rr t ((extChartAt J p).symm y) ≠ 0) :
    let f := t ∘ (extChartAt J p).symm
    fderivWithin ℝ f (range J) y (axis 0) ≠ 0 ∧
      ∀ i ≠ 0, fderivWithin ℝ f (range J) y (axis i) = 0 := by
  let e := extChartAt J p
  let f := t ∘ e.symm
  obtain ⟨O, hO, hOT⟩ : ∃ O, IsOpen O ∧ e.target = O ∩ range J :=
    ⟨(J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target,
      (chartAt (EuclideanHalfSpace n) p).open_target.preimage (J).continuous_symm,
      extChartAt_target J p⟩
  have hyO : y ∈ O := (hOT ▸ hy).1
  have hyJ : y ∈ range J := extChartAt_target_subset_range p hy
  have hread := (T1Form.contDiffOn_read ht p).mono (show O ∩ range J ⊆ e.target from hOT.ge)
  obtain ⟨T, r, hr, hrO, hTs, hTA⟩ :=
    Global.Cap.exists_contDiff_extension_halfSpace hread (hO.mem_nhds hyO)
  have hD : fderiv ℝ T y ≠ 0 := by
    have hh := extended_chart_deriv_ne_zero ht p (e.map_target hy) hne hTs hr
    change EqOn T f (Metric.ball (e (e.symm y)) r ∩ range J) → fderiv ℝ T (e (e.symm y)) ≠ 0 at hh
    rw [e.right_inv hy] at hh
    exact hh hTA
  have hface (z : E n) (hz : z ∈ Metric.ball y r) (hz₀ : z 0 = 0) : T z = 0 := by
    have hzJ : z ∈ range J := mem_range_iff.2 (by rw [hz₀])
    have hzE : z ∈ e.target := hOT.ge ⟨hrO hz, hzJ⟩
    rw [hTA ⟨hz, hzJ⟩]
    apply htzero
    rw [← ModelWithCorners.compl_interior]
    intro hi
    have hsrc : e.symm z ∈ (chartAt (EuclideanHalfSpace n) p).source := by
      rw [← extChartAt_source J]
      exact e.map_target hzE
    have hh := (J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace n) p) hsrc
    change e.symm z ∈ (J).interior M ↔ e (e.symm z) ∈ interior e.target at hh
    have hzI : z ∈ interior e.target := e.right_inv hzE ▸ hh.mp hi
    have hp := interior_mono (extChartAt_target_subset_range p) hzI
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at hp
    exact hp.ne' hz₀
  have hTd := hTs.differentiable (by simp) y
  have hEq : T =ᶠ[𝓝[range J] y] f := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds y hr), self_mem_nhdsWithin]
      with z hz hzJ
    exact hTA ⟨hz, hzJ⟩
  have hDF := (hTd.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hEq.symm
    (hTA ⟨Metric.mem_ball_self hr, hyJ⟩).symm).fderivWithin ((J).uniqueDiffOn y hyJ)
  have hsplit := defining_fderiv_face hy₀ Metric.isOpen_ball (Metric.mem_ball_self hr) hTd hface
  change fderivWithin ℝ f (range J) y (axis 0) ≠ 0 ∧
    ∀ i ≠ 0, fderivWithin ℝ f (range J) y (axis i) = 0
  rw [hDF]
  constructor
  · intro he
    change partialD 0 T y = 0 at he
    apply hD
    ext v
    rw [hsplit, he, zero_mul]
    rfl
  · intro i hi
    rw [hsplit, show (axis i : E n) 0 = 0 by simp [axis, hi], mul_zero]


/-- Center the orthogonal defining coordinates in the preferred chart at an actual boundary
point. On the half-ball the resulting metric is the original metric in the new coordinates. -/
theorem exists_manifold_defining_flow_chart_at (g : Metric n M) {t : M → ℝ}
    (ht : ContMDiff J Rr ∞ t) (htzero : EqOn t 0 ((J).boundary M))
    (htpos : ∀ x ∈ (J).interior M, 0 < t x)
    (p : M) {x : M} (hxs : x ∈ (extChartAt J p).source)
    (hx : x ∈ (J).boundary M) (htD : mfderiv J Rr t x ≠ 0) :
    let e := extChartAt J p
    let a := e x
    ∃ (r : ℝ) (Ψ Φ : E n → E n), 0 < r ∧
      ContDiffOn ℝ ∞ Ψ (Metric.ball a r) ∧ IsOpen (Ψ '' Metric.ball a r) ∧
      ContDiffOn ℝ ∞ Φ (Ψ '' Metric.ball a r) ∧
      (∀ y ∈ Metric.ball a r, Φ (Ψ y) = y) ∧
      (∀ y, y 0 = 0 → Ψ y = y) ∧
      MapsTo Ψ (Metric.ball a r ∩ range J) e.target ∧
      (∀ y ∈ Metric.ball a r, 0 < y 0 → Ψ y ∈ interior e.target) ∧
      (∀ y ∈ Metric.ball a r, y 0 < 0 → Ψ y 0 < 0) ∧
      ∀ y ∈ Metric.ball a r ∩ range J, t (e.symm (Ψ y)) = y 0 ∧
        ∀ i ≠ 0, metricDot (coeff g p (Ψ y)) (fderiv ℝ Ψ y (axis i))
          (fderiv ℝ Ψ y (axis 0)) = 0 := by
  let e := extChartAt J p
  let a := e x
  have haE : a ∈ e.target := e.map_source hxs
  have haJ : a ∈ range J := extChartAt_target_subset_range p haE
  have ha₀ : a 0 = 0 := G10a.frontier_range_zero (G2.extChart_boundary_mem_frontier p hxs hx)
  obtain ⟨O, hO, hOT⟩ : ∃ O, IsOpen O ∧ e.target = O ∩ range J :=
    ⟨(J).symm ⁻¹' (chartAt (EuclideanHalfSpace n) p).target,
      (chartAt (EuclideanHalfSpace n) p).open_target.preimage (J).continuous_symm,
      extChartAt_target J p⟩
  have haO : a ∈ O := (hOT ▸ haE).1
  have hread := (T1Form.contDiffOn_read ht p).mono (show O ∩ range J ⊆ e.target from hOT.ge)
  obtain ⟨T, rT, hrT, hTO, hT, hTA⟩ :=
    Global.Cap.exists_contDiff_extension_halfSpace hread (hO.mem_nhds haO)
  have hg : ContDiffOn ℝ ∞ (coeff g p) (O ∩ range J) := by
    exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      (coeff_contDiffOn g p i j).mono hOT.ge
  obtain ⟨G, rG, hrG, hGO, hG, hGA⟩ :=
    Global.Cap.exists_contDiff_extension_halfSpace hg (hO.mem_nhds haO)
  let Ω := Metric.ball a rT ∩ Metric.ball a rG
  have hΩ : IsOpen Ω := Metric.isOpen_ball.inter Metric.isOpen_ball
  have haΩ : a ∈ Ω := ⟨Metric.mem_ball_self hrT, Metric.mem_ball_self hrG⟩
  have hG₀ : (G a).PosDef := hGA ⟨haΩ.2, haJ⟩ ▸ coeff_posDef g p haE
  have htarget (y : E n) (hy : y ∈ Ω) (hyJ : y ∈ range J) : y ∈ e.target := by
    rw [hOT]
    exact ⟨hTO hy.1, hyJ⟩
  have hint (y : E n) (hy : y ∈ e.target) :
      e.symm y ∈ (J).interior M ↔ 0 < y 0 := by
    change e.symm y ∈ (J).interior M ↔ y ∈ {z : E n | 0 < z 0}
    rw [← interior_range_modelWithCornersEuclideanHalfSpace]
    have hsrc : e.symm y ∈ (chartAt (EuclideanHalfSpace n) p).source := by
      rw [← extChartAt_source J]
      exact e.map_target hy
    have h := (J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace n) p) hsrc
    change e.symm y ∈ (J).interior M ↔ e (e.symm y) ∈ interior e.target at h
    rw [e.right_inv hy, hOT, interior_inter, hO.interior_eq] at h
    have hyO : y ∈ O := (hOT ▸ hy).1
    exact h.trans (and_iff_right hyO)
  have hTface (y : E n) (hy : y ∈ Ω) (hy₀ : y 0 = 0) : T y = 0 := by
    have hyJ : y ∈ range J := mem_range_iff.2 (by rw [hy₀])
    rw [hTA ⟨hy.1, hyJ⟩]
    refine htzero ?_
    rw [← ModelWithCorners.compl_interior]
    exact fun hi => (hint y (htarget y hy hyJ)).mp hi |>.ne' hy₀
  have hTnn (y : E n) (hy : y ∈ Ω) (hy₀ : 0 ≤ y 0) : 0 ≤ T y := by
    rcases eq_or_lt_of_le hy₀ with he | hlt
    · rw [hTface y hy he.symm]
    · have hyJ : y ∈ range J := mem_range_iff.2 hlt.le
      rw [hTA ⟨hy.1, hyJ⟩]
      exact (htpos _ ((hint y (htarget y hy hyJ)).2 hlt)).le
  have hT₀ := inward_derivative_pos ha₀ hΩ haΩ hT
    (extended_chart_deriv_ne_zero ht p hxs htD hT hrT hTA) hTface hTnn
  have hGsm (i j : Fin n) : ContDiffOn ℝ ∞ (fun x => G x i j) Ω :=
    (contDiff_pi.1 (contDiff_pi.1 hG i) j).contDiffOn
  obtain ⟨r, Ψ, Φ, hr, hΨ, hopen, hΦ, hleft, himage, hface, hflow⟩ :=
    exists_orthogonal_defining_flow_chart ha₀ hΩ haΩ hT.contDiffOn hTface hT₀ hGsm hG₀
  have hΨΩ (y : E n) (hy : y ∈ Metric.ball a r) : Ψ y ∈ Ω := himage ⟨y, hy, rfl⟩
  have hΨJ (y : E n) (hy : y ∈ Metric.ball a r ∩ range J) : Ψ y ∈ range J := by
    have hi := hflow y hy.1
    rcases eq_or_lt_of_le (mem_range_iff.mp hy.2) with hf | hs
    · rw [hface y hf.symm]
      exact hy.2
    · exact mem_range_iff.2 (hi.2.1 hs).le
  refine ⟨r, Ψ, Φ, hr, hΨ, hopen, hΦ, hleft, hface,
    fun y hy => htarget _ (hΨΩ y hy.1) (hΨJ y hy), ?_, ?_, ?_⟩
  · intro y hy hpos
    have hp' := (hflow y hy).2.1 hpos
    rw [hOT, interior_inter, hO.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]
    exact ⟨hTO (hΨΩ y hy).1, hp'⟩
  · exact fun y hy => (hflow y hy).2.2.1
  · intro y hy
    have hi := hflow y hy.1
    have hA := hTA ⟨(hΨΩ y hy.1).1, hΨJ y hy⟩
    have hB := hGA ⟨(hΨΩ y hy.1).2, hΨJ y hy⟩
    refine ⟨?_, hB ▸ hi.2.2.2.2⟩
    exact hA.symm.trans hi.1

/-- At the center of the preferred chart, the orthogonal coordinates are centered at that
boundary point. -/
theorem exists_manifold_defining_flow_chart (g : Metric n M) {t : M → ℝ}
    (ht : ContMDiff J Rr ∞ t) (htzero : EqOn t 0 ((J).boundary M))
    (htpos : ∀ x ∈ (J).interior M, 0 < t x)
    {p : M} (hp : p ∈ (J).boundary M) (htD : mfderiv J Rr t p ≠ 0) :
    let e := extChartAt J p
    let a := e p
    ∃ (r : ℝ) (Ψ Φ : E n → E n), 0 < r ∧
      ContDiffOn ℝ ∞ Ψ (Metric.ball a r) ∧ IsOpen (Ψ '' Metric.ball a r) ∧
      ContDiffOn ℝ ∞ Φ (Ψ '' Metric.ball a r) ∧
      (∀ y ∈ Metric.ball a r, Φ (Ψ y) = y) ∧
      (∀ y, y 0 = 0 → Ψ y = y) ∧
      MapsTo Ψ (Metric.ball a r ∩ range J) e.target ∧
      (∀ y ∈ Metric.ball a r, 0 < y 0 → Ψ y ∈ interior e.target) ∧
      ∀ y ∈ Metric.ball a r ∩ range J, t (e.symm (Ψ y)) = y 0 ∧
        ∀ i ≠ 0, metricDot (coeff g p (Ψ y)) (fderiv ℝ Ψ y (axis i))
          (fderiv ℝ Ψ y (axis 0)) = 0 := by
  obtain ⟨r, Ψ, Φ, hr, hΨ, ho, hΦ, hl, hf, hm, hi, _, hrest⟩ :=
    exists_manifold_defining_flow_chart_at g ht htzero htpos p (mem_extChartAt_source p) hp htD
  exact ⟨r, Ψ, Φ, hr, hΨ, ho, hΦ, hl, hf, hm, hi, hrest⟩

end LocalCalderon.Global.T12
