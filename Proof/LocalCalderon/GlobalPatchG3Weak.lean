module

public import Proof.LocalCalderon.GlobalDefs
public import Proof.LocalCalderon.GlobalPatchVolume
public import Proof.LocalCalderon.GlobalPatchMetric
public import Proof.LocalCalderon.TransportChain
public import Proof.LocalCalderon.WeakGreenLp
import Mathlib
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Jacobian

/-! # G3: weak derivatives of `u ∘ φ` in a coordinate patch -/

@[expose] public section
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Global
open Bundle Set MeasureTheory Filter TopologicalSpace Matrix
open scoped ContDiff Manifold Topology ENNReal

section Weak

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

local notation "J" => 𝓡∂ n
local notation "Ie" => 𝓘(ℝ, E n)

/-- `ContDiffOn` version of the weak chain rule along the coordinate axes. -/
theorem GP.hasWeakLineDerivOn_comp_axes_on {V U : Opens (E n)} {f : E n → ℂ} {F : Fin n → E n → ℂ}
    (hF : ∀ k, TauCeti.HasWeakLineDerivOn volume V f (F k) (axis k)) {g : E n → E n}
    (hg : ContDiffOn ℝ ∞ g U) (hdet : ∀ y ∈ (U : Set (E n)), (fderiv ℝ g y).det ≠ 0)
    (hmaps : MapsTo g U V) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume U (fun y => f (g y))
      (fun y => ∑ k, ((fderiv ℝ g y (axis i)) k) • F k (g y)) (axis i) := by
  have hF' : ∀ k, TauCeti.HasWeakLineDerivOn volume V f (F k) (axisBasis n k) := fun k => by
    rw [axisBasis_apply]; exact hF k
  have hfd := (axisBasis n).hasWeakFDerivOn_sum_smulRight (μ := volume) (hF ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩).locallyIntegrableOn
    hF'
  have hc := hfd.comp_contDiffOn_diffeo (U := U) (Φ := g) (hg.of_le (by simp)) hdet hmaps
  have hi := hc.hasWeakLineDerivOn (axis i)
  refine hi.congr_ae_deriv (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.comp_apply]
  simp [_root_.sum_apply, axisBasis]

theorem GP.det_chi_ne (g : Metric n M) (c : CoordPatch n M) (p : M) {y : E n}
    (hy : y ∈ GP.W c p) : (fderiv ℝ (extChartAt J p ∘ c.φ) y).det ≠ 0 := by
  intro h0
  have : 0 < Thm21.Jg (pullMetric g c.φ) y := Real.sqrt_pos.mpr (GP.pullMetric_posDef g c hy.1).det_pos
  rw [GP.jg_eq g c p hy, h0] at this
  simp at this

theorem GP.chi_mem_interior (c : CoordPatch n M) (p : M) {y : E n} (hy : y ∈ GP.W c p) :
    extChartAt J p (c.φ y) ∈ interior (extChartAt J p).target := by
  have h₁ := (J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ p)
    (by simpa only [extChartAt_source] using (show c.φ y ∈ (extChartAt J p).source from hy.2))
  exact h₁.1 (c.image_interior ⟨y, hy.1, rfl⟩)

theorem GP.weak_chart (g : Metric n M) (c : CoordPatch n M) {Ω : Set M} (hc : c.φ '' c.U ⊆ Ω)
    {u : M → ℂ} {Du : Form n M} (hH : H1On Ω u Du) (p : M) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume ⟨GP.W c p, GP.isOpen_W c p⟩ (u ∘ c.φ)
      (fun y => Du (c.φ y) (mfderiv Ie J c.φ y (axis i))) (axis i) := by
  set e := extChartAt J p with he
  have hV := hH p
  let Vo : Opens (E n) := ⟨interior (e.target ∩ e.symm ⁻¹' Ω), isOpen_interior⟩
  let Wo : Opens (E n) := ⟨GP.W c p, GP.isOpen_W c p⟩
  have hF : ∀ k, TauCeti.HasWeakLineDerivOn volume Vo (u ∘ e.symm)
      (fun y => Du (e.symm y) (frame p y k)) (axis k) := fun k => (hV.2 k).2
  have hmaps : MapsTo (e ∘ c.φ) (Wo : Set (E n)) (Vo : Set (E n)) := by
    intro y hy
    have hN : IsOpen (interior e.target ∩ e.symm ⁻¹' (c.φ '' (c.U : Set (E n)))) :=
      ((continuousOn_extChartAt_symm (I := J) p).mono interior_subset).isOpen_inter_preimage isOpen_interior
        c.isOpen_image
    refine interior_maximal ?_ hN ⟨GP.chi_mem_interior c p hy, ?_⟩
    · intro z hz
      exact ⟨interior_subset hz.1, hc hz.2⟩
    · change e.symm (e (c.φ y)) ∈ c.φ '' (c.U : Set (E n))
      rw [e.left_inv hy.2]; exact ⟨y, hy.1, rfl⟩
  have h1 := GP.hasWeakLineDerivOn_comp_axes_on (U := Wo) hF (GP.contDiffOn_chi c p)
    (fun y hy => GP.det_chi_ne g c p hy) hmaps i
  have hm : MeasurableSet (GP.W c p) := (GP.isOpen_W c p).measurableSet
  refine (h1.congr_ae ?_).congr_ae_deriv ?_
  · refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun y hy => ?_)
    show u (e.symm (e (c.φ y))) = u (c.φ y)
    rw [e.left_inv hy.2]
  · refine (ae_restrict_iff' hm).2 (Eventually.of_forall fun y hy => ?_)
    show ∑ k, (fderiv ℝ (e ∘ c.φ) y (axis i) k) • Du (e.symm (e (c.φ y))) (frame p (e (c.φ y)) k) =
      Du (c.φ y) (mfderiv Ie J c.φ y (axis i))
    rw [GP.mfderiv_axis_eq c p hy.1 hy.2 i]
    refine Eq.trans ?_ (form_sum_apply Du (c.φ y) (fun k => (fderiv ℝ (e ∘ c.φ) y (axis i)) k)
      (fun k => (frame p (e (c.φ y)) k : E n))).symm
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact form_congr_point Du (e.left_inv hy.2) _

theorem GP.weak_patch (g : Metric n M) (c : CoordPatch n M) {Ω : Set M} (hc : c.φ '' c.U ⊆ Ω)
    {u : M → ℂ} {Du : Form n M} (hH : H1On Ω u Du) (i : Fin n) :
    TauCeti.HasWeakLineDerivOn volume c.U (u ∘ c.φ)
      (fun y => Du (c.φ y) (mfderiv Ie J c.φ y (axis i))) (axis i) := by
  have hcov : (⨆ p : M, (⟨GP.W c p, GP.isOpen_W c p⟩ : Opens (E n))) = c.U := by
    apply SetLike.ext'
    rw [Opens.coe_iSup]
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨p, hp⟩; exact hp.1
    · intro hy
      exact ⟨c.φ y, hy, mem_extChartAt_source (c.φ y)⟩
  rw [← hcov, TauCeti.hasWeakLineDerivOn_iSup_iff]
  exact fun p => GP.weak_chart g c hc hH p i

theorem GP.l2_chart (g : Metric n M) (c : CoordPatch n M) {Ω : Set M} (hc : c.φ '' c.U ⊆ Ω)
    {u : M → ℂ} {Du : Form n M} (hH : H1On Ω u Du) (p : M) {K : Set (E n)}
    (hK : K ⊆ GP.W c p) (hKc : IsCompact K) : MemLp (u ∘ c.φ) 2 (volume.restrict K) := by
  set e := extChartAt J p with he
  have hV := (hH p).1
  have himg : IsCompact ((e ∘ c.φ) '' K) :=
    hKc.image_of_continuousOn ((GP.contDiffOn_chi c p).continuousOn.mono hK)
  have hsub : (e ∘ c.φ) '' K ⊆ e.target ∩ e.symm ⁻¹' Ω := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨interior_subset (GP.chi_mem_interior c p (hK hy)), ?_⟩
    show e.symm (e (c.φ y)) ∈ Ω
    rw [e.left_inv (hK hy).2]; exact hc ⟨y, (hK hy).1, rfl⟩
  have hu : MemLp (u ∘ e.symm) 2 (volume.restrict ((e ∘ c.φ) '' K)) := hV _ hsub himg
  have h2 := hu.comp_restrict_of_isCompact (GP.isOpen_W c p) ((GP.contDiffOn_chi c p).of_le (by simp))
    (fun y hy => GP.det_chi_ne g c p (hK hy)) hKc hK
  refine h2.ae_eq ?_
  refine ae_restrict_of_forall_mem hKc.measurableSet fun y hy => ?_
  show u (e.symm (e (c.φ y))) = u (c.φ y)
  rw [e.left_inv (hK hy).2]

theorem GP.l2Loc_patch (g : Metric n M) (c : CoordPatch n M) {Ω : Set M} (hc : c.φ '' c.U ⊆ Ω)
    {u : M → ℂ} {Du : Form n M} (hH : H1On Ω u Du) : L2Loc (c.U : Set (E n)) (u ∘ c.φ) := by
  intro K hK hKc
  have hex : ∀ y (hy : y ∈ K), ∃ N : Set (E n), N ∈ 𝓝 y ∧ N ⊆ GP.W c (c.φ y) ∧ IsCompact N :=
    fun y hy => local_compact_nhds ((GP.isOpen_W c (c.φ y)).mem_nhds ⟨hK hy, mem_extChartAt_source _⟩)
  choose N hN1 hN2 hN3 using hex
  obtain ⟨t, ht⟩ := hKc.elim_nhds_subcover' (fun y hy => N y hy) fun y hy => hN1 y hy
  have hsub : K ⊆ ⋃ i ∈ t, (K ∩ N i.1 i.2) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion₂.2 ⟨i, hi, hy, hyi⟩
  have := memLp_biUnion (μ := volume) (f := u ∘ c.φ) (q := 2) (fun i : K => K ∩ N i.1 i.2)
    (fun i => GP.l2_chart g c hc hH (c.φ i.1) ((inter_subset_right).trans (hN2 _ _))
      (hKc.inter_right (hN3 _ _).isClosed)) t
  exact this.mono_measure (Measure.restrict_mono hsub le_rfl)

end Weak

end LocalCalderon.Global
