module

public import Proof.LocalCalderon.GlobalDefs
import Proof.LocalCalderon.GlobalT12DefiningCaller
import Proof.LocalCalderon.GlobalT12ManifoldRegularity
import Proof.LocalCalderon.GlobalT12NormalTrace
import Proof.LocalCalderon.GlobalCapTensorL2
import Proof.LocalCalderon.GlobalT14BoundaryUCP
import Proof.LocalCalderon.GlobalT1DivGlue
import Proof.LocalCalderon.GlobalT1FormB4
import Proof.LocalCalderon.TransportMult
import Mathlib

/-! # T12: regularity and tangency of the maximal field on the cap -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global

open Filter Set MeasureTheory TopologicalSpace T12
open scoped Topology ContDiff Manifold

section Local

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem localL2_of_relOpen_cover {T : Set (E n)} {f : E n → ℝ}
    (hlocal : ∀ y ∈ T, ∃ O : Set (E n), IsOpen O ∧ y ∈ O ∧ LocalL2 (O ∩ T) f) :
    LocalL2 T f := by
  intro K hKT hK
  refine hK.induction_on (p := fun s => MemLp f 2 (volume.restrict s)) ?_ ?_ ?_ ?_
  · simp only [Measure.restrict_empty]; exact memLp_measure_zero
  · intro s t hst ht
    exact ht.mono_measure (Measure.restrict_mono hst le_rfl)
  · intro s t hs ht
    exact (hs.add_measure ht).mono_measure (Measure.restrict_union_le s t)
  · intro y hy
    obtain ⟨O, hO, hyO, hL⟩ := hlocal y (hKT hy)
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO y hyO
    refine ⟨K ∩ Metric.closedBall y (r / 2), inter_mem_nhdsWithin K
      (Metric.closedBall_mem_nhds y (half_pos hr)), ?_⟩
    exact hL _ (fun z hz => ⟨hrO (Metric.closedBall_subset_ball (half_lt_self hr) hz.2), hKT hz.1⟩)
      (hK.inter_right Metric.isClosed_closedBall)

/-- It suffices to verify the normal integration-by-parts identity in neighborhoods of the face. -/
private theorem byParts_of_boundary_local {T : Set (E n)} (hT : RelOpen T)
    {u d : E n → ℝ} (hu : LocalL2 T u) (hd : WeakPartial T 0 u d)
    (hlocal : ∀ y ∈ T, y ∉ interior T → ∃ O : Set (E n), IsOpen O ∧ y ∈ O ∧
      O ∩ range (𝓡∂ n) ⊆ T ∧ ByParts (O ∩ range (𝓡∂ n)) 0 u d) :
    ByParts T 0 u d := by
  refine T1Div.byParts_of_local' hT fun y hy => ?_
  by_cases hi : y ∈ interior T
  · obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp isOpen_interior y hi
    have hh := hd.2.mono (show (⟨Metric.ball y r, Metric.isOpen_ball⟩ : Opens (E n)) ≤
      ⟨interior T, isOpen_interior⟩ from hrT)
    have hm : MeasurableSet (Metric.ball y r) := Metric.isOpen_ball.measurableSet
    have hmem : ∀ᵐ z ∂volume.restrict (Metric.ball y r), z ∈ T :=
      (ae_restrict_mem hm).mono fun z hz => interior_subset (hrT hz)
    exact ⟨r, hr, (hh.congr_ae (hmem.mono fun z hz => (indicator_of_mem hz _).symm)).congr_ae_deriv
      (hmem.mono fun z hz => (indicator_of_mem hz _).symm)⟩
  · obtain ⟨O, hO, hyO, hOT, hb⟩ := hlocal y hy hi
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO y hyO
    have hh := hasWeakLineDerivOn_ghost hO (T1Div.localL2_mono hu hOT)
      (T1Div.localL2_mono hd.1 hOT) hb
    have hw := hh.mono (show (⟨Metric.ball y r, Metric.isOpen_ball⟩ : Opens (E n)) ≤ ghostOpen hO
      from fun z hz => Or.inl (hrO hz))
    have hm : MeasurableSet (Metric.ball y r) := Metric.isOpen_ball.measurableSet
    have hind (f : E n → ℝ) : (O ∩ range (𝓡∂ n)).indicator f =ᵐ[volume.restrict (Metric.ball y r)]
        T.indicator f := (ae_restrict_mem hm).mono fun z hz => by
      by_cases hzJ : z ∈ range (𝓡∂ n)
      · have hzo : z ∈ O ∩ range (𝓡∂ n) := ⟨hrO hz, hzJ⟩
        rw [indicator_of_mem hzo, indicator_of_mem (hOT hzo)]
      · have hzO : z ∉ O ∩ range (𝓡∂ n) := fun hh => hzJ hh.2
        have hzT : z ∉ T := fun hh => hzJ (hT.subset_range hh)
        rw [indicator_of_notMem hzO, indicator_of_notMem hzT]
    exact ⟨r, hr, (hw.congr_ae (hind u)).congr_ae_deriv (hind d)⟩

end Local

section Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]

local notation "N" => m + 1
local notation "J" => 𝓡∂ (m + 1)
local notation "Rr" => 𝓘(ℝ, ℝ)
local notation "Tg" => TangentSpace (𝓡∂ (m + 1))

omit [T2Space M] in
private theorem chart_interior_iff (p : M) {y : E N} (hy : y ∈ (extChartAt J p).target) :
    (extChartAt J p).symm y ∈ (J).interior M ↔ y ∈ interior (extChartAt J p).target := by
  let e := extChartAt J p
  have hs : e.symm y ∈ (chartAt (EuclideanHalfSpace N) p).source := by
    rw [← extChartAt_source J]
    exact e.map_target hy
  have h := (J).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace N) p) hs
  change e.symm y ∈ (J).interior M ↔ e (e.symm y) ∈ interior e.target at h
  rwa [e.right_inv hy] at h

private theorem tangent_field_of_defining_action {g : Metric N M} {k : Tensor N M} (hk : SymmetricL2 k)
    {t : M → ℝ} (ht : ContMDiff J Rr ∞ t) (htzero : EqOn t 0 ((J).boundary M))
    (htpos : ∀ x ∈ (J).interior M, 0 < t x)
    (htD : ∀ x ∈ (J).boundary M, mfderiv J Rr t x ≠ 0)
    {X : ∀ x : M, Tg x} {Dt : Form N M}
    (hXt : H1Zero (fun x => (directionAction t X x : ℂ)) Dt)
    (hX : LieOn g k X ((J).interior M)) : TangentLie g k X := by
  intro p
  let e := extChartAt J p
  let T := e.target
  let V := components X p
  have hT : RelOpen T := T1Div.relOpen_target (m := m) p
  have hU : e.target ∩ e.symm ⁻¹' ((J).interior M) = interior T := by
    ext y
    constructor
    · exact fun hy => (chart_interior_iff p hy.1).mp hy.2
    · exact fun hy => ⟨interior_subset hy, (chart_interior_iff p (interior_subset hy)).mpr hy⟩
  obtain ⟨D, hV, hD, hLie⟩ := hX p
  change (∀ a, LocalL2 (e.target ∩ e.symm ⁻¹' ((J).interior M)) (V a)) at hV
  change (∀ i a, WeakPartial (e.target ∩ e.symm ⁻¹' ((J).interior M)) i (V a) (D i a)) at hD
  change (∀ i j, ∀ᵐ y ∂volume.restrict (interior (e.target ∩ e.symm ⁻¹' ((J).interior M))),
    tensorCoeff k p i j y = ∑ a, (V a y * partialD a (fun z => coeff g p z i j) y +
      coeff g p y a j * D i a y + coeff g p y i a * D j a y)) at hLie
  rw [hU] at hV hD hLie
  simp only [interior_interior] at hLie
  have hLie' : ∀ᵐ y ∂volume.restrict (interior T), ∀ i j,
      tensorCoeff k p i j y = ∑ a, (V a y * partialD a (fun z => coeff g p z i j) y +
        coeff g p y a j * D i a y + coeff g p y i a * D j a y) :=
    ae_all_iff.2 fun i => ae_all_iff.2 (hLie i)
  have hbd {y : E N} (hy : y ∈ T) (hi : y ∉ interior T) :
      e.symm y ∈ (J).boundary M := by
    rw [← ModelWithCorners.compl_interior]
    exact fun h => hi ((chart_interior_iff p hy).mp h)
  have hlocal (y : E N) (hy : y ∈ T) :
      ∃ O : Set (E N), IsOpen O ∧ y ∈ O ∧ (∀ a, LocalL2 (O ∩ T) (V a)) ∧
        ∀ i a, LocalL2 (O ∩ T) (D i a) := by
    by_cases hi : y ∈ interior T
    · exact ⟨interior T, isOpen_interior, hi, fun a => T1Div.localL2_mono (hV a) inter_subset_left,
        fun i a => T1Div.localL2_mono (hD i a).1 inter_subset_left⟩
    · have hh := exists_localL2_field_jet_at_boundary g k hk ht htzero htpos hXt p
        (hbd hy hi) (e.map_target hy) (htD _ (hbd hy hi)) hV hD hLie'
      change ∃ O : Set (E N), IsOpen O ∧ e (e.symm y) ∈ O ∧
        (∀ a, LocalL2 (O ∩ T) (V a)) ∧ ∀ i a, LocalL2 (O ∩ T) (D i a) at hh
      rwa [e.right_inv hy] at hh
  have hV' (i : Fin N) : LocalL2 T (V i) := localL2_of_relOpen_cover fun y hy => by
    obtain ⟨O, hO, hyO, hv, _⟩ := hlocal y hy
    exact ⟨O, hO, hyO, hv i⟩
  have hD' (i a : Fin N) : WeakPartial T i (V a) (D i a) := by
    refine ⟨localL2_of_relOpen_cover (fun y hy => ?_), ?_⟩
    · obtain ⟨O, hO, hyO, _, hd⟩ := hlocal y hy
      exact ⟨O, hO, hyO, hd i a⟩
    · simpa only [interior_interior] using (hD i a).2
  refine ⟨D, hV', hD', byParts_of_boundary_local hT (hV' 0) (hD' 0 0) ?_, hLie⟩
  let c (i : Fin N) (y : E N) := fderivWithin ℝ (t ∘ e.symm) (range J) y (axis i)
  have hc (i : Fin N) : ContDiffOn ℝ ∞ (c i) T :=
    contDiffOn_dpart_real hT (T1Form.contDiffOn_read ht p) i
  have hface (y : E N) (hy : y ∈ T) (hy₀ : y 0 = 0) :
      c 0 y ≠ 0 ∧ ∀ i ≠ 0, c i y = 0 :=
    defining_chart_differential_at_face ht htzero p hy hy₀ (htD _ (hbd hy
      (fun hi => ((T1Div.mem_interior_iff_pos hT).mp hi).2.ne' hy₀)))
  intro y hy hi
  have hy₀ : y 0 = 0 := le_antisymm (le_of_not_gt fun h => hi
    ((T1Div.mem_interior_iff_pos hT).mpr ⟨hy, h⟩)) (mem_range_iff.mp (hT.subset_range hy))
  have hcy := (hface y hy hy₀).1
  obtain ⟨O₁, hO₁, hEq₁⟩ := continuousOn_iff'.1 (hc 0).continuousOn
    {s : ℝ | s ≠ 0} (isOpen_ne_fun continuous_id continuous_const)
  have ⟨O₂, hO₂, hEq₂⟩ := hT
  let O := O₁ ∩ O₂
  let R := O ∩ range J
  have hO : IsOpen O := hO₁.inter hO₂
  have hRT : R ⊆ T := fun z hz => hEq₂.ge ⟨hz.1.2, hz.2⟩
  have hyO : y ∈ O := ⟨(hEq₁ ▸ (show y ∈ (c 0) ⁻¹' {s : ℝ | s ≠ 0} ∩ T from ⟨hcy, hy⟩)).1,
    (hEq₂ ▸ hy).1⟩
  have hR : RelOpen R := ⟨O, hO, rfl⟩
  let w : E N → ℝ := directionAction t X ∘ e.symm
  let dw (z : E N) := (Dt (e.symm z) (frame p z 0)).re
  have hwC : LocalL2 T (fun z => (w z : ℂ)) := (hXt p).1
  have hdwC : LocalL2 T (fun z => Dt (e.symm z) (frame p z 0)) := ((hXt p).2.1 0).1
  have hwR : LocalL2 R (fun z => (w z : ℂ)) := T1Div.localL2_mono hwC hRT
  have hdwR : LocalL2 R (fun z => Dt (e.symm z) (frame p z 0)) := T1Div.localL2_mono hdwC hRT
  have hbC : ByParts T 0 (fun z => (w z : ℂ)) (fun z => Dt (e.symm z) (frame p z 0)) := (hXt p).2.2
  have hbR := ByParts.restrict_half hO hT.measurableSet hRT hT.subset_range hbC
  have hw : LocalL2 R w := by simpa only [Complex.ofReal_re] using localL2_re hwR
  have hdw : LocalL2 R dw := localL2_re hdwR
  have hb : ByParts R 0 w dw := by simpa only [Complex.ofReal_re] using byParts_re hR hwR hdwR hbR
  have heq : EqOn w (fun z => ∑ i, c i z * V i z) R := by
    intro z hz
    exact (T1Div.xu_eq_dr p (hRT hz) t X).symm
  refine ⟨O, hO, hyO, hRT, byParts_normal_of_defining_action hR
    (fun i => T1Div.localL2_mono (hV' i) hRT)
    (fun i a => T1Div.weakPartial_mono hRT hR (hD' i a)) (fun i => (hc i).mono hRT)
    (fun z hz => ?_) (fun i hi z hz h₀ => (hface z (hRT hz) h₀).2 i hi)
    hw hdw heq hb⟩
  have hzo : z ∈ O₁ ∩ T := ⟨hz.1.1, hRT hz⟩
  rw [← hEq₁] at hzo
  exact hzo.1

end Manifold

/-- The maximal interior field extends in (H¹) up to the boundary and has zero normal trace. -/
theorem field_H1_tangent {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : field_H1_tangentStmt n M := by
  cases n with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ m =>
    intro _ _ _ _ _ _ hn Γ hΓ c g g' μ μ' hμ hμ' hg k k' hk hck hinv X hX hXE
    let : SecondCountableTopology (EuclideanHalfSpace (m + 1)) := by
      change SecondCountableTopology {x : E (m + 1) // 0 ≤ x 0}
      infer_instance
    let : SecondCountableTopology M :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) M
    obtain ⟨q, hq⟩ := c.isConnected_E.nonempty
    obtain ⟨F, hFq, hF, hFE⟩ := exists_mem_nhds_isClosed_subset (c.isOpen_E.mem_nhds hq)
    let E₀ := interior F
    have hE₀E : closure E₀ ⊆ c.E := (closure_minimal interior_subset hF).trans hFE
    have hne : E₀.Nonempty := ⟨q, mem_interior_iff_mem_nhds.2 hFq⟩
    obtain ⟨_, t, _, Dt, _, _, _, _, _, ht, hp, hd, _, _, hXt⟩ :=
      harmonic_defining_field_component hn hΓ c hμ hμ' hg hk hck hinv hX hXE
        isOpen_interior hne hE₀E
    obtain ⟨k₀, hck₀, hk₀⟩ := Cap.exists_capTensor_aux c hk
    have he : k' = k₀ := by
      ext x v w
      by_cases hx : x ∈ range c.emb
      · obtain ⟨y, rfl⟩ := hx
        let J := 𝓡∂ (m + 1)
        have hs : Function.Surjective (mfderiv J J c.emb y) :=
          LinearMap.surjective_of_injective (f := (mfderiv J J c.emb y).toLinearMap)
            (Cap.mfderiv_emb_injective c y)
        obtain ⟨v', rfl⟩ := hs v
        obtain ⟨w', rfl⟩ := hs w
        exact (hck.1 y v' w').trans (hck₀.1 y v' w').symm
      · rw [hck.2 x hx, hck₀.2 x hx]
    have hk' : SymmetricL2 k' := he.symm ▸ hk₀
    exact tangent_field_of_defining_action hk' ht.1 ht.2.1 hp hd
      (show H1Zero (fun x => (directionAction t X x : ℂ)) (-Dt) from hXt) hX

end LocalCalderon.Global
