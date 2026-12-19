module

public import Proof.LocalCalderon.GlobalT13SeamTrace
import Proof.LocalCalderon.GlobalT1DivGlue
import Mathlib

/-! # T13: pullback of the tangent Lie field on a full cap -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace _root_.Metric TauCeti
open scoped ContDiff Manifold Topology

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "En" => LocalCalderon.E n
local notation "J" => 𝓡∂ n
local notation "T" => TangentSpace J

omit [T2Space M] [CompactSpace M] in
/-- The chart interior with the face portion above a relatively open boundary patch. -/
theorem relOpen_chart_patch (p : M) {Γ : Set M} (hΓ : Patch n Γ) :
    let e := extChartAt J p
    RelOpen (interior e.target ∪ (e.target ∩ e.symm ⁻¹' Γ)) := by
  let e := extChartAt J p
  let S := e.target
  let R := interior S ∪ (S ∩ e.symm ⁻¹' Γ)
  obtain ⟨V, hV, hVΓ⟩ := isOpen_induced_iff.mp hΓ.2.2
  have hVe (x : M) (hx : x ∈ (J).boundary M) : x ∈ V ↔ x ∈ Γ :=
    Iff.of_eq (congrArg (fun s : Set ((J).boundary M) => (⟨x, hx⟩ : (J).boundary M) ∈ s) hVΓ)
  obtain ⟨O, hO, hSO⟩ := chartTarget_relOpen (n := n) p
  obtain ⟨A, hA, hAV⟩ := continuousOn_iff'.mp (continuousOn_extChartAt_symm (I := J) p) V hV
  have hS : S = O ∩ range J := hSO
  have hI : interior S ⊆ range J := interior_subset.trans (hS ▸ inter_subset_right)
  have hAS : S ∩ e.symm ⁻¹' V = A ∩ S := by rw [inter_comm]; exact hAV
  have hR : R = interior S ∪ (A ∩ S) := by
    rw [← hAS]
    ext y
    constructor
    · rintro (hy | ⟨hy, hΓy⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨hy, (hVe _ (hΓ.2.1 hΓy)).2 hΓy⟩
    · rintro (hy | ⟨hy, hVy⟩)
      · exact Or.inl hy
      · by_cases hb : e.symm y ∈ (J).boundary M
        · exact Or.inr ⟨hy, (hVe _ hb).1 hVy⟩
        · left
          have hp : e.symm y ∈ (J).interior M :=
            (ModelWithCorners.compl_boundary (I := J) (M := M)) ▸ hb
          have hpos := (isInteriorPoint_iff_chart p (e.map_target hy)).1 hp
          change 0 < e (e.symm y) 0 at hpos
          rw [e.right_inv hy] at hpos
          rw [hS, interior_inter_range hO]
          exact ⟨(hS ▸ hy).1, hpos⟩
  refine ⟨interior S ∪ (A ∩ O), isOpen_interior.union (hA.inter hO), ?_⟩
  change R = _
  rw [hR]
  ext y
  constructor
  · rintro (hi | ⟨ha, hy⟩)
    · exact ⟨Or.inl hi, hI hi⟩
    · have hy' := hS ▸ hy
      exact ⟨Or.inr ⟨ha, hy'.1⟩, hy'.2⟩
  · rintro ⟨hi | ⟨ha, ho⟩, hh⟩
    · exact Or.inl hi
    · exact Or.inr ⟨ha, hS.symm ▸ (show y ∈ O ∩ range J from ⟨ho, hh⟩)⟩

/-- Replace the indicator of the part of the half-space inside a ball by the indicator of a
larger relatively open chart region containing that part. -/
private theorem weakLineDerivOn_enlarge_indicator {O R : Set En} (hO : IsOpen O)
    (hOR : O ∩ range J ⊆ R) (hRH : R ⊆ range J) {u d : En → ℝ} {i : Fin n}
    (h : HasWeakLineDerivOn volume ⟨O, hO⟩ ((O ∩ range J).indicator u)
      ((O ∩ range J).indicator d) (axis i)) :
    HasWeakLineDerivOn volume ⟨O, hO⟩ (R.indicator u) (R.indicator d) (axis i) := by
  have he (f : En → ℝ) : (O ∩ range J).indicator f =ᵐ[volume.restrict O] R.indicator f := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
    by_cases hH : x ∈ range J
    · rw [indicator_of_mem (s := O ∩ range J) ⟨hx, hH⟩, indicator_of_mem (hOR ⟨hx, hH⟩)]
    · rw [indicator_of_notMem (s := O ∩ range J) (fun h => hH h.2),
        indicator_of_notMem (fun h => hH (hRH h))]
  exact (h.congr_ae (he u)).congr_ae_deriv (he d)

/-- T13 on a cap covering the enlarged exterior. Such a cap exists for each measured patch
by `exists_fullExterior`. The same weak jet witnesses both face conditions and the equation. -/
theorem field_pullback_fullExterior {Γ : Set M} (c : Cap n Γ) (hc : c.CoversExterior)
    {g g' : Metric n M} (hg : CapMetric c g g') {k k' : Tensor n M} (hk : CapTensor c k k')
    {X' : ∀ x : M, T x} (hX' : TangentLie g' k' X') (hXE : ∀ x ∈ c.E, X' x = 0) :
    ∃ X : ∀ x : M, T x, (∀ x, mfderiv J J c.emb x (X x) = X' (c.emb x)) ∧
      WeakGaugeBy g c.Γstar k X := by
  refine ⟨pullVectorField c X', push_pullField c X', fun p => ?_⟩
  let e := extChartAt J p
  let S := e.target
  let u := components (pullVectorField c X') p
  obtain ⟨D, hL, hD, heq⟩ := pullField_weak_lie c hg hk hX' p
  refine ⟨D, hL, hD, ?_, ?_, heq⟩
  · have hS : RelOpen S := chartTarget_relOpen p
    refine T1Div.byParts_of_local' hS fun y hy => ?_
    obtain ⟨r, hr, hsub, hweak⟩ := pullField_normalTrace_piece c hc hX' hXE p hL hD hy
    exact ⟨r, hr, weakLineDerivOn_enlarge_indicator isOpen_ball hsub hS.subset_range hweak⟩
  · intro a
    let R := interior S ∪ (S ∩ e.symm ⁻¹' c.Γstar)
    have hR : RelOpen R := relOpen_chart_patch p c.patch_Γstar
    refine T1Div.byParts_of_local' hR fun y hy => ?_
    rcases hy with hy | ⟨hy, hyΓ⟩
    · obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      have hweak : HasWeakLineDerivOn volume ⟨ball y r, isOpen_ball⟩ (u a) (D 0 a) (axis 0) :=
        (hD 0 a).2.mono hsub
      have hind (f : En → ℝ) : f =ᵐ[volume.restrict (ball y r)] R.indicator f := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        exact (indicator_of_mem (Or.inl (hsub hx)) f).symm
      exact ⟨r, hr, (hweak.congr_ae (hind (u a))).congr_ae_deriv (hind (D 0 a))⟩
    · obtain ⟨r, hr, hsub, hweak⟩ := pullField_seamTrace_piece c hc hX' hXE p hD hy hyΓ 0 a
      have hyR : y ∈ R := Or.inr ⟨hy, hyΓ⟩
      have hRange := hR.subset_range
      obtain ⟨V, hV, hVR⟩ := hR
      obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.mp hV y (hVR ▸ hyR).1
      let s := min ρ r
      have hs : 0 < s := lt_min hρ hr
      have hsr : ball y s ⊆ ball y r := ball_subset_ball (min_le_right ρ r)
      have hsR : ball y s ∩ range J ⊆ R :=
        hVR ▸ inter_subset_inter_left _ ((ball_subset_ball (min_le_left ρ r)).trans hρV)
      have hind (f : En → ℝ) : (ball y r ∩ range J).indicator f
          =ᵐ[volume.restrict (ball y s)] R.indicator f := by
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
        by_cases hH : x ∈ range J
        · rw [indicator_of_mem (s := ball y r ∩ range J) ⟨hsr hx, hH⟩, indicator_of_mem (hsR ⟨hx, hH⟩)]
        · rw [indicator_of_notMem (s := ball y r ∩ range J) (fun h => hH h.2),
            indicator_of_notMem (fun h => hH (hRange h))]
      exact ⟨s, hs, ((hweak.mono hsr).congr_ae (hind (u a))).congr_ae_deriv (hind (D 0 a))⟩

end LocalCalderon.Global.Cap
