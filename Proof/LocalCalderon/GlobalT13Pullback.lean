module

public import Proof.LocalCalderon.GlobalT13LieChart
import Proof.LocalCalderon.GlobalG6Core
import Proof.LocalCalderon.GlobalG9Glue
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! # T13: gluing the pulled-back weak Lie equation up to the chart faces -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Global.Cap
open Set Filter MeasureTheory TopologicalSpace _root_.Metric
open scoped ContDiff Manifold Topology ENNReal

variable {n : ℕ} [NeZero n]
local notation "En" => LocalCalderon.E n
local notation "J" => 𝓡∂ n

private theorem localL2_of_halfBalls {S : Set En} (hS : S ⊆ range J)
    {u : En → ℝ} (r : S → ℝ) (hr : ∀ y, 0 < r y)
    (hL : ∀ y : S, LocalL2 (ball (y : En) (r y) ∩ range J) u) :
    LocalL2 S u := by
  intro K hKS hK
  let a (y : K) : S := ⟨(y : En), hKS y.2⟩
  let W (y : K) := ball (y : En) (r (a y) / 2)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun y hy => W ⟨y, hy⟩)
    (fun y hy => ball_mem_nhds y (half_pos (hr (a ⟨y, hy⟩))))
  have hm (y : K) : MemLp u 2 (volume.restrict (W y ∩ range J)) := by
    have hcompact := (isCompact_closedBall (x := (y : En)) (r (a y) / 2)).inter_right (J).isClosed_range
    refine (hL (a y) _ (inter_subset_inter_left _
      (closedBall_subset_ball (half_lt_self (hr (a y))))) hcompact).mono_measure ?_
    exact Measure.restrict_mono (inter_subset_inter_left _ ball_subset_closedBall) le_rfl
  refine (memLp_biUnion (fun y : K => W y ∩ range J) hm t).mono_measure
    (Measure.restrict_mono ?_ le_rfl)
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion₂.mpr ⟨y, hyt, hxy, hS (hKS hx)⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
local notation "T" => TangentSpace J

/-- The cap pullback has weak first derivatives up to each chart face and satisfies the Lie
equation in the original interior. The relevant face traces use these same derivatives. -/
theorem pullField_weak_lie {Γ : Set M} (c : Cap n Γ)
    {g g' : Metric n M} (hg : CapMetric c g g') {k k' : Tensor n M} (hk : CapTensor c k k')
    {X : ∀ x : M, T x} (hX : TangentLie g' k' X) (p : M) :
    let S := (extChartAt J p).target
    let W := components (pullVectorField c X) p
    ∃ D : Fin n → Fin n → En → ℝ,
      (∀ a, LocalL2 S (W a)) ∧ (∀ i a, WeakPartial S i (W a) (D i a)) ∧
      ∀ i j, ∀ᵐ y ∂volume.restrict (interior S),
        tensorCoeff k p i j y = ∑ a,
          (W a y * partialD a (fun z => coeff g p z i j) y +
            coeff g p y a j * D i a y + coeff g p y i a * D j a y) := by
  classical
  let S := (extChartAt J p).target
  let W := components (pullVectorField c X) p
  have pieces (x : S) : ∃ r > 0, ball (x : En) r ∩ range J ⊆ S ∧
      ∃ D : Fin n → Fin n → En → ℝ,
        (∀ a, LocalL2 (ball (x : En) r ∩ range J) (W a)) ∧
        (∀ i a, WeakPartial (ball (x : En) r ∩ range J) i (W a) (D i a)) ∧
        ∀ i j, ∀ᵐ y ∂volume.restrict (interior (ball (x : En) r ∩ range J)),
          tensorCoeff k p i j y = ∑ a,
            (W a y * partialD a (fun z => coeff g p z i j) y +
              coeff g p y a j * D i a y + coeff g p y i a * D j a y) := by
    let q := c.emb ((extChartAt J p).symm x)
    obtain ⟨F, r, hr, hF, hdom, hEq, hder, hdet, hmap⟩ := exists_pullField_chart c p x.2
    have hB : RelOpen (ball (x : En) r ∩ range J) := ⟨_, isOpen_ball, rfl⟩
    obtain ⟨D', hL', hD', -, hLie'⟩ := hX q
    obtain ⟨hL, hD⟩ := pullField_weak_chart_piece c X p q hB hdom hF hEq hder hdet hmap D' hL' hD'
    exact ⟨r, hr, hdom.trans inter_subset_left, _, hL, hD,
      pullField_lie_chart_piece c hg hk X p q hdom hF hEq hder hdet hmap hD hD' hLie'⟩
  choose r hr hsub L hV hL hEq using pieces
  let B (x : S) := ball (x : En) (r x) ∩ range J
  let U (x : S) : Opens En := ⟨interior (B x), isOpen_interior⟩
  have hSU : interior S = (↑(⨆ x, U x) : Set En) := by
    rw [Opens.coe_iSup]
    refine subset_antisymm ?_ (iUnion_subset fun x => interior_mono (hsub x))
    intro y hy
    refine mem_iUnion.mpr ⟨⟨y, interior_subset hy⟩, ?_⟩
    change y ∈ interior (ball y (r ⟨y, interior_subset hy⟩) ∩ range J)
    rw [interior_inter_range isOpen_ball]
    exact ⟨mem_ball_self (hr _), by
      obtain ⟨O, hO, hSO⟩ := chartTarget_relOpen (n := n) p
      change y ∈ interior ((extChartAt J p).target) at hy
      rw [hSO, interior_inter_range hO] at hy
      exact hy.2⟩
  choose D hWeak hDae using fun (i a : Fin n) =>
    TauCeti.exists_hasWeakLineDerivOn_iSup U (fun x => L x i a) (fun x => (hL x i a).2)
  have hDae' (i a : Fin n) (x : S) : D i a =ᵐ[volume.restrict (B x)] L x i a := by
    rw [show volume.restrict (B x) = volume.restrict (U x : Set En) by
      change volume.restrict (ball (x : En) (r x) ∩ range J) =
        volume.restrict (interior (ball (x : En) (r x) ∩ range J))
      rw [interior_inter_range isOpen_ball]
      exact Measure.restrict_congr_set (G6.face_null_sets _ _)]
    exact hDae i a x
  have hSH := (chartTarget_relOpen (n := n) p).subset_range
  refine ⟨D, fun a => localL2_of_halfBalls hSH r hr (fun x => hV x a),
    fun i a => ⟨localL2_of_halfBalls hSH r hr (fun x =>
      G9.LocalL2.congr_ae (hL x i a).1 (hDae' i a x).symm), ?_⟩, ?_⟩
  · have he : (⟨interior S, isOpen_interior⟩ : Opens En) = ⨆ x, U x :=
      SetLike.coe_injective hSU
    rw [he]
    exact hWeak i a
  · intro i j
    have hlocal (x : S) : ∀ᵐ y ∂(volume.restrict (U x : Set En)),
        tensorCoeff k p i j y = ∑ a,
          (W a y * partialD a (fun z => coeff g p z i j) y +
            coeff g p y a j * D i a y + coeff g p y i a * D j a y) := by
      filter_upwards [hEq x i j, ae_all_iff.mpr (fun a => hDae i a x),
        ae_all_iff.mpr (fun a => hDae j a x)] with y hy hi hj
      simpa only [hi, hj] using hy
    have hc : interior S ⊆ ⋃ x, (U x : Set En) := by
      rw [hSU, Opens.coe_iSup]
    let : Nonempty S := ⟨⟨extChartAt J p p, mem_extChartAt_target p⟩⟩
    obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof (interior S)).indexed_countable_subcover
      (fun x => (U x : Set En)) (fun x => (U x).isOpen) hc
    refine ae_restrict_of_ae_restrict_of_subset hf ?_
    exact (ae_restrict_iUnion_iff (fun m => (U (f m) : Set En)) _).mpr (fun m => hlocal (f m))

end LocalCalderon.Global.Cap
