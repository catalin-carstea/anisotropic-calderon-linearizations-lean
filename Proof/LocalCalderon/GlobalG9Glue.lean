module

public import Proof.LocalCalderon.GlobalG9Theta
import Mathlib
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-! # G9, gluing local `H²` data on balls -/

@[expose] public section
noncomputable section
namespace LocalCalderon.G9
open Set MeasureTheory Filter TopologicalSpace TauCeti
open scoped ContDiff Topology

variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem LocalL2.congr_ae {U : Set (E n)} {f g : E n → F} (h : LocalL2 U f)
    (hae : f =ᵐ[volume.restrict U] g) : LocalL2 U g := fun K hKU hK =>
  (h K hKU hK).ae_eq (ae_restrict_of_ae_restrict_of_subset hKU hae)

theorem LocalL2.mono_set {U U' : Set (E n)} {f : E n → F} (h : LocalL2 U f) (hU : U' ⊆ U) :
    LocalL2 U' f := fun K hKU hK => h K (hKU.trans hU) hK

theorem localL2_of_local {V : Set (E n)} {f : E n → F}
    (hloc : ∀ x ∈ V, ∃ r > 0, Metric.ball x r ⊆ V ∧ LocalL2 (Metric.ball x r) f) :
    LocalL2 V f := by
  intro K hKV hK
  refine hK.induction_on (p := fun t => MemLp f 2 (volume.restrict t)) ?_ ?_ ?_ ?_
  · simp only [Measure.restrict_empty]; exact memLp_measure_zero
  · intro s t hst ht
    exact ht.mono_measure (Measure.restrict_mono hst le_rfl)
  · intro s t hs ht
    exact (hs.add_measure ht).mono_measure (Measure.restrict_union_le s t)
  · intro x hx
    obtain ⟨r, hr, -, hl⟩ := hloc x (hKV hx)
    refine ⟨K ∩ Metric.closedBall x (r / 2), inter_mem_nhdsWithin K (Metric.closedBall_mem_nhds x
      (half_pos hr)), ?_⟩
    refine hl _ ?_ (hK.inter_right Metric.isClosed_closedBall)
    exact fun y hy => Metric.closedBall_subset_ball (by linarith) hy.2

/-- Local `H²` data on balls. -/
def LocalH2 [CompleteSpace F] (V : Opens (E n)) (w : E n → F) : Prop :=
  ∀ x ∈ V, ∃ r > 0, Metric.ball x r ⊆ V ∧ ∃ (D : Fin n → E n → F)
    (DD : Fin n → Fin n → E n → F),
    H2c ⟨Metric.ball x r, Metric.isOpen_ball⟩ w D DD ∧ LocalL2 (Metric.ball x r) w ∧
      (∀ i, LocalL2 (Metric.ball x r) (D i)) ∧ ∀ i j, LocalL2 (Metric.ball x r) (DD i j)

theorem LocalH2.glue [CompleteSpace F] {V : Opens (E n)} {w : E n → F} (h : LocalH2 V w) :
    ∃ (D : Fin n → E n → F) (DD : Fin n → Fin n → E n → F), H2c V w D DD ∧
      LocalL2 (V : Set (E n)) w ∧ (∀ i, LocalL2 (V : Set (E n)) (D i)) ∧
      ∀ i j, LocalL2 (V : Set (E n)) (DD i j) := by
  choose r hr hrV D DD hH hw hD hDD using fun x : V => h x x.2
  let B : V → Opens (E n) := fun x => ⟨Metric.ball (x : E n) (r x), Metric.isOpen_ball⟩
  have hBV : ∀ x : V, (B x : Set (E n)) ⊆ V := fun x => hrV x
  have hcov : (V : Set (E n)) ⊆ (⨆ x : V, B x : Opens (E n)) := fun y hy =>
    Opens.mem_iSup.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  -- first derivatives
  choose D' hD'w hD'ae using fun i : Fin n => exists_hasWeakLineDerivOn_iSup B
    (fun x => D x i) (u := w) (v := axis i) (μ := volume) (fun x => (hH x).1 i)
  -- second derivatives
  have h2 : ∀ (i j : Fin n) (x : V), HasWeakLineDerivOn volume (B x) (D' i) (DD x i j) (axis j) :=
    fun i j x => ((hH x).2 i j).congr_ae (hD'ae i x).symm
  choose DD' hDD'w hDD'ae using fun i j : Fin n => exists_hasWeakLineDerivOn_iSup B
    (fun x => DD x i j) (u := D' i) (v := axis j) (μ := volume) (fun x => h2 i j x)
  have hrV' : ∀ y : V, Metric.ball (y : E n) (r y) ⊆ (V : Set (E n)) := hrV
  refine ⟨D', DD', ⟨fun i => (hD'w i).mono hcov, fun i j => (hDD'w i j).mono hcov⟩, ?_, ?_, ?_⟩
  · exact localL2_of_local fun y hy => ⟨r ⟨y, hy⟩, hr ⟨y, hy⟩, hrV' ⟨y, hy⟩, hw ⟨y, hy⟩⟩
  · intro i
    exact localL2_of_local fun y hy => ⟨r ⟨y, hy⟩, hr ⟨y, hy⟩, hrV' ⟨y, hy⟩,
      LocalL2.congr_ae (hD ⟨y, hy⟩ i) (hD'ae i ⟨y, hy⟩).symm⟩
  · intro i j
    exact localL2_of_local fun y hy => ⟨r ⟨y, hy⟩, hr ⟨y, hy⟩, hrV' ⟨y, hy⟩,
      LocalL2.congr_ae (hDD ⟨y, hy⟩ i j) (hDD'ae i j ⟨y, hy⟩).symm⟩

end LocalCalderon.G9
