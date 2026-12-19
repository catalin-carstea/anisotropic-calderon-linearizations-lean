module

public import Proof.LocalCalderon.Thm21CrossOps
public import Proof.LocalCalderon.H10Form
import Proof.LocalCalderon.InhomPoincare
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Inhom
open MeasureTheory Set Filter LocalCalderon.Thm21.Cross
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

def smoothTests (B : Set (E n)) : Submodule ℂ (E n → ℂ) where
  carrier := {u | TestFn B u}
  zero_mem' := by
    change TestFn B (fun _ => 0)
    exact ⟨contDiff_const, by unfold HasCompactSupport tsupport; simp, by simp [tsupport]⟩
  add_mem' := by
    intro u v hu hv
    change TestFn B u at hu
    change TestFn B v at hv
    refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, ?_⟩
    refine (closure_minimal ?_ ((isClosed_tsupport u).union (isClosed_tsupport v))).trans
      (union_subset hu.2.2 hv.2.2)
    intro x hx
    by_contra h
    have hxu : x ∉ tsupport u := fun h' => h (Or.inl h')
    have hxv : x ∉ tsupport v := fun h' => h (Or.inr h')
    exact hx (by simp [Pi.add_apply, image_eq_zero_of_notMem_tsupport hxu,
        image_eq_zero_of_notMem_tsupport hxv])
  smul_mem' := by
    intro c u hu
    change TestFn B u at hu
    exact ⟨contDiff_const.smul hu.1, hu.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) u).trans hu.2.2⟩

def euclidJet (u : E n → ℂ) (x : E n) : Jet n :=
  WithLp.toLp 2 (fun o => o.elim (u x) (fun i => d1 u i x))

theorem euclidJet_continuous {u : E n → ℂ} (hu : ContDiff ℝ ∞ u) :
    Continuous (euclidJet u) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Option (Fin n) => ℂ)).comp
    (?_ : Continuous (fun (x : E n) (o : Option (Fin n)) => o.elim (u x) (fun i => d1 u i x)))
  refine continuous_pi fun o => ?_
  cases o with
  | none => exact hu.continuous
  | some i => exact continuous_d1 hu i

theorem euclidJet_memLp {B : Set (E n)} (hB : volume B ≠ ⊤) (u : smoothTests B) :
    MemLp (euclidJet (↑u : E n → ℂ)) 2 (volume.restrict B) := by
  have := isFiniteMeasure_restrict.mpr hB
  have ht : TestFn B u := u.2
  have hc := euclidJet_continuous ht.1
  have hcomp : HasCompactSupport (euclidJet (↑u : E n → ℂ)) := by
    apply ht.2.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    by_contra hx'
    have h0 := image_eq_zero_of_notMem_tsupport hx'
    have h' := ev_zero_of_notMem hx'
    apply hx
    ext o
    cases o with
    | none => exact h0
    | some i =>
      exact PU.d1_eq_zero_of_eventuallyEq h' i
  exact (hc.memLp_of_hasCompactSupport hcomp).restrict B

def euclidJetLp (B : Set (E n)) (hB : volume B ≠ ⊤) :
    smoothTests B →ₗ[ℂ] Lp (Jet n) 2 (volume.restrict B) where
  toFun u := (euclidJet_memLp hB u).toLp _
  map_add' u v := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun x => by
      ext o
      cases o with
      | none => rfl
      | some i =>
        exact IH.d1_add ((show TestFn B u from u.2).1.differentiable (by simp) x)
          ((show TestFn B v from v.2).1.differentiable (by simp) x) i
  map_smul' c u := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Eventually.of_forall fun x => by
      ext o
      cases o with
      | none => rfl
      | some i => exact d1_cmul c u i x

def euclidH10 (B : Set (E n)) (hB : volume B ≠ ⊤) :
    Submodule ℂ (Lp (Jet n) 2 (volume.restrict B)) :=
  (LinearMap.range (euclidJetLp B hB)).topologicalClosure

def euclidCoord {B : Set (E n)} (hB : volume B ≠ ⊤) (i : Option (Fin n)) :
    euclidH10 B hB →L[ℂ] Lp ℂ 2 (volume.restrict B) :=
  (EuclideanSpace.proj i : Jet n →L[ℂ] ℂ).compLpL 2 (volume.restrict B) |>.comp (euclidH10 B hB).subtypeL

theorem dense_euclidJet {B : Set (E n)} (hB : volume B ≠ ⊤) :
    DenseRange (fun u : smoothTests B => (⟨euclidJetLp B hB u,
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u)⟩ : euclidH10 B hB)) := by
  intro z
  rw [closure_subtype, ← Set.range_comp]
  change z.val ∈ closure (LinearMap.range (euclidJetLp B hB) : Set _)
  rw [← Submodule.topologicalClosure_coe]
  exact z.2

instance euclidH10_complete {B : Set (E n)} (hB : volume B ≠ ⊤) :
    CompleteSpace (euclidH10 B hB) := by
  have hc : IsClosed (euclidH10 B hB : Set (Lp (Jet n) 2 (volume.restrict B))) := by
    unfold euclidH10
    rw [Submodule.topologicalClosure_coe]
    exact isClosed_closure
  exact hc.completeSpace_coe

def toEuclidH10 {B : Set (E n)} (hB : volume B ≠ ⊤) (u : smoothTests B) :
    euclidH10 B hB :=
  ⟨euclidJetLp B hB u, Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ u)⟩

theorem ae_coord_toEuclidH10 {B : Set (E n)} (hB : volume B ≠ ⊤) (i : Option (Fin n))
    (u : smoothTests B) :
    ⇑(euclidCoord hB i (toEuclidH10 hB u)) =ᵐ[volume.restrict B]
      fun x => (euclidJet (↑u : E n → ℂ) x) i := by
  filter_upwards [(EuclideanSpace.proj i : Jet n →L[ℂ] ℂ).coeFn_compLpL (euclidJetLp B hB u),
    (euclidJet_memLp hB u).coeFn_toLp] with x hx hj
  exact hx.trans (congrArg (fun j : Jet n => j i) hj)

theorem poincare_euclidH10 (i : Fin n) (y : E n) {r : ℝ} (hr : 0 ≤ r)
    (hB : volume (Metric.ball y r) ≠ ⊤) (u : euclidH10 (Metric.ball y r) hB) :
    ‖euclidCoord hB none u‖ ^ 2 ≤ 4 * r ^ 2 * ‖euclidCoord hB (some i) u‖ ^ 2 := by
  have hclosed : IsClosed {w : euclidH10 (Metric.ball y r) hB |
      ‖euclidCoord hB none w‖ ^ 2 ≤ 4 * r ^ 2 * ‖euclidCoord hB (some i) w‖ ^ 2} :=
    isClosed_le ((euclidCoord hB none).continuous.norm.pow 2)
      (continuous_const.mul ((euclidCoord hB (some i)).continuous.norm.pow 2))
  refine closure_minimal ?_ hclosed (dense_euclidJet hB u)
  rintro _ ⟨v, rfl⟩
  change ‖euclidCoord hB none (toEuclidH10 hB v)‖ ^ 2 ≤
    4 * r ^ 2 * ‖euclidCoord hB (some i) (toEuclidH10 hB v)‖ ^ 2
  rw [L2_norm_sq, L2_norm_sq]
  have ht : TestFn (Metric.ball y r) v := v.2
  have hv0 := integral_congr_ae ((ae_coord_toEuclidH10 hB none v).mono fun x hx =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  have hvi := integral_congr_ae ((ae_coord_toEuclidH10 hB (some i) v).mono fun x hx =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) hx)
  rw [hv0, hvi]
  change (∫ x in Metric.ball y r, ‖v.val x‖ ^ 2) ≤
    4 * r ^ 2 * ∫ x in Metric.ball y r, ‖d1 v.val i x‖ ^ 2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (ht.2.2 h)), norm_zero]; norm_num),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [PU.d1_eq_zero_of_eventuallyEq (ev_zero_of_notMem (fun h => hx (ht.2.2 h))) i,
          norm_zero]; norm_num)]
  exact poincare_ball_coordinate i y hr ht.1 ht.2.1 (ht.2.2.trans Metric.ball_subset_closedBall)

end LocalCalderon.Thm21.Inhom
