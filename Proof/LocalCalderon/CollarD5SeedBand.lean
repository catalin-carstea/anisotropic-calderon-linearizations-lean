module

public import Proof.LocalCalderon.CollarD5BandChart
import Proof.LocalCalderon.ENodeE2Rep
import Mathlib

/-! The prescribed separated cone and exterior cross on the moving band. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter TopologicalSpace MeasureTheory LocalCalderon.Thm21 D4X D4Local D1 C8.Src
open scoped Topology ENNReal
variable {n : ℕ}

def Collar.bandBases (C : Collar n) : Set (Horiz n) :=
  closure C.Y₀ ×ˢ univ

theorem Collar.bandBases_closed (C : Collar n) : IsClosed C.bandBases :=
  isClosed_closure.prod isClosed_univ

theorem Collar.bandBases_compact (C : Collar n) : IsCompact C.bandBases := by
  let : CompactSpace (UnitDirections n) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact (C.Y_compact.of_isClosed_subset isClosed_closure (C.Y₀_sub.trans interior_subset)).prod isCompact_univ

theorem Collar.bandBases_sub (C : Collar n) : C.bandBases ⊆ C.horizontal :=
  fun _ hz => ⟨C.Y₀_sub hz.1, hz.2⟩

theorem Collar.frontier_bandBases (C : Collar n) {z : Horiz n} (hz : z ∈ frontier C.bandBases) :
    z.1 ∈ C.Y \ C.Yh := by
  have hzK := C.bandBases_closed.frontier_subset hz
  refine ⟨interior_subset (C.bandBases_sub hzK).1, ?_⟩
  intro h
  have hsub : C.Y₀ ×ˢ (univ : Set (UnitDirections n)) ⊆ C.bandBases :=
    fun _ hw => ⟨subset_closure hw.1, hw.2⟩
  have hI := (C.Y₀_open.prod isOpen_univ).subset_interior_iff.2 hsub
    (show z ∈ C.Y₀ ×ˢ univ from ⟨C.Yh_sub h, mem_univ _⟩)
  exact hz.2 hI

/-- Removing an inward piece of the cone by its closure gives an open seed,
with the same separation threshold throughout the chart. -/
def FrontFamily.innerRemoval {C : Collar n} {m : ℕ} {a : ℝ}
    (D : FrontFamily C m a) (c : ℝ) : Set (P n) :=
  closure (D.e.symm '' (C.bandBases ×ˢ Ioc 0 c))

theorem FrontFamily.mem_innerRemoval {C : Collar n} {m : ℕ} {a c : ℝ}
    (D : FrontFamily C m a) (hc : c < a) {p : P n} (hp : p ∈ D.e.source) :
    p ∈ D.innerRemoval c ↔ (D.e p).1 ∈ C.bandBases ∧ (D.e p).2 ≤ c := by
  have htarget (w : Horiz n × ℝ) (hw : w ∈ C.bandBases ×ˢ Ioc 0 c) :
      w ∈ D.e.target := by
    rw [D.target]
    exact ⟨C.bandBases_sub hw.1,hw.2.1,hw.2.2.trans_lt hc⟩
  constructor
  · intro h
    by_contra hbad
    have hc' : IsClosed (C.bandBases ×ˢ Iic c) := C.bandBases_closed.prod isClosed_Iic
    have hV : {q : P n | D.e q ∈ (C.bandBases ×ˢ Iic c)ᶜ} ∈ 𝓝 p :=
      (D.e.continuousAt hp).eventually (hc'.isOpen_compl.mem_nhds hbad)
    obtain ⟨q, hqV, w, hw, rfl⟩ := mem_closure_iff_nhds.mp h _ hV
    exact hqV (by rw [D.e.right_inv (htarget w hw)]; exact ⟨hw.1,hw.2.2⟩)
  · rintro ⟨hz, hτ⟩
    apply subset_closure
    have hpT := D.target ▸ D.e.map_source hp
    exact ⟨D.e p, ⟨hz, ⟨hpT.2.1,hτ⟩⟩, D.e.left_inv hp⟩

theorem FrontChart.polar_inverse_at {C : Collar n} {m : ℕ} {a s : ℝ} {D : FrontFamily C m a}
    (F : FrontChart D s) {q : Horiz n × ℝ} (hq : q ∈ F.e.target) :
    D.e (F.e.symm q) = (q.1,F.radius q) := by
  have H := F.forward (F.e.symm q) (F.e.map_target hq)
  rw [F.e.right_inv hq] at H
  exact Prod.ext H.1 H.2

/-- Compactness at the zero-radius edge makes the removed region genuinely
short, including after taking its closure in the ambient product. -/
theorem FrontFamily.innerRemoval_ed_le {C : Collar n} {m : ℕ} {a c : ℝ}
    (D : FrontFamily C m a) {K : ℕ → ℝ} (hC : C.Bounded K)
    (hca : c < a) (haR : a < 2 * C.R) {p : P n} (hp : p ∈ D.innerRemoval c) :
    C.ed p.1 p.2 ≤ ENNReal.ofReal c := by
  let T := C.bandBases ×ˢ Icc (0 : ℝ) c
  let G : Horiz n × ℝ → P n := fun q =>
    if q.2 = 0 then (q.1.1,q.1.1) else D.e.symm q
  have hT : IsCompact T := C.bandBases_compact.prod isCompact_Icc
  have htgt (q : Horiz n × ℝ) (hq : q ∈ T) (ht : q.2 ≠ 0) : q ∈ D.e.target := by
    rw [D.target]
    exact ⟨C.bandBases_sub hq.1,lt_of_le_of_ne hq.2.1 ht.symm,hq.2.2.trans_lt hca⟩
  have h₂ (q : Horiz n × ℝ) (hq : q ∈ T) : (G q).2 = q.1.1 := by
    by_cases h : q.2 = 0
    · simp [G,h]
    · rw [show G q = D.e.symm q by simp [G,h]]
      have H := D.dist_eq _ (D.e.map_target (htgt q hq h))
      rw [D.e.right_inv (htgt q hq h)] at H
      exact H.1.symm
  have h₁ (q : Horiz n × ℝ) (hq : q ∈ T) :
      dist (G q).1 q.1.1 ≤ (2 * Real.sqrt (ccΛ K)) * q.2 := by
    by_cases h : q.2 = 0
    · simp [G,h]
    · obtain ⟨u, hu, hray⟩ := polar_inverse_ray hC haR D.source D.dist_eq D.direction_eq
        q.1 (C.bandBases_sub hq.1)
      have ht : 0 < q.2 := lt_of_le_of_ne hq.2.1 (Ne.symm h)
      rw [show G q = D.e.symm q by simp [G,h], ← Prod.eta q,
        hray q.2 ⟨ht,hq.2.2.trans_lt hca⟩, dist_eq_norm]
      exact ray_dist_le C hC (interior_subset (C.bandBases_sub hq.1).1) hu ht
        (hq.2.2.trans_lt (hca.trans haR))
  have hG : ContinuousOn G T := by
    intro q hq
    by_cases h : q.2 = 0
    · rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      have hq0 : G q = (q.1.1,q.1.1) := by simp [G,h]
      have hrad : ContinuousAt (fun w : Horiz n × ℝ => (2 * Real.sqrt (ccΛ K)) * w.2) q :=
        continuous_snd.continuousAt.const_mul _
      have hrad' := hrad.eventually (gt_mem_nhds (show 2 * Real.sqrt (ccΛ K) * q.2 < ε / 2 by
        rw [h,mul_zero]; positivity))
      have hy : Continuous (fun w : Horiz n × ℝ => w.1.1) := continuous_fst.comp continuous_fst
      have hy' := (Metric.tendsto_nhds.mp (hy.continuousAt (x := q)) (ε / 2) (by positivity))
      filter_upwards [self_mem_nhdsWithin, hrad'.filter_mono nhdsWithin_le_nhds,
        hy'.filter_mono nhdsWithin_le_nhds] with w hw hwr hwy
      rw [hq0, Prod.dist_eq, max_lt_iff, h₂ w hw]
      exact ⟨(dist_triangle _ w.1.1 _).trans_lt (by linarith [h₁ w hw]), by linarith⟩
    · have hqT := htgt q hq h
      have hev : D.e.symm =ᶠ[𝓝 q] G := by
        filter_upwards [continuous_snd.continuousAt.eventually (isOpen_compl_singleton.mem_nhds h)]
          with w hw
        exact (ite_eq_right hw).symm
      exact ((D.e.continuousAt_symm hqT).congr hev).continuousWithinAt
  have hsub : D.e.symm '' (C.bandBases ×ˢ Ioc 0 c) ⊆ G '' T := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨q,⟨hq.1,hq.2.1.le,hq.2.2⟩,by simp [G,hq.2.1.ne']⟩
  have hclosed := (hT.image_of_continuousOn hG).isClosed
  obtain ⟨q,hq,rfl⟩ := (closure_minimal hsub hclosed) hp
  by_cases h : q.2 = 0
  · have hy := interior_subset (C.bandBases_sub hq.1).1
    have hyΩ := C.Ωc_sub ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
    change C.ed (G q).1 (G q).2 ≤ _
    rw [show G q = (q.1.1,q.1.1) by simp [G,h]]
    change cedist C.g C.Ω q.1.1 q.1.1 ≤ _
    rw [BG.cedist_self _ hyΩ]
    exact bot_le
  · have hqT := htgt q hq h
    have H := D.dist_eq _ (D.e.map_target hqT)
    rw [D.e.right_inv hqT] at H
    have hd : C.ed (D.e.symm q).1 (D.e.symm q).2 < ⊤ := by
      have hP := D.source ▸ D.e.map_target hqT
      exact hP.2.2.trans ENNReal.ofReal_lt_top
    change C.ed (G q).1 (G q).2 ≤ _
    rw [show G q = D.e.symm q by simp [G,h]]
    apply (ENNReal.toReal_le_toReal hd.ne ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (hq.2.1.trans hq.2.2)]
    exact H.2.symm.trans_le hq.2.2

end LocalCalderon.Thm21.Geom
