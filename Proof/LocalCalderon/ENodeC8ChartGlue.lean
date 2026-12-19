module

public import Proof.LocalCalderon.ENodeC8PairChart
public import Proof.LocalCalderon.ENodeC8OpenGlue
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology TopologicalSpace MeasureTheory _root_.Metric
open LocalCalderon LocalCalderon.Thm21 Src
variable {n : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def chartBox (e : OpenPartialHomeomorph (P n) (Z × ℝ)) (W : Set Z) (a b : ℝ) : Set (P n) :=
  e.source ∩ e ⁻¹' (W ×ˢ Ioo a b)

omit [NormedSpace ℝ Z] in
theorem chartBox_open (e : OpenPartialHomeomorph (P n) (Z × ℝ)) {W : Set Z}
    (hW : IsOpen W) (a b : ℝ) : IsOpen (chartBox e W a b) :=
  e.continuousOn.isOpen_inter_preimage e.open_source (hW.prod isOpen_Ioo)

omit [NormedSpace ℝ Z] in
theorem chartBox_image (e : OpenPartialHomeomorph (P n) (Z × ℝ)) {W : Set Z} {a b : ℝ}
    (hW : W ×ˢ Ioo a b ⊆ e.target) : chartBox e W a b = e.symm '' (W ×ˢ Ioo a b) := by
  ext p
  constructor
  · rintro ⟨hs,hp⟩
    exact ⟨e p, hp, e.left_inv hs⟩
  · rintro ⟨q,hq,rfl⟩
    refine ⟨e.map_target (hW hq),?_⟩
    change e (e.symm q) ∈ W ×ˢ Ioo a b
    rwa [e.right_inv (hW hq)]

theorem chartBox_connected (e : OpenPartialHomeomorph (P n) (Z × ℝ)) {W : Set Z} {a b : ℝ}
    (hW : W ×ˢ Ioo a b ⊆ e.target) (hc : IsConnected W) (hab : a < b) :
    IsConnected (chartBox e W a b) := by
  rw [chartBox_image e hW]
  exact (hc.prod (isConnected_Ioo hab)).image _ (e.continuousOn_symm.mono hW)

/-- Local chart boxes with lower ends below the known level, and a common
upper end, glue across every overlap by vertical continuation. -/
theorem chartBox_glue {L₁ L₂ : Op n} {U : Opens (E n)} (h₁ : L₁.Admissible U)
    (h₂ : L₂.Admissible U) {src : P n → ℂ} (hs : L2LocOn (UU U) src)
    (e : OpenPartialHomeomorph (P n) (Z × ℝ)) {S : Set (P n)} (hS : IsOpen S)
    (hSU : S ⊆ UU U) {F : P n → ℂ} (hF : WeakSrc L₁ L₂ src S F)
    {c b : ℝ} (hcb : c < b)
    {ι : Type*} (W : ι → Set Z) (a : ι → ℝ) (G : ι → P n → ℂ)
    (hW : ∀ i, IsOpen (W i)) (ha : ∀ i, a i < c)
    (ht : ∀ i, W i ×ˢ Ioo (a i) b ⊆ e.target)
    (hU : ∀ i, chartBox e (W i) (a i) b ⊆ UU U)
    (hG : ∀ i, WeakSrc L₁ L₂ src (chartBox e (W i) (a i) b) (G i))
    (hKnown : ∀ i, chartBox e (W i) (a i) c ⊆ S)
    (hag : ∀ i, G i =ᵐ[volume.restrict (chartBox e (W i) (a i) b ∩ S)] F) :
    ∃ H : P n → ℂ, WeakSrc L₁ L₂ src (S ∪ ⋃ i, chartBox e (W i) (a i) b) H ∧
      H =ᵐ[volume.restrict S] F := by
  refine weakSrc_glue_seeded_cover h₁ h₂ hs hS hSU hF (fun i => chartBox e (W i) (a i) b)
    G (fun i => chartBox_open e (hW i) _ _) hU hG hag ?_
  intro i j p hp
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ((hW i).inter (hW j)) (e p).1 ⟨hp.1.2.1,hp.2.2.1⟩
  let W' := ball (e p).1 r
  let a' := max (a i) (a j)
  have ha' : a' < c := max_lt (ha i) (ha j)
  have hMi : chartBox e W' a' b ⊆ chartBox e (W i) (a i) b :=
    fun q hq => ⟨hq.1,(hball hq.2.1).1,(le_max_left ..).trans_lt hq.2.2.1,hq.2.2.2⟩
  have hMj : chartBox e W' a' b ⊆ chartBox e (W j) (a j) b :=
    fun q hq => ⟨hq.1,(hball hq.2.1).2,(le_max_right ..).trans_lt hq.2.2.1,hq.2.2.2⟩
  have hT : W' ×ˢ Ioo a' b ⊆ e.target :=
    fun q hq => ht i ⟨(hball hq.1).1,(le_max_left ..).trans_lt hq.2.1,hq.2.2⟩
  have hmem : p ∈ chartBox e W' a' b :=
    ⟨hp.1.1,mem_ball_self hr,max_lt hp.1.2.2.1 hp.2.2.2.1,hp.1.2.2.2⟩
  have hconn := chartBox_connected e hT
    ((convex_ball _ _).isConnected ⟨(e p).1,mem_ball_self hr⟩) (ha'.trans hcb)
  obtain ⟨t,htl,htr⟩ := exists_between ha'
  let q := ((e p).1,t)
  have hq : q ∈ W' ×ˢ Ioo a' b := ⟨mem_ball_self hr,htl,htr.trans hcb⟩
  have hqt := hT hq
  refine ⟨_,chartBox_open e isOpen_ball _ _,hconn,hmem,subset_inter hMi hMj,⟨e.symm q,?_⟩⟩
  have hqE := e.right_inv hqt
  have hqp : e.symm q ∈ chartBox e W' a' b := by
    refine ⟨e.map_target hqt,?_⟩
    change e (e.symm q) ∈ W' ×ˢ Ioo a' b
    rwa [hqE]
  refine ⟨hqp,hKnown i ?_⟩
  refine ⟨(hMi hqp).1,(hMi hqp).2.1,(hMi hqp).2.2.1,?_⟩
  simpa [hqE,q] using htr


/-- An open set containing the image of a compact vertical segment also
contains the images of an open cylinder around that segment. -/
theorem chartBox_of_compact_fibre (e : OpenPartialHomeomorph (P n) (Z × ℝ))
    {z : Z} {a b : ℝ} {N : Set (P n)} (hN : IsOpen N)
    (htarget : ∀ t ∈ Icc a b, (z,t) ∈ e.target ∧ e.symm (z,t) ∈ N) :
    ∃ r > 0, ball z r ×ˢ Icc a b ⊆ e.target ∧ chartBox e (ball z r) a b ⊆ N := by
  let D := e.target ∩ e.symm ⁻¹' N
  have hDo : IsOpen D :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hN
  have hnear : ∀ᶠ z' in 𝓝 z, ∀ t ∈ Icc a b, (z',t) ∈ D :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => hDo.mem_nhds (htarget t ht)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨r,hr,fun p hp => (hball hp.1 _ hp.2).1,?_⟩
  rintro q ⟨hq,hqB⟩
  have h := hball hqB.1 (e q).2 (Ioo_subset_Icc_self hqB.2)
  have hh : e.symm (e q) ∈ N := h.2
  rwa [e.left_inv hq] at hh

end LocalCalderon.Thm21.Geom.C8
