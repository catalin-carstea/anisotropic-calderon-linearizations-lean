module
public import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarBridge

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Topology ENNReal
open LocalCalderon.Thm21
variable {n : ℕ}
namespace Collar
variable (C : Collar n)

private def enode_lower (m : ℕ) (s : ℝ) (y : E n) :=
  min (C.dstar m) (2 * C.r m s y / 3)

private theorem enode_lower_cont (m : ℕ) (s : ℝ) :
    ContinuousOn (C.enode_lower m s) C.Y := by
  exact continuous_min.continuousOn.comp
    ((continuousOn_const (c := C.dstar m)).prodMk
      (((C.enode_r_continuousOn m s).const_mul 2).div_const 3)) (mapsTo_univ _ _)

private theorem enode_lower_pos (m : ℕ) {s : ℝ} (hs : 0 < s) (y : E n) :
    0 < C.enode_lower m s y := by
  have := BG.Collar_r_pos C (m := m) hs y
  have := C.t₀_pos
  unfold enode_lower dstar
  positivity

/-- Every positive-scale tube is open. -/
theorem enode_tube_open (m : ℕ) (s : ℝ) : IsOpen (C.Tube m s) := by
  let O := (C.Ω : Set (E n)) ×ˢ interior C.Y
  have hO : IsOpen O := C.Ω.isOpen.prod isOpen_interior
  have he : ContinuousOn (fun p : P n => C.ed p.1 p.2) O := fun p hp =>
    (C.enode_ed_continuousAt hp.1 (C.Y_sub_Ω (interior_subset hp.2))).continuousWithinAt
  have hL : ContinuousOn (fun p : P n => ENNReal.ofReal (C.enode_lower m s p.2)) O :=
    ENNReal.continuous_ofReal.continuousOn.comp
      ((C.enode_lower_cont m s).comp continuous_snd.continuousOn (fun _ h => interior_subset h.2))
      (mapsTo_univ _ _)
  have hpair := hL.prodMk he
  have hlo := hpair.isOpen_inter_preimage hO isOpen_lt_prod
  have hhi := he.isOpen_inter_preimage hO (isOpen_Iio (a := ENNReal.ofReal (2 * C.R)))
  convert hlo.inter hhi using 1
  ext p
  change (p.2 ∈ interior C.Y ∧ p.1 ∈ C.Ω ∧
    ENNReal.ofReal (C.enode_lower m s p.2) < C.ed p.1 p.2 ∧
    C.ed p.1 p.2 < ENNReal.ofReal (2 * C.R)) ↔ _
  simp only [O, mem_inter_iff, mem_preimage, mem_prod, mem_Iio, mem_ofPred_eq]
  tauto

private theorem enode_norm_pos {y v : E n} (hy : y ∈ C.Ω) (hv : v ≠ 0) :
    0 < gNorm C.g y v := by
  unfold gNorm
  apply Real.sqrt_pos.2
  change 0 < gIn (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) y v v
  rw [BG.gIn_smul_field]
  exact mul_pos (Real.exp_pos _) (BG.qf_pos (C.gm_posDef 0 y hy) hv)

private theorem enode_fiber_connected (hn : 2 ≤ n) {y : E n} (hy : y ∈ C.Y)
    {a : ℝ} (ha : 0 ≤ a) (hab : a < 2 * C.R) :
    IsConnected {x : E n | x ∈ C.Ω ∧ ENNReal.ofReal a < C.ed x y ∧
      C.ed x y < ENNReal.ofReal (2 * C.R)} := by
  let V := Ioo a (2 * C.R) ×ˢ ({0}ᶜ : Set (E n))
  let f (u : ℝ × E n) := (u.1 / gNorm C.g y u.2) • u.2
  let F := C.ex y ∘ f
  obtain ⟨hExp, -, -, hGeod, hEd, hCov⟩ := C.normal y hy
  have hfNorm (u : ℝ × E n) (hu : u ∈ V) : gNorm C.g y (f u) = u.1 := by
    have hv := C.enode_norm_pos (C.Y_sub_Ω hy) (show u.2 ≠ 0 from hu.2)
    have hρ : 0 < u.1 := ha.trans_lt hu.1.1
    change gNorm C.g y ((u.1 / gNorm C.g y u.2) • u.2) = u.1
    rw [enode_gNorm_smul, abs_of_pos (div_pos hρ hv), div_mul_cancel₀ _ hv.ne']
  have hfBall (u : ℝ × E n) (hu : u ∈ V) :
      gIn C.g y (f u) (f u) < (2 * C.R) ^ 2 := by
    have hN := hfNorm u hu
    have hv0 : f u ≠ 0 := smul_ne_zero (div_ne_zero (ha.trans_lt hu.1.1).ne'
      (C.enode_norm_pos (C.Y_sub_Ω hy) (show u.2 ≠ 0 from hu.2)).ne') hu.2
    have hnon : 0 ≤ gIn C.g y (f u) (f u) := by
      change 0 ≤ gIn (fun z => Real.exp (-2 * (C.ε * z C.vert)) • C.gm 0 z) y (f u) (f u)
      rw [BG.gIn_smul_field]
      exact (mul_pos (Real.exp_pos _) (BG.qf_pos (C.gm_posDef 0 y (C.Y_sub_Ω hy)) hv0)).le
    have hq := (Real.sqrt_eq_iff_eq_sq hnon (ha.trans hu.1.1.le)).mp hN
    rw [hq]
    exact pow_lt_pow_left₀ hu.1.2 (ha.trans hu.1.1.le) (by norm_num)
  have hN : Continuous (gNorm C.g y) :=
    continuousOn_univ.mp (C.enode_speed_continuousOn continuousOn_const continuousOn_id
      (fun _ _ => C.Y_sub_Ω hy))
  have hf : ContinuousOn f V := by
    exact ((continuous_fst.continuousOn (s := V)).div (hN.comp continuous_snd).continuousOn
      (fun u hu => (C.enode_norm_pos (C.Y_sub_Ω hy) (show u.2 ≠ 0 from hu.2)).ne')).smul
        continuous_snd.continuousOn
  have hF : ContinuousOn F V := hExp.continuousOn.comp hf hfBall
  have hrank : 1 < Module.rank ℝ (E n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  have hV : IsConnected V := (isConnected_Ioo hab).prod
    (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).isConnected
  have him := hV.image F hF
  convert him using 1
  ext x
  constructor
  · rintro ⟨hx, hax, hxb⟩
    rw [C.enode_ed_symm x y] at hax hxb
    obtain ⟨v, hv, rfl⟩ := hCov x hxb
    have he : C.ed y (C.ex y v) = ENNReal.ofReal (gNorm C.g y v) := hEd v hv
    rw [he] at hax hxb
    have hρ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mp hax
    have hρ' := (ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos] : 0 < 2 * C.R)).mp hxb
    have hp : 0 < gNorm C.g y v := ha.trans_lt hρ
    refine ⟨(gNorm C.g y v, v), ⟨⟨hρ, hρ'⟩, ?_⟩, ?_⟩
    · intro hzero
      have hv0 : v = 0 := hzero
      simp [hv0, gNorm, gIn, gInner] at hp
    · simp [F, f, div_self hp.ne']
  · rintro ⟨u, hu, rfl⟩
    have hb := hfBall u hu
    have hdist : C.ed (F u) y = ENNReal.ofReal u.1 := by
      rw [C.enode_ed_symm]
      have he : C.ed y (F u) = ENNReal.ofReal (gNorm C.g y (f u)) := hEd (f u) hb
      rw [he, hfNorm u hu]
    refine ⟨?_, ?_, ?_⟩
    · simpa [F] using (hGeod (f u) hb).2 1 (by simp)
    · rw [hdist]
      exact (ENNReal.ofReal_lt_ofReal_iff (ha.trans_lt hu.1.1)).2 hu.1.1
    · rw [hdist]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos] : 0 < 2 * C.R)).2 hu.1.2

private theorem enode_no_min {y : E n} (hy : y ∈ C.Y) : ¬ IsLocalMin C.t y := by
  intro hm
  have hd : fderiv ℝ C.ψ y = 0 := by
    have hm' : IsLocalMin C.ψ y := by
      unfold IsLocalMin IsMinFilter at hm ⊢
      exact hm.mono fun z hz => (sub_le_sub_iff_right C.t₀).mp hz
    exact hm'.fderiv_eq_zero
  have hyc : y ∈ C.Ωc := by rw [C.Y_def] at hy; exact hy.1
  have he := C.eikonal y hyc
  simp [gInner, gradVec, d1, hd] at he

private theorem enode_base_contact (m : ℕ) {s : ℝ} (hs : 0 < s)
    (hY : IsConnected (interior C.Y)) {y : E n}
    (hy : y ∈ interior C.Y ∩ {z | C.enode_lower m s z < 2 * C.R}) :
    (connectedComponentIn (interior C.Y ∩ {z | C.enode_lower m s z < 2 * C.R}) y ∩ C.W).Nonempty := by
  let D := interior C.Y ∩ {z | C.enode_lower m s z < 2 * C.R}
  have hD : IsOpen D :=
    ((C.enode_lower_cont m s).mono interior_subset).isOpen_inter_preimage isOpen_interior isOpen_Iio
  by_cases hR : C.dstar m < 2 * C.R
  · have hD' : D = interior C.Y := by
      ext z
      exact ⟨And.left, fun hz => ⟨hz, (min_le_left _ _).trans_lt hR⟩⟩
    obtain ⟨b, ρ, hρ, hb, -⟩ := C.near_W
    have hb' := hb (Metric.mem_ball_self hρ)
    change (connectedComponentIn D y ∩ C.W).Nonempty
    rw [hD', hY.isPreconnected.connectedComponentIn hy.1]
    exact ⟨b, C.Y₀_sub_int hb'.1, hb'.2⟩
  · have hm : m ≠ 0 := by
      intro hm
      subst m
      have he : C.enode_lower 0 s y = C.dstar 0 := by
        simp [enode_lower, dstar, Collar.r, rS]
        norm_num
      exact hR (he ▸ hy.2)
    have hr (z : E n) (hz : z ∈ D) : 2 * C.r m s z / 3 < 2 * C.R :=
      (min_lt_iff.mp hz.2).resolve_left hR
    have htl : C.t y < C.t₀ / 2 := by
      by_contra! h
      have hle : (C.t₀ / 2) ^ m ≤ C.r m s y := by
        rw [BG.Collar_r_eq C hs y]
        exact pow_le_pow_left₀ (by linarith [C.t₀_pos])
          (h.trans (RadiusAux.le_wS s _ hs)) _
      have := hr y hy
      have hR' : 2 * C.R ≤ (C.t₀ / 2) ^ m / 4 := le_of_not_gt hR
      linarith [C.R_pos]
    -- A minimum on the component closure lies on the collar boundary by the eikonal.
    -- Its depth forces that boundary point into W by the outer-collar condition.
    let J := connectedComponentIn D y
    have hyJ : y ∈ J := mem_connectedComponentIn hy
    have hJ : J ⊆ D := connectedComponentIn_subset _ _
    have hJY : closure J ⊆ C.Y :=
      closure_minimal (fun z hz => interior_subset (hJ hz).1) C.Y_compact.isClosed
    obtain ⟨z, hz, hmin⟩ := (C.Y_compact.of_isClosed_subset isClosed_closure hJY).exists_isMinOn
      ⟨y, subset_closure hyJ⟩ (C.t_continuousOn.mono hJY)
    have hzle : C.t z ≤ C.t y := hmin (subset_closure hyJ)
    have hL : C.enode_lower m s z < 2 * C.R := by
      apply (lt_of_le_of_lt _ (hr y hy))
      apply (min_le_right _ _).trans
      rw [BG.Collar_r_eq C hs z, BG.Collar_r_eq C hs y]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (RadiusAux.wS_pos s _ hs).le
          ((RadiusAux.strictMono_wS s hs).monotone hzle) _) (by norm_num)) (by norm_num)
    have hzB : z ∉ interior C.Y := by
      intro hzi
      have hzD : z ∈ D := ⟨hzi, hL⟩
      have hzc : z ∈ J := by
        have hcc : (⟨z, hzD⟩ : D) ∈ closure (connectedComponent (⟨y, hy⟩ : D)) :=
          closure_subtype.mpr (by rw [← connectedComponentIn_eq_image hy]; exact hz)
        rw [isClosed_connectedComponent.closure_eq] at hcc
        change z ∈ connectedComponentIn D y
        rw [connectedComponentIn_eq_image (show y ∈ D from hy)]
        exact ⟨⟨z, hzD⟩, hcc, rfl⟩
      have hJn : J ∈ 𝓝 z := hD.connectedComponentIn.mem_nhds hzc
      exact C.enode_no_min (hJY hz)
        (Filter.mem_of_superset hJn fun w hw => hmin (subset_closure hw))
    have hzW : z ∈ C.W := by
      have hzYh : z ∉ C.Yh := fun h => hzB (C.Y₀_sub_int (C.Yh_sub h))
      exact (C.outer ⟨hJY hz, hzYh⟩).resolve_right (not_lt_of_ge (hzle.trans htl.le))
    have hfreq := mem_closure_iff_frequently.mp hz
    obtain ⟨w, hwJ, hwW⟩ := (hfreq.and_eventually (C.W_open.mem_nhds hzW)).exists
    exact ⟨w, hwJ, hwW⟩

/-- Every connected component of a positive-scale tube meets the exterior cross. -/
theorem enode_tube_component_contact (hn : 2 ≤ n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    (hY : IsConnected (interior C.Y)) {p : P n} (hp : p ∈ C.Tube m s) :
    (connectedComponentIn (C.Tube m s) p ∩ cross C.Ω C.W).Nonempty := by
  let T := C.Tube m s
  let J := connectedComponentIn T p
  let D := interior C.Y ∩ {z | C.enode_lower m s z < 2 * C.R}
  have hJ : J ⊆ T := connectedComponentIn_subset _ _
  have hpJ : p ∈ J := mem_connectedComponentIn hp
  have hT : IsOpen T := C.enode_tube_open m s
  have hJo : IsOpen J := hT.connectedComponentIn
  have hTne : ∀ z ∈ D, ∃ x, (x, z) ∈ T := by
    intro z hz
    obtain ⟨x, hx⟩ := (C.enode_fiber_connected hn (interior_subset hz.1)
      (C.enode_lower_pos m hs z).le hz.2).nonempty
    exact ⟨x, hz.1, hx.1, hx.2⟩
  have hpD : p.2 ∈ D := ⟨hp.1,
    lt_of_not_ge fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h) (hp.2.2.1.trans hp.2.2.2)⟩
  let A := Prod.snd '' J
  let B := Prod.snd '' (T ∩ Jᶜ)
  have hA : IsOpen A := isOpenMap_snd _ hJo
  have hTc : IsOpen (T ∩ Jᶜ) := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq, hqJ⟩
    refine Filter.mem_of_superset (hT.connectedComponentIn.mem_nhds (mem_connectedComponentIn hq)) ?_
    intro r hr
    refine ⟨connectedComponentIn_subset _ _ hr, ?_⟩
    intro hrJ
    apply hqJ
    rw [show J = connectedComponentIn T r from connectedComponentIn_eq hrJ,
      ← connectedComponentIn_eq hr]
    exact mem_connectedComponentIn hq
  have hB : IsOpen B := isOpenMap_snd _ hTc
  have hcover : D ⊆ A ∪ B := by
    intro z hz
    obtain ⟨x, hx⟩ := hTne z hz
    by_cases h : (x, z) ∈ J
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, ⟨hx, h⟩, rfl⟩
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z
    rintro ⟨q, hq, rfl⟩ ⟨r, hr, her⟩
    have hqt := hJ hq
    have hqD : q.2 ∈ D := ⟨hqt.1,
      lt_of_not_ge fun h => not_lt_of_ge (ENNReal.ofReal_le_ofReal h)
        (hqt.2.2.1.trans hqt.2.2.2)⟩
    let F := {x : E n | x ∈ C.Ω ∧ ENNReal.ofReal (C.enode_lower m s q.2) < C.ed x q.2 ∧
      C.ed x q.2 < ENNReal.ofReal (2 * C.R)}
    have hFc : IsConnected F := C.enode_fiber_connected hn (interior_subset hqD.1)
      (C.enode_lower_pos m hs _).le hqD.2
    have hIm := hFc.isPreconnected.image (fun x => (x, q.2))
      (continuous_id.prodMk continuous_const).continuousOn
    have hImT : (fun x => (x, q.2)) '' F ⊆ T := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hqD.1, hx.1, hx.2⟩
    have hImJ : (fun x => (x, q.2)) '' F ⊆ J := by
      rw [show J = connectedComponentIn T q from connectedComponentIn_eq hq]
      exact hIm.subset_connectedComponentIn ⟨q.1, ⟨hqt.2.1, hqt.2.2⟩, rfl⟩ hImT
    have hrF : r.1 ∈ F := by
      change r.1 ∈ C.Ω ∧ _ ∧ _
      rw [← her]
      exact ⟨hr.1.2.1, hr.1.2.2⟩
    exact hr.2 (hImJ ⟨r.1, hrF, Prod.ext rfl her.symm⟩)
  obtain ⟨z, hz, hzW⟩ := C.enode_base_contact m hs hY hpD
  have hsub : connectedComponentIn D p.2 ⊆ A :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hA hB
      hdis ((connectedComponentIn_subset _ _).trans hcover)
      ⟨p.2, mem_connectedComponentIn hpD, ⟨p, hpJ, rfl⟩⟩
  obtain ⟨q, hq, rfl⟩ := hsub hz
  have hqt := hJ hq
  refine ⟨q, hq, Or.inr ⟨hqt.2.1, hzW⟩, ?_⟩
  intro he
  have hdiag : q.1 = q.2 := he
  have hh := hqt.2.2.1
  rw [hdiag, C.enode_ed_self (C.Y_sub_Ω (interior_subset hqt.1))] at hh
  exact (not_lt_of_ge bot_le) hh

end Collar
end LocalCalderon.Thm21.Geom
