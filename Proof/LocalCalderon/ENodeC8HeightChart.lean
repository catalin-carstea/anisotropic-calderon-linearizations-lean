module

public import Proof.LocalCalderon.ENodeC8PairChart
import Proof.LocalCalderon.PropGermSeg
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology TopologicalSpace _root_.Metric Matrix
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

def heightBase (lam : E n →L[ℝ] ℝ) (r : ℝ) : Set (Transverse lam) :=
  {z | ‖z‖ < r ∧ z.1 ≠ 0}

theorem heightBase_open (lam : E n →L[ℝ] ℝ) (r : ℝ) :
    IsOpen (heightBase lam r) := (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_ne_fun continuous_fst continuous_const)

structure HeightChart (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ) where
  v : E n
  v_normal : fderiv ℝ I.ρ 0 v = 1
  b : ℝ
  b_pos : 0 < b
  e : OpenPartialHomeomorph (P n) (Transverse (fderiv ℝ I.ρ 0) × ℝ)
  source_eq : e.source =
    chartSplit (fderiv ℝ I.ρ 0) v v_normal ⁻¹' (heightBase (fderiv ℝ I.ρ 0) b ×ˢ Ioo (-b) b)
  target_eq : e.target = {p | p.1 ∈ heightBase (fderiv ℝ I.ρ 0) b ∧
    normalizedHeight I G (chartJoin _ v (p.1,-b)) < p.2 ∧
    p.2 < normalizedHeight I G (chartJoin _ v (p.1,b))}
  value_eq : ∀ p ∈ e.source, e p = ((chartSplit (fderiv ℝ I.ρ 0) v v_normal p).1, normalizedHeight I G p)
  source_UU : e.source ⊆ UU I.U
  derivative : ∀ z ∈ heightBase (fderiv ℝ I.ρ 0) b, ∀ s ∈ Icc (-b) b,
    1/2 ≤ fderiv ℝ I.ρ (chartJoin _ v (z,s)).1 v ∧
    1/2 ≤ fderiv ℝ I.ρ (chartJoin _ v (z,s)).2 v
  axis_derivative : ∀ s ∈ Icc (-b) b, 1/2 ≤ fderiv ℝ I.ρ (s • v) v

theorem heightChart_exists (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : Nonempty (HeightChart I G) := by
  let lam := fderiv ℝ I.ρ 0
  obtain ⟨v,hv⟩ := PG.exists_dir I.regular
  obtain ⟨b,hb,hB⟩ := chart_join_closed_near_zero I lam v hv
  let V := heightBase lam b
  let f := splitHomeo lam v hv
  have hMaps : MapsTo (chartJoin lam v) (V ×ˢ Icc (-b) b) offDiag := by
    intro p hp
    change (chartJoin lam v p).1 ≠ (chartJoin lam v p).2
    intro h
    have hd := chartJoin_diff lam v p.1 p.2
    rw [h,sub_self] at hd
    exact hp.1.2 hd.symm
  have hc : ContinuousOn (fun p => normalizedHeight I G (chartJoin lam v p)) (V ×ˢ Icc (-b) b) :=
    (normalizedHeight_continuousOn I hG).comp f.symm.continuous.continuousOn hMaps
  have hm (z : Transverse lam) (hz : z ∈ V) :
      StrictMonoOn (fun t => normalizedHeight I G (chartJoin lam v (z,t))) (Icc (-b) b) :=
    normalizedHeight_strict_along_join I hG lam v z hz.2 hb (fun t ht => (hB z hz.1 t ht).2.2)
  obtain ⟨e,heS,heT,he⟩ := monotone_product_chart (heightBase_open lam b) (by linarith)
    (fun p => normalizedHeight I G (chartJoin lam v p)) hc hm
  let f' := f.toOpenPartialHomeomorph.trans e
  have hSource : f'.source = chartSplit lam v hv ⁻¹' (V ×ˢ Ioo (-b) b) := by
    simp [f',heS,f,splitHomeo,V]
  have hTarget : f'.target = e.target := by
    simp [f']
  refine ⟨⟨v,hv,b,hb,f',hSource,hTarget.trans heT,?_,?_,?_,?_⟩⟩
  · intro p hp
    change e (f p) = _
    rw [he]
    have hinv : chartJoin lam v (f p) = p := f.symm_apply_apply p
    change ((f p).1, normalizedHeight I G (chartJoin lam v (f p))) = _
    rw [hinv]
    rfl
  · intro p hp
    rw [hSource] at hp
    have hp' : f p ∈ V ×ˢ Icc (-b) b := ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
    have h := hB (f p).1 hp'.1.1 (f p).2 hp'.2
    have hi : chartJoin lam v (f p) = p := f.symm_apply_apply p
    rw [hi] at h
    exact ⟨⟨h.1,h.2.1⟩,hi ▸ hMaps hp'⟩
  · intro z hz t ht
    exact (hB z hz.1 t ht).2.2
  · intro s hs
    have hd := (hB 0 (by simpa using hb) s hs).2.2.2
    simpa [chartJoin] using hd

namespace HeightChart

variable {I : Interface n} {G : Matrix (Fin n) (Fin n) ℝ}

theorem forward_height (C : HeightChart I G) {p : P n} (hp : p ∈ C.e.source) :
    (C.e p).2 = normalizedHeight I G p := by rw [C.value_eq p hp]

theorem forward_transverse (C : HeightChart I G) {p : P n} (hp : p ∈ C.e.source) :
    (C.e p).1 = (chartSplit (fderiv ℝ I.ρ 0) C.v C.v_normal p).1 := by rw [C.value_eq p hp]

theorem inverse_repr (C : HeightChart I G) {q : Transverse (fderiv ℝ I.ρ 0) × ℝ}
    (hq : q ∈ C.e.target) :
    C.e.symm q = chartJoin _ C.v (q.1, (fderiv ℝ I.ρ 0) (C.e.symm q).2) := by
  have hS := C.e.map_target hq
  have hqz := C.forward_transverse hS
  rw [C.e.right_inv hq] at hqz
  rw [hqz]
  exact ((splitHomeo _ C.v C.v_normal).symm_apply_apply _).symm

theorem inverse_time_mem (C : HeightChart I G) {q : Transverse (fderiv ℝ I.ρ 0) × ℝ}
    (hq : q ∈ C.e.target) : fderiv ℝ I.ρ 0 (C.e.symm q).2 ∈ Ioo (-C.b) C.b := by
  have hp := C.e.map_target hq
  rw [C.source_eq] at hp
  exact hp.2


/-- The height chart contains any fixed bounded band once the transverse
coordinates are small. Points of such a band lie in any prescribed small
physical neighbourhood after further shrinking the transverse coordinates. -/
theorem small_band (C : HeightChart I G) (hG : G.PosDef) {A ε : ℝ}
    (_hA : 0 < A) (hε : 0 < ε) :
    ∃ r ∈ Ioc (0 : ℝ) C.b, ∀ z ∈ heightBase (fderiv ℝ I.ρ 0) r, ∀ u ∈ Icc (-1) A,
      (z,u) ∈ C.e.target ∧ ‖C.e.symm (z,u)‖ < ε := by
  let lam := fderiv ℝ I.ρ 0
  let f := chartJoin lam C.v
  have hf : Continuous f := (splitHomeo lam C.v C.v_normal).symm.continuous
  have hf₀ : f 0 = 0 := by simp [f,chartJoin]
  have hN : ∀ᶠ p in 𝓝 (0 : Transverse lam × ℝ), f p ∈ ball 0 ε :=
    hf.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hf₀]; exact mem_ball_self hε))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hN
  let τ := min δ C.b / 2
  have hτ : 0 < τ := half_pos (lt_min hδ C.b_pos)
  have hτb : τ < C.b := (half_lt_self (lt_min hδ C.b_pos)).trans_le (min_le_right ..)
  have hτδ : τ < δ := (half_lt_self (lt_min hδ C.b_pos)).trans_le (min_le_left ..)
  have hpos : τ/2 ≤ I.ρ (τ • C.v) := by
    have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) : 1/2 ≤ fderiv ℝ I.ρ (0 + t • C.v) C.v := by
      rw [zero_add]
      exact C.axis_derivative t ⟨by linarith [C.b_pos,ht.1],ht.2.trans hτb.le⟩
    have h := PG.seg_mono (I.smooth.differentiable (by simp)) I.smooth.continuous
      (z := (0 : E n)) (w := C.v) (m := 1/2) (T := τ)
      hder
      0 ⟨le_rfl,hτ.le⟩ τ ⟨hτ.le,le_rfl⟩ hτ.le
    simp only [zero_smul,zero_add,sub_zero,I.at_zero] at h
    linarith only [h]
  have hneg : I.ρ ((-τ) • C.v) ≤ -(τ/2) := by
    have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) τ) :
        1/2 ≤ fderiv ℝ I.ρ ((-τ) • C.v + t • C.v) C.v := by
      rw [← add_smul]
      exact C.axis_derivative (-τ+t) ⟨by linarith [hτb,ht.1],by linarith [ht.2,C.b_pos]⟩
    have h := PG.seg_mono (I.smooth.differentiable (by simp)) I.smooth.continuous
      (z := (-τ) • C.v) (w := C.v) (m := 1/2) (T := τ)
      hder
      0 ⟨le_rfl,hτ.le⟩ τ ⟨hτ.le,le_rfl⟩ hτ.le
    simp only [← add_smul,neg_add_cancel,zero_smul,add_zero,sub_zero,I.at_zero] at h
    linarith only [h]
  let h := fun (z : Transverse lam) t => min (I.ρ (f (z,t)).1) (I.ρ (f (z,t)).2)
  have hC (t : ℝ) : Continuous (fun z => h z t) :=
    (((I.smooth.continuous.comp continuous_fst).min
      (I.smooth.continuous.comp continuous_snd)).comp hf).comp (continuous_id.prodMk continuous_const)
  have haxis (t : ℝ) : h 0 t = I.ρ (t • C.v) := by simp [h,f,chartJoin]
  have hNpos : ∀ᶠ z in 𝓝 (0 : Transverse lam), τ/4 < h z τ :=
    continuousAt_const.eventually_lt (hC τ).continuousAt (by rw [haxis]; linarith)
  have hNneg : ∀ᶠ z in 𝓝 (0 : Transverse lam), h z (-τ) < -(τ/4) :=
    (hC (-τ)).continuousAt.eventually_lt continuousAt_const (by rw [haxis]; linarith)
  have hNd : ∀ᶠ z : Transverse lam in 𝓝 0, max A 1 * nrm G z.1 < τ/4 := by
    have hCont : Continuous (fun z : Transverse lam => max A 1 * nrm G z.1) :=
      ((continuous_nrm G).comp continuous_fst).const_mul (max A 1)
    exact hCont.continuousAt.eventually_lt continuousAt_const (by
      simpa [nrm,qd,bf] using (show 0 < τ/4 by positivity))
  obtain ⟨r',hr',hrball⟩ := Metric.mem_nhds_iff.mp ((hNpos.and hNneg).and hNd)
  let r := min r' (min δ C.b)
  have hr : 0 < r := lt_min hr' (lt_min hδ C.b_pos)
  have hrb : r ≤ C.b := (min_le_right ..).trans (min_le_right ..)
  have hrδ : r ≤ δ := (min_le_right ..).trans (min_le_left ..)
  refine ⟨r,⟨hr,hrb⟩,fun z hz u hu => ?_⟩
  have hzB := hrball (mem_ball.mpr (by rw [dist_zero_right]; exact hz.1.trans_le (min_le_left ..)))
  have hzV : z ∈ heightBase lam C.b := ⟨hz.1.trans_le hrb,hz.2⟩
  have hd := nrm_pos hG hz.2
  have hn (t : ℝ) : normalizedHeight I G (f (z,t)) = h z t / nrm G z.1 := by
    unfold normalizedHeight h f
    rw [chartJoin_diff]
  have hlu : normalizedHeight I G (f (z,-τ)) < u := by
    rw [hn, div_lt_iff₀ hd]
    have hm₁ := mul_le_mul_of_nonneg_right (le_max_right A 1) hd.le
    have hm₂ := mul_le_mul_of_nonneg_right hu.1 hd.le
    linarith only [hzB.1.2,hzB.2,hm₁,hm₂]
  have huu : u < normalizedHeight I G (f (z,τ)) := by
    rw [hn,lt_div_iff₀ hd]
    have hm₁ := mul_le_mul_of_nonneg_right (le_max_left A 1) hd.le
    have hm₂ := mul_le_mul_of_nonneg_right hu.2 hd.le
    linarith only [hzB.1.1,hzB.2,hm₁,hm₂]
  have hmono := normalizedHeight_strict_along_join I hG lam C.v z hz.2 C.b_pos (C.derivative z hzV)
  have hmL : normalizedHeight I G (f (z,-C.b)) < normalizedHeight I G (f (z,-τ)) :=
    hmono ⟨le_rfl,by linarith [C.b_pos]⟩ ⟨by linarith,by linarith [C.b_pos]⟩ (by linarith)
  have hmR : normalizedHeight I G (f (z,τ)) < normalizedHeight I G (f (z,C.b)) :=
    hmono ⟨by linarith [C.b_pos],hτb.le⟩ ⟨by linarith [C.b_pos],le_rfl⟩ hτb
  have hT : (z,u) ∈ C.e.target := by
    rw [C.target_eq]
    exact ⟨hzV,hmL.trans hlu,huu.trans hmR⟩
  refine ⟨hT,?_⟩
  let s := lam (C.e.symm (z,u)).2
  have hs := C.inverse_time_mem hT
  have he := C.inverse_repr hT
  change C.e.symm (z,u) = f (z,s) at he
  have hHeight : normalizedHeight I G (f (z,s)) = u := by
    have h := C.forward_height (C.e.map_target hT)
    rw [C.e.right_inv hT,he] at h
    exact h.symm
  have hs₁ : -τ < s := by
    by_contra! hnot
    have hmono' := hmono.monotoneOn ⟨hs.1.le,hs.2.le⟩ ⟨by linarith,by linarith [C.b_pos]⟩ hnot
    exact (not_lt_of_ge hmono') (hlu.trans_eq hHeight.symm)
  have hs₂ : s < τ := by
    by_contra! hnot
    have hmono' := hmono.monotoneOn ⟨by linarith [C.b_pos],hτb.le⟩ ⟨hs.1.le,hs.2.le⟩ hnot
    exact (not_lt_of_ge hmono') (hHeight.trans_lt huu)
  rw [he]
  have hp : (z,s) ∈ ball (0 : Transverse lam × ℝ) δ := by
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
    exact ⟨hz.1.trans_le hrδ,(abs_lt.mpr ⟨hs₁,hs₂⟩).trans hτδ⟩
  simpa using mem_ball_iff_norm.mp (hball hp)


theorem transverse_translate (C : HeightChart I G) (p : P n) (t : ℝ)
    (hp : p ∈ C.e.source) (hq : p+t • (C.v,C.v) ∈ C.e.source) :
    (C.e (p+t • (C.v,C.v))).1 = (C.e p).1 := by
  rw [C.forward_transverse hq,C.forward_transverse hp,chartSplit_translate]

private theorem time_eq_of_translate (C : HeightChart I G) (p : P n) (t : ℝ) :
    fderiv ℝ I.ρ 0 (p+t • (C.v,C.v)).2 = fderiv ℝ I.ρ 0 p.2 + t := by
  change fderiv ℝ I.ρ 0 (p.2+t • C.v) = _
  simp [C.v_normal]

theorem height_translate_lower (C : HeightChart I G) (hG : G.PosDef) (p : P n) {t : ℝ}
    (ht : 0 ≤ t) (hp : p ∈ C.e.source) (hq : p+t • (C.v,C.v) ∈ C.e.source) :
    t / (2 * nrm G (p.1-p.2)) ≤ (C.e (p+t • (C.v,C.v))).2 - (C.e p).2 := by
  let lam := fderiv ℝ I.ρ 0
  let q := p+t • (C.v,C.v)
  let z := (chartSplit lam C.v C.v_normal p).1
  let a := lam p.2
  have hp' := hp
  have hq' := hq
  rw [C.source_eq] at hp' hq'
  have hz : z ∈ heightBase lam C.b := hp'.1
  have ha : a ∈ Icc (-C.b) C.b := Ioo_subset_Icc_self hp'.2
  have haq : a+t ∈ Icc (-C.b) C.b := by
    have he : lam q.2 = a+t := C.time_eq_of_translate p t
    have hb : lam q.2 ∈ Ioo (-C.b) C.b := hq'.2
    exact Ioo_subset_Icc_self (he ▸ hb)
  have hep : chartJoin lam C.v (z,a) = p := (splitHomeo lam C.v C.v_normal).symm_apply_apply p
  have heq : chartJoin lam C.v (z,a+t) = q := by rw [chartJoin_translate,hep]
  have h := normalizedHeight_join_lower I hG lam C.v z hz.2 C.b_pos (C.derivative z hz)
    a ha (a+t) haq (le_add_of_nonneg_right ht)
  rw [show a+t-a = t by ring,hep,heq] at h
  apply h.trans_eq
  rw [C.forward_height hp,C.forward_height hq]

theorem fibre_image_segment (C : HeightChart I G) (hG : G.PosDef) {p q : P n}
    (hp : p ∈ C.e.source) (hq : q ∈ C.e.source) (hz : (C.e p).1 = (C.e q).1)
    {t : ℝ} (ht : t ∈ Icc (C.e p).2 (C.e q).2) :
    ((C.e p).1,t) ∈ C.e.target ∧ C.e.symm ((C.e p).1,t) ∈ segment ℝ p q := by
  let lam := fderiv ℝ I.ρ 0
  let z := (C.e p).1
  have hp' := C.e.map_source hp
  have hq' := C.e.map_source hq
  rw [C.target_eq] at hp' hq'
  have hT : (z,t) ∈ C.e.target := by
    rw [C.target_eq]
    refine ⟨hp'.1,hp'.2.1.trans_le ht.1,?_⟩
    exact ht.2.trans_lt (hz ▸ hq'.2.2)
  refine ⟨hT,?_⟩
  let a := lam p.2
  let b := lam q.2
  let s := lam (C.e.symm (z,t)).2
  have hsa : s ∈ Icc (-C.b) C.b := Ioo_subset_Icc_self (C.inverse_time_mem hT)
  have ha : a ∈ Icc (-C.b) C.b := by
    have h := hp
    rw [C.source_eq] at h
    exact Ioo_subset_Icc_self h.2
  have hb : b ∈ Icc (-C.b) C.b := by
    have h := hq
    rw [C.source_eq] at h
    exact Ioo_subset_Icc_self h.2
  have hEqp : chartJoin lam C.v (z,a) = p := by
    rw [show z = (chartSplit lam C.v C.v_normal p).1 from C.forward_transverse hp]
    exact (splitHomeo lam C.v C.v_normal).symm_apply_apply p
  have hEqq : chartJoin lam C.v (z,b) = q := by
    rw [show z = (chartSplit lam C.v C.v_normal q).1 from hz.trans (C.forward_transverse hq)]
    exact (splitHomeo lam C.v C.v_normal).symm_apply_apply q
  have hEqs : C.e.symm (z,t) = chartJoin lam C.v (z,s) := C.inverse_repr hT
  have hh : normalizedHeight I G (chartJoin lam C.v (z,s)) = t := by
    rw [← hEqs, ← C.forward_height (C.e.map_target hT), C.e.right_inv hT]
  have hmono := normalizedHeight_strict_along_join I hG lam C.v z hp'.1.2 C.b_pos
    (C.derivative z hp'.1)
  have hlow : a ≤ s := by
    by_contra! hn
    have h := hmono hsa ha hn
    change normalizedHeight I G (chartJoin lam C.v (z,s)) <
      normalizedHeight I G (chartJoin lam C.v (z,a)) at h
    rw [hh,hEqp,← C.forward_height hp] at h
    exact (not_lt_of_ge ht.1) h
  have hhigh : s ≤ b := by
    by_contra! hn
    have h := hmono hb hsa hn
    change normalizedHeight I G (chartJoin lam C.v (z,b)) <
      normalizedHeight I G (chartJoin lam C.v (z,s)) at h
    rw [hh,hEqq,← C.forward_height hq] at h
    exact (not_lt_of_ge ht.2) h
  have haff : MapsTo (fun u => chartJoin lam C.v (z,u)) (Icc a b) (segment ℝ p q) := by
    intro x hx
    by_cases hab : a = b
    · have hxs : x = a := le_antisymm (hab ▸ hx.2) hx.1
      change chartJoin lam C.v (z,x) ∈ segment ℝ p q
      rw [hxs,hEqp]
      exact left_mem_segment ℝ p q
    have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (hx.1.trans hx.2) hab)
    rw [segment_eq_image']
    refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right hx.2 _)⟩,?_⟩
    have ha' : chartJoin lam C.v (z,x) = p+(x-a) • (C.v,C.v) := by
      rw [← hEqp,← chartJoin_translate]
      congr 2; ring
    have hb' : q-p = (b-a) • (C.v,C.v) := by
      rw [← hEqq,← hEqp,show b = a + (b-a) by ring,chartJoin_translate]
      simp
    change p + ((x-a)/(b-a)) • (q-p) = chartJoin lam C.v (z,x)
    rw [ha',hb',smul_smul,div_mul_cancel₀ _ hba.ne']
  rw [hEqs]
  exact haff ⟨hlow,hhigh⟩

end HeightChart
end LocalCalderon.Thm21.Geom.C8
