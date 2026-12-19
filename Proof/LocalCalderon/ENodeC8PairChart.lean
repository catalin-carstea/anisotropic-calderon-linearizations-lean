module

public import Proof.LocalCalderon.ENodeC8Chart
import Proof.LocalCalderon.PropGermChart
import Proof.LocalCalderon.PropGermSeg
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology TopologicalSpace _root_.Metric Matrix
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

abbrev Transverse (lam : E n →L[ℝ] ℝ) := E n × lam.ker

def chartSplit (lam : E n →L[ℝ] ℝ) (v : E n) (hv : lam v = 1) (p : P n) :
    Transverse lam × ℝ :=
  ((p.1-p.2, ⟨p.2 - lam p.2 • v, by simp [hv]⟩), lam p.2)

def chartJoin (lam : E n →L[ℝ] ℝ) (v : E n) (p : Transverse lam × ℝ) : P n :=
  let y := (p.1.2 : E n) + p.2 • v
  (p.1.1 + y,y)

def splitHomeo (lam : E n →L[ℝ] ℝ) (v : E n) (hv : lam v = 1) :
    P n ≃ₜ (Transverse lam × ℝ) where
  toFun := chartSplit lam v hv
  invFun := chartJoin lam v
  left_inv p := by
    ext i <;> simp [chartJoin, chartSplit, sub_add_cancel, sub_add_cancel]
  right_inv p := by
    have hl : lam (p.1.2 : E n) = 0 := p.1.2.2
    have hL : lam ((p.1.2 : E n) + p.2 • v) = p.2 := by simp [hl, hv]
    apply Prod.ext
    · apply Prod.ext
      · simp [chartJoin, chartSplit]
      · apply Subtype.ext
        simp [chartJoin, chartSplit, hL]
    · exact hL
  continuous_toFun := by
    have hT : Continuous (fun p : P n => p.2 - lam p.2 • v) :=
      continuous_snd.sub ((lam.continuous.comp continuous_snd).smul continuous_const)
    have hK : Continuous (fun p : P n => (⟨p.2 - lam p.2 • v, by simp [hv]⟩ : lam.ker)) :=
      hT.subtype_mk _
    exact ((continuous_fst.sub continuous_snd).prodMk hK).prodMk (lam.continuous.comp continuous_snd)
  continuous_invFun := by
    unfold chartJoin
    fun_prop

theorem chartJoin_diff (lam : E n →L[ℝ] ℝ) (v : E n) (z : Transverse lam) (s : ℝ) :
    (chartJoin lam v (z,s)).1 - (chartJoin lam v (z,s)).2 = z.1 := by
  simp [chartJoin]

theorem chartJoin_translate (lam : E n →L[ℝ] ℝ) (v : E n)
    (z : Transverse lam) (s t : ℝ) :
    chartJoin lam v (z,s+t) = chartJoin lam v (z,s) + t • (v,v) := by
  apply Prod.ext <;> simp [chartJoin, add_smul, add_assoc]

theorem chartSplit_translate (lam : E n →L[ℝ] ℝ) (v : E n) (hv : lam v = 1)
    (p : P n) (t : ℝ) :
    chartSplit lam v hv (p+t • (v,v)) = ((chartSplit lam v hv p).1,(chartSplit lam v hv p).2+t) := by
  have he := (splitHomeo lam v hv).apply_symm_apply ((chartSplit lam v hv p).1,(chartSplit lam v hv p).2 + t)
  have hjoin : chartJoin lam v (chartSplit lam v hv p) = p := (splitHomeo lam v hv).symm_apply_apply p
  change chartSplit lam v hv (chartJoin lam v ((chartSplit lam v hv p).1,(chartSplit lam v hv p).2+t)) = _ at he
  rwa [chartJoin_translate, hjoin] at he

def normalizedHeight (I : Interface n) (G : Matrix (Fin n) (Fin n) ℝ) (p : P n) : ℝ :=
  min (I.ρ p.1) (I.ρ p.2) / nrm G (p.1-p.2)

theorem normalizedHeight_continuousOn (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) : ContinuousOn (normalizedHeight I G) offDiag := by
  apply ContinuousOn.div
  · exact ((I.smooth.continuous.comp continuous_fst).min
      (I.smooth.continuous.comp continuous_snd)).continuousOn
  · exact ((continuous_nrm G).comp (continuous_fst.sub continuous_snd)).continuousOn
  · intro p hp
    exact (nrm_pos hG (sub_ne_zero.mpr hp)).ne'


theorem chart_join_closed_near_zero (I : Interface n) (lam : E n →L[ℝ] ℝ)
    (v : E n) (hv : fderiv ℝ I.ρ 0 v = 1) :
    ∃ b > 0, ∀ z : Transverse lam, ‖z‖ < b → ∀ t ∈ Icc (-b) b,
      (chartJoin lam v (z,t)).1 ∈ I.U ∧ (chartJoin lam v (z,t)).2 ∈ I.U ∧
      1/2 ≤ fderiv ℝ I.ρ (chartJoin lam v (z,t)).1 v ∧
      1/2 ≤ fderiv ℝ I.ρ (chartJoin lam v (z,t)).2 v := by
  have h₀ : ∀ᶠ x : E n in 𝓝 0, 1/2 < fderiv ℝ I.ρ x v :=
    continuousAt_const.eventually_lt
      (((I.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt)
      (by rw [hv]; norm_num)
  have h₁ := h₀.and (I.U.isOpen.mem_nhds I.zero_mem)
  have hj : Continuous (chartJoin lam v) := by unfold chartJoin; fun_prop
  have hj₀ : chartJoin lam v 0 = 0 := by simp [chartJoin]
  have hp₁ : Tendsto (fun p : Transverse lam × ℝ => (chartJoin lam v p).1) (𝓝 0) (𝓝 0) := by
    have ht := (continuous_fst.comp hj).tendsto (0 : Transverse lam × ℝ)
    simpa [hj₀, Function.comp_def] using ht
  have hp₂ : Tendsto (fun p : Transverse lam × ℝ => (chartJoin lam v p).2) (𝓝 0) (𝓝 0) := by
    have ht := (continuous_snd.comp hj).tendsto (0 : Transverse lam × ℝ)
    simpa [hj₀, Function.comp_def] using ht
  obtain ⟨R,hR,hbig⟩ := Metric.mem_nhds_iff.mp ((hp₁.eventually h₁).and (hp₂.eventually h₁))
  refine ⟨R/2,half_pos hR,fun z hz t ht => ?_⟩
  have hb : (z,t) ∈ ball (0 : Transverse lam × ℝ) R := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    exact ⟨hz.trans (half_lt_self hR), (abs_le.mpr ht).trans_lt (half_lt_self hR)⟩
  obtain ⟨⟨h₁',h₁U⟩,h₂',h₂U⟩ := hbig hb
  exact ⟨h₁U,h₂U,h₁'.le,h₂'.le⟩

theorem normalizedHeight_join_lower (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (lam : E n →L[ℝ] ℝ) (v : E n) (z : Transverse lam) (hz : z.1 ≠ 0)
    {b : ℝ} (_hb : 0 < b)
    (hder : ∀ t ∈ Icc (-b) b, 1/2 ≤ fderiv ℝ I.ρ (chartJoin lam v (z,t)).1 v ∧
      1/2 ≤ fderiv ℝ I.ρ (chartJoin lam v (z,t)).2 v) :
    ∀ s ∈ Icc (-b) b, ∀ t ∈ Icc (-b) b, s ≤ t →
      (t - s) / (2 * nrm G z.1) ≤
        normalizedHeight I G (chartJoin lam v (z,t)) -
          normalizedHeight I G (chartJoin lam v (z,s)) := by
  have hR : ∀ u ∈ Icc (0 : ℝ) (2*b), -b + u ∈ Icc (-b) b := by
    intro u hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have he (u : ℝ) : chartJoin lam v (z,-b+u) = chartJoin lam v (z,-b) + u • (v,v) :=
    chartJoin_translate lam v z (-b) u
  have ha (u : ℝ) :
      (chartJoin lam v (z,-b)).1 + u • v = (chartJoin lam v (z,-b+u)).1 := by rw [he]; rfl
  have hb' (u : ℝ) :
      (chartJoin lam v (z,-b)).2 + u • v = (chartJoin lam v (z,-b+u)).2 := by rw [he]; rfl
  intro s hs t ht hst
  have hs' : s+b ∈ Icc (0 : ℝ) (2*b) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht' : t+b ∈ Icc (0 : ℝ) (2*b) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have har (j : ℝ) : -b + (j + b) = j := by ring
  have hleft := PG.seg_mono (I.smooth.differentiable (by simp)) I.smooth.continuous
    (z := (chartJoin lam v (z,-b)).1) (w := v) (m := 1/2) (T := 2*b)
    (fun u hu => by rw [ha]; exact (hder _ (hR u hu)).1)
    (s+b) hs' (t+b) ht' (add_le_add_left hst b)
  have hright := PG.seg_mono (I.smooth.differentiable (by simp)) I.smooth.continuous
    (z := (chartJoin lam v (z,-b)).2) (w := v) (m := 1/2) (T := 2*b)
    (fun u hu => by rw [hb']; exact (hder _ (hR u hu)).2)
    (s+b) hs' (t+b) ht' (add_le_add_left hst b)
  rw [ha,ha,har,har] at hleft
  rw [hb',hb',har,har] at hright
  let d := nrm G z.1
  have hd := nrm_pos hG hz
  have hmin : min (I.ρ (chartJoin lam v (z,s)).1) (I.ρ (chartJoin lam v (z,s)).2) +
      (t-s)/2 ≤ min (I.ρ (chartJoin lam v (z,t)).1) (I.ρ (chartJoin lam v (z,t)).2) := by
    rw [← min_add_add_right]
    exact min_le_min (by linarith only [hleft]) (by linarith only [hright])
  simp only [normalizedHeight, chartJoin_diff, ← sub_div]
  change (t-s)/(2*d) ≤ _ / d
  rw [show (t-s)/(2*d) = ((t-s)/2)/d by ring]
  exact div_le_div_of_nonneg_right (by linarith only [hmin]) hd.le

theorem normalizedHeight_strict_along_join (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (lam : E n →L[ℝ] ℝ) (v : E n) (z : Transverse lam) (hz : z.1 ≠ 0)
    {b : ℝ} (hb : 0 < b)
    (hder : ∀ t ∈ Icc (-b) b, 1/2 ≤ fderiv ℝ I.ρ (chartJoin lam v (z,t)).1 v ∧
      1/2 ≤ fderiv ℝ I.ρ (chartJoin lam v (z,t)).2 v) :
    StrictMonoOn (fun s => normalizedHeight I G (chartJoin lam v (z,s))) (Icc (-b) b) := by
  intro s hs t ht hst
  have hd := nrm_pos hG hz
  have h := normalizedHeight_join_lower I hG lam v z hz hb hder s hs t ht hst.le
  linarith only [h, div_pos (sub_pos.mpr hst) (mul_pos (by norm_num : (0 : ℝ) < 2) hd)]

/-- The product chart of normalized height with fixed transverse coordinates. -/
theorem normalizedHeight_chart (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) :
    ∃ v : E n, fderiv ℝ I.ρ 0 v = 1 ∧ ∃ b > 0,
      ∃ e : OpenPartialHomeomorph
        (Transverse (fderiv ℝ I.ρ 0) × ℝ) (Transverse (fderiv ℝ I.ρ 0) × ℝ),
      let V : Set (Transverse (fderiv ℝ I.ρ 0)) := {z | ‖z‖ < b ∧ z.1 ≠ 0}
      e.source = V ×ˢ Ioo (-b) b ∧
      e.target = {p | p.1 ∈ V ∧
        normalizedHeight I G (chartJoin _ v (p.1,-b)) < p.2 ∧
        p.2 < normalizedHeight I G (chartJoin _ v (p.1,b))} ∧
      ⇑e = (fun p => (p.1, normalizedHeight I G (chartJoin _ v p))) ∧
      ∀ p ∈ e.source, chartJoin _ v p ∈ UU I.U := by
  obtain ⟨v,hv⟩ := PG.exists_dir I.regular
  let lam := fderiv ℝ I.ρ 0
  obtain ⟨b,hb,hB⟩ := chart_join_closed_near_zero I lam v hv
  let V : Set (Transverse lam) := {z | ‖z‖ < b ∧ z.1 ≠ 0}
  have hV : IsOpen V := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_ne_fun continuous_fst continuous_const)
  have hJoin : Continuous (chartJoin lam v) := (splitHomeo lam v hv).symm.continuous
  have hMaps : MapsTo (chartJoin lam v) (V ×ˢ Icc (-b) b) offDiag := by
    intro p hp
    change (chartJoin lam v p).1 ≠ (chartJoin lam v p).2
    intro h
    have hd := chartJoin_diff lam v p.1 p.2
    rw [h,sub_self] at hd
    exact hp.1.2 hd.symm
  have hc : ContinuousOn (fun p => normalizedHeight I G (chartJoin lam v p)) (V ×ˢ Icc (-b) b) :=
    (normalizedHeight_continuousOn I hG).comp hJoin.continuousOn hMaps
  have hm (z : Transverse lam) (hz : z ∈ V) :
      StrictMonoOn (fun t => normalizedHeight I G (chartJoin lam v (z,t))) (Icc (-b) b) :=
    normalizedHeight_strict_along_join I hG lam v z hz.2 hb
      (fun t ht => (hB z hz.1 t ht).2.2)
  obtain ⟨e,heS,heT,he⟩ := monotone_product_chart hV (by linarith)
    (fun p => normalizedHeight I G (chartJoin lam v p)) hc hm
  refine ⟨v,hv,b,hb,e,heS,heT,he,?_⟩
  intro p hp
  rw [heS] at hp
  have h := hB p.1 hp.1.1 p.2 (Ioo_subset_Icc_self hp.2)
  exact ⟨⟨h.1,h.2.1⟩,hMaps ⟨hp.1,Ioo_subset_Icc_self hp.2⟩⟩

end LocalCalderon.Thm21.Geom.C8
