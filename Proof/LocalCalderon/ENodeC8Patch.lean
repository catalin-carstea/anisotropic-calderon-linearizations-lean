module

public import Proof.LocalCalderon.ENodeC8PositiveCross
public import Proof.LocalCalderon.ENodeC8HeightChart
public import Proof.LocalCalderon.ENodeC8ChartGlue
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace MeasureTheory
open LocalCalderon LocalCalderon.Thm21 MT Src
variable {n : ℕ}

/-- A physical crossing ball supplies a whole chart box. Its lower part has
agreement with the prescribed solution by the anchor and product UCP. -/
theorem PositiveCross.chart_patch {I : Interface n} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (C : HeightChart I G) {L₁ L₂ : Op n} (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {src : P n → ℂ} {D : Set (P n)} {F : P n → ℂ} (hF : WeakSrc L₁ L₂ src D F)
    {p : P n} {c η : ℝ} (hη : 0 < η)
    (W : PositiveCross I G L₁ L₂ src C.v η D F p)
    (hNsource : ball p W.radius ⊆ C.e.source)
    (hc : normalizedHeight I G p = c)
    (hDcompare : ∀ q ∈ ball p W.radius, q ∈ D ↔ normalizedHeight I G q < c) :
    let z := (C.e p).1
    let b := c + η / (8 * (‖((C.v,C.v) : P n)‖ + 1))
    ∃ R > 0, ∃ l < c, ball z R ×ˢ Icc l b ⊆ C.e.target ∧
      chartBox C.e (ball z R) l b ⊆ ball p W.radius ∧
      chartBox C.e (ball z R) l c ⊆ D ∧
      WeakSrc L₁ L₂ src (chartBox C.e (ball z R) l b) W.H ∧
      W.H =ᵐ[volume.restrict (chartBox C.e (ball z R) l b ∩ D)] F := by
  dsimp only
  let v : P n := (C.v,C.v)
  let d := nrm G (p.1-p.2)
  let z := (C.e p).1
  let b := c + η / (8 * (‖v‖+1))
  have hAnchorN : p - W.time • v ∈ ball p W.radius := (W.seed_sub W.seed_mem).1
  have hr : 0 < W.radius := (dist_nonneg : 0 ≤ dist (p - W.time • v) p).trans_lt (mem_ball.mp hAnchorN)
  have hpN : p ∈ ball p W.radius := mem_ball_self hr
  have hpS := hNsource hpN
  have hpne : p.1 ≠ p.2 := (W.subset_UU hpN).2
  have hd : 0 < d := nrm_pos hG (sub_ne_zero.mpr hpne)
  have hcb : c < b := by dsimp [b]; exact lt_add_of_pos_right _ (by positivity)
  let τ := η*d / (2*(‖v‖+1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let pU := p + τ • v
  have hpU : pU ∈ ball p W.radius := by
    rw [mem_ball,dist_eq_norm,show pU - p = τ • v by simp [pU],
      norm_smul,Real.norm_eq_abs,abs_of_pos hτ]
    have he : τ * (2 * (‖v‖+1)) = η*d := by dsimp [τ]; field_simp
    exact (show τ * ‖v‖ < η*d by nlinarith only [he,hτ,mul_nonneg hτ.le (norm_nonneg v)]).trans W.width
  have hpUS := hNsource hpU
  have hupper : b < (C.e pU).2 := by
    have hh := C.height_translate_lower hG p hτ.le hpS hpUS
    rw [C.forward_height hpS,hc] at hh
    have he : τ / (2*d) = 2*(b-c) := by dsimp [τ,b]; field_simp; ring
    rw [he] at hh
    linarith only [hh,hcb]
  obtain ⟨ε,hε,hεN⟩ := Metric.isOpen_iff.mp isOpen_ball _ hAnchorN
  let τ' := ε / (2*(‖v‖+1))
  have hτ' : 0 < τ' := by dsimp [τ']; positivity
  let pL := p - (W.time + τ') • v
  let pM := p - W.time • v
  have hpL : pL ∈ ball p W.radius := by
    apply hεN
    rw [mem_ball,dist_eq_norm,
      show pL - pM = -(τ' • v) by dsimp [pL,pM]; rw [add_smul]; abel,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hτ']
    have he : τ' * (2*(‖v‖+1)) = ε := by dsimp [τ']; field_simp
    nlinarith only [he,hτ',mul_nonneg hτ'.le (norm_nonneg v)]
  have hpLS := hNsource hpL
  have hpMS : pM ∈ C.e.source := hNsource hAnchorN
  have hML : pL + τ' • v = pM := by dsimp [pL,pM]; rw [add_smul]; abel
  have hML' : pL.1-pL.2 = p.1-p.2 := by
    change (p.1 - (W.time+τ') • C.v) - (p.2 - (W.time+τ') • C.v) = _
    abel
  let l := (C.e pL).2
  have hlow : l < (C.e pM).2 := by
    have hh := C.height_translate_lower hG pL hτ'.le hpLS (hML ▸ hpMS)
    rw [hML,hML'] at hh
    have hh' : 0 < τ' / (2 * d) := div_pos hτ' (by positivity)
    linarith only [hh,hh']
  have hmD := (W.seed_sub W.seed_mem).2
  have hMid : (C.e pM).2 < c := by
    rw [C.forward_height hpMS]
    exact (hDcompare _ hAnchorN).1 hmD
  have hzL : (C.e pL).1 = z := by
    have he : p + (-(W.time + τ')) • ((C.v,C.v) : P n) = pL := by
      change p + (-(W.time + τ')) • v = p - (W.time+τ') • v
      rw [neg_smul,sub_eq_add_neg]
    have hh := C.transverse_translate p _ hpS (he.symm ▸ hpLS)
    rwa [he] at hh
  have hzM : (C.e pM).1 = z := by
    have he : p + (-W.time) • ((C.v,C.v) : P n) = pM := by
      change p + (-W.time) • v = p - W.time • v
      rw [neg_smul,sub_eq_add_neg]
    have hh := C.transverse_translate p _ hpS (he.symm ▸ hpMS)
    rwa [he] at hh
  have hzU : (C.e pU).1 = z := C.transverse_translate p τ hpS hpUS
  have hFibre (u : ℝ) (hu : u ∈ Icc l b) :
      (z,u) ∈ C.e.target ∧ C.e.symm (z,u) ∈ ball p W.radius := by
    have h := C.fibre_image_segment hG hpLS hpUS (hzL.trans hzU.symm) (t := u)
      ⟨hu.1,hu.2.trans hupper.le⟩
    rw [hzL] at h
    exact ⟨h.1, (convex_ball p W.radius).segment_subset hpL hpU h.2⟩
  obtain ⟨R,hR,hT,hBox⟩ := chartBox_of_compact_fibre C.e isOpen_ball hFibre
  let O := chartBox C.e (ball z R) l b
  let O₀ := chartBox C.e (ball z R) l c
  have hO₀O : O₀ ⊆ O := fun q hq => ⟨hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.trans hcb⟩
  have hMidO₀ : pM ∈ O₀ := ⟨hpMS,by rw [hzM]; exact mem_ball_self hR,hlow,hMid⟩
  have hO₀D : O₀ ⊆ D := by
    intro q hq
    apply (hDcompare _ (hBox (hO₀O hq))).2
    rw [← C.forward_height hq.1]
    exact hq.2.2.2
  have hO₀eq : O ∩ D ⊆ O₀ := by
    intro q hq
    have hlt := (hDcompare _ (hBox hq.1)).1 hq.2
    rw [← C.forward_height hq.1.1] at hlt
    exact ⟨hq.1.1,hq.1.2.1,hq.1.2.2.1,hlt⟩
  have hO₀o : IsOpen O₀ := chartBox_open C.e isOpen_ball l c
  have hO₀c : IsConnected O₀ := chartBox_connected C.e
    (fun q hq => hT ⟨hq.1,hq.2.1.le,hq.2.2.le.trans hcb.le⟩)
    ((convex_ball z R).isConnected ⟨z,mem_ball_self hR⟩) (hlow.trans hMid)
  have hAgr := weakSrc_unique h₁ h₂ hO₀o hO₀c (hO₀O.trans (hBox.trans W.subset_UU))
    (weakSrc_mono W.solves (hO₀O.trans hBox)) (weakSrc_mono hF hO₀D) (hO₀o.inter W.seed_open)
    (show (O₀ ∩ W.seed).Nonempty from ⟨pM,hMidO₀,W.seed_mem⟩)
    inter_subset_left (ae_restrict_of_ae_restrict_of_subset inter_subset_right W.agree)
  exact ⟨R,hR,l,hlow.trans hMid,hT,hBox,hO₀D,weakSrc_mono W.solves hBox,
    ae_restrict_of_ae_restrict_of_subset hO₀eq hAgr⟩

end LocalCalderon.Thm21.Geom.C8
