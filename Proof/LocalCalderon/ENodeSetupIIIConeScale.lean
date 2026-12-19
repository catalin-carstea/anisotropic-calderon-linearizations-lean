module

public import Proof.LocalCalderon.ENodeDefs
import Proof.LocalCalderon.ENodeC8Cone
import Proof.LocalCalderon.CollarD4Local
import Proof.LocalCalderon.CollarD4Euclid
import Proof.LocalCalderon.CollarBridge2
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Thm21.Geom
open Set Metric MeasureTheory TopologicalSpace
open scoped Topology ENNReal

variable {n : ℕ}

private theorem cedist_congr_on {g g' : MetricField n} {U : Set (E n)}
    (h : EqOn g g' U) (x y : E n) :
    cedist g U x y = cedist g' U x y := by
  unfold cedist
  congr 1
  funext γ
  apply iInf_congr
  intro hγ
  congr 1
  unfold curveLen
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  simp only [gNorm, gIn, gInner, h (hγ.2.2.2 t ht)]

/-- Distance in the linearly rescaled chart after mapping the points back to
the root coordinates. -/
theorem cedist_of_dilation {g gd : MetricField n} {U : Set (E n)} {r : ℝ}
    (hr : 0 < r) (hg : ∀ x ∈ U, gd x = g (r • x)) (x y : E n) :
    cedist g ((fun z : E n => r • z) '' U) (r • x) (r • y) =
      ENNReal.ofReal r * cedist gd U x y := by
  let V := (fun z : E n => r • z) '' U
  have heq : {ξ : E n | 0 + (r⁻¹)⁻¹ • ξ ∈ V} = U := by
    ext p
    simp only [mem_ofPred_eq, inv_inv, zero_add, V, mem_image]
    constructor
    · rintro ⟨z, hz, he⟩
      have h : z = p := (smul_right_injective _ hr.ne') he
      rwa [h] at hz
    · intro hp
      exact ⟨p, hp, rfl⟩
  have h := D4Local.scaled_cedist g (0 : E n) (a := 1) (b := r⁻¹) one_pos (inv_pos.mpr hr)
    V (r • x) (r • y)
  rw [heq] at h
  have hmetric : EqOn (D4Local.scaledMetric g (0 : E n) 1 r⁻¹) gd U :=
    fun z hz => by simpa [D4Local.scaledMetric] using (hg z hz).symm
  rw [cedist_congr_on hmetric] at h
  simp only [sub_zero, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, one_mul] at h
  change cedist g V (r • x) (r • y) = _
  rw [h, ← mul_assoc, ENNReal.ofReal_inv_of_pos hr, ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top, one_mul]

private theorem frontier_dilation_maps {I : Interface n} {C : Collar n} {r : ℝ} (_hr : 0 < r)
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W})
    {z : E n} (hz : z ∈ frontier C.W ∩ (C.Ω : Set (E n))) : r • z ∈ frontier I.W := by
  let F : E n → E n := fun x => r • x
  have hF : Continuous F := continuous_const_smul r
  have hW' : C.W ⊆ F ⁻¹' I.W := fun x hx => (show x ∈ {x | x ∈ C.Ω ∧ r • x ∈ I.W} from hW ▸ hx).2
  have hc : F z ∈ closure I.W := closure_minimal (hW'.trans (preimage_mono subset_closure))
    (isClosed_closure.preimage hF) hz.1.1
  have hn : F z ∉ I.W := by
    intro h
    have hzW : z ∈ C.W := hW.symm ▸ ⟨hz.2, h⟩
    exact hz.1.2 (C.W_open.interior_eq.symm ▸ hzW)
  exact ⟨hc, fun h => hn (interior_subset h)⟩

/-- At nonexterior centers the root signed distance cannot exceed the collar
signed distance transported to the root chart. -/
theorem Collar.sdist_dilation_le (C : Collar n) (I : Interface n)
    {g : MetricField n} {r : ℝ} (hr : 0 < r)
    (hmap : ∀ x ∈ C.Ω, r • x ∈ I.U)
    (hgm : ∀ x ∈ C.Ω, C.gm 0 x = g (r • x))
    (hW : C.W = {x | x ∈ C.Ω ∧ r • x ∈ I.W})
    {y : E n} (hy : y ∈ C.Ω) (hyW : y ∉ C.W)
    (hfin : (⨅ z ∈ frontier C.W ∩ (C.Ω : Set (E n)), cedist (C.gm 0) C.Ω y z) < ⊤) :
    sdist g I.U I.W (r • y) ≤ r * C.psi0 y := by
  let D := ⨅ z ∈ frontier I.W ∩ (I.U : Set (E n)), cedist g I.U (r • y) z
  let d := ⨅ z ∈ frontier C.W ∩ (C.Ω : Set (E n)), cedist (C.gm 0) C.Ω y z
  have hV : ((fun z : E n => r • z) '' (C.Ω : Set (E n))) ⊆ I.U :=
    image_subset_iff.mpr hmap
  have hlo : D ≤ ENNReal.ofReal r * d := by
    rw [show d = _ from rfl, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun z => ?_
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun hz => ?_
    calc D ≤ cedist g I.U (r • y) (r • z) :=
          iInf₂_le (r • z) ⟨frontier_dilation_maps hr hW hz, hmap z hz.2⟩
      _ ≤ cedist g ((fun z : E n => r • z) '' (C.Ω : Set (E n))) (r • y) (r • z) :=
        BG.cedist_mono g hV _ _
      _ = _ := cedist_of_dilation hr hgm y z
  have hbound := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) hlo
  have hyW' : r • y ∉ I.W := fun h => hyW (hW.symm ▸ ⟨hy, h⟩)
  unfold Collar.psi0 sdist
  rw [ite_eq_right hyW', ite_eq_right hyW, one_mul, one_mul]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le] at hbound

/-- The preparation angle can be chosen before dilation. On the concrete convex
dilated chart, all collar-cone pairs map to the chosen root cone once the image
of the chart is small enough. -/
theorem caseIII_cone_atScale_uniform (I : Interface n) {g : MetricField n}
    (hg : SmoothElliptic I.U g) (A : ℝ) (hA : 0 < A) :
    ∃ ρ > 0, ∃ A' > 1, ∀ (S : Setting n) {r : ℝ}, 0 < r →
      (∀ x ∈ S.C.Ω, r • x ∈ ball (0 : E n) (ρ / 4)) →
      (∀ x ∈ S.C.Ω, S.C.gm 0 x = g (r • x)) →
      S.C.W = {x | x ∈ S.C.Ω ∧ r • x ∈ I.W} →
      Convex ℝ (S.C.Ω : Set (E n)) →
      ∀ UA : Set (E n), (∀ x ∈ S.C.Ω, r • x ∈ UA) →
        S.cone A ⊆ (fun p : P n => (r • p.1, r • p.2)) ⁻¹' coneSet I.U I.W g UA A' := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.mp I.U.isOpen 0 I.zero_mem
  let Q := closedBall (0 : E n) (ρ / 2)
  have hQU : Q ⊆ I.U := (closedBall_subset_ball (half_lt_self hρ)).trans hρU
  obtain ⟨ell, hell, hLow⟩ := C8.ell_lower hg (isCompact_closedBall _ _) hQU
  obtain ⟨B, hB, hHigh⟩ := C8.ell_upper hg (isCompact_closedBall _ _) hQU
  let A' := A * Real.sqrt B / Real.sqrt ell + 2
  have hA' : 1 < A' := by
    dsimp [A']
    linarith [div_nonneg (mul_nonneg hA.le (Real.sqrt_nonneg B)) (Real.sqrt_nonneg ell)]
  refine ⟨ρ / 2, half_pos hρ, A', hA', ?_⟩
  intro S r hr hnear hgm hW hconv UA hUA
  let C := S.C
  have hnearQ (x) (hx : x ∈ C.Ω) : r • x ∈ Q :=
    ball_subset_closedBall ((ball_subset_ball (by linarith)) (hnear x hx))
  have hmap (x) (hx : x ∈ C.Ω) := hQU (hnearQ x hx)
  have hV : ((fun x : E n => r • x) '' (C.Ω : Set (E n))) ⊆ I.U := image_subset_iff.mpr hmap
  have hUpper (x y) (hx : x ∈ C.Ω) (hy : y ∈ C.Ω) :
      cedist (C.gm 0) C.Ω x y ≤ ENNReal.ofReal (Real.sqrt B * ‖x-y‖) := by
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y-x) ∈ C.Ω := by
      intro t ht
      have he := hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
      rw [show x + t • (y-x) = (1-t) • x + t • y by
        rw [smul_sub, sub_smul, one_smul]
        abel]
      exact he
    have hd := D4Local.cedist_segment_le (C.gm 0) hB
      (fun i k => (C.gm_smooth 0 i k).continuousOn)
      (fun z hz v => by
        change gInner (S.C.gm 0) z v.ofLp v.ofLp ≤ _
        unfold gInner
        rw [hgm z hz]
        exact hHigh _ (hnearQ z hz) v) hseg
    simpa only [norm_sub_rev] using hd
  have hDistU (x y) (hx : x ∈ C.Ω) (hy : y ∈ C.Ω) :
      cedist g I.U (r • x) (r • y) < ⊤ :=
    ((BG.cedist_mono g hV _ _).trans_eq (cedist_of_dilation hr hgm x y)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hUpper x y hx hy).trans_lt ENNReal.ofReal_lt_top))
  have hLower (x y) (hx : x ∈ C.Ω) (hy : y ∈ C.Ω) :
      ENNReal.ofReal (Real.sqrt ell * ‖r • x - r • y‖) ≤ cedist g I.U (r • x) (r • y) := by
    refine le_iInf fun γ => le_iInf fun hγ => ?_
    have hx₀ := mem_ball_zero_iff.mp (hnear x hx)
    have hy₀ := mem_ball_zero_iff.mp (hnear y hy)
    have hmin : min (ρ / 2 - ‖r • x‖) ‖r • y - r • x‖ = ‖r • y - r • x‖ := by
      apply min_eq_right
      linarith [norm_sub_le (r • y) (r • x)]
    have h := C8.curveLen_lower (fun i k => (hg.1 i k).continuousOn) hell hQU hLow
      hγ.1 hγ.2.2.2 (by rw [hγ.2.1]; linarith)
    rw [hγ.2.1, hγ.2.2.1, hmin, norm_sub_rev] at h
    exact ENNReal.ofReal_le_ofReal h
  have hzero : (0 : E n) ∈ C.Ω := by
    have h := C.zero_mem
    rw [C.Yh_def] at h
    exact C.Ωc_sub h.1
  have hzW : (0 : E n) ∈ frontier C.W := by
    let e : E n ≃ₜ E n := Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit
    have h0cl : (0 : E n) ∈ e ⁻¹' closure I.W := by
      change r • (0 : E n) ∈ closure I.W
      rw [smul_zero]
      exact (C8.zero_mem_frontier_W I).1
    rw [e.preimage_closure] at h0cl
    have hcl := C.Ω.isOpen.inter_closure (show (0 : E n) ∈ (C.Ω : Set (E n)) ∩
      closure (e ⁻¹' I.W) from ⟨hzero, h0cl⟩)
    have hi : (C.Ω : Set (E n)) ∩ e ⁻¹' I.W = C.W := hW.symm
    rw [hi] at hcl
    refine ⟨hcl, fun h => ?_⟩
    have hz : (0 : E n) ∈ C.W := interior_subset h
    have hh : r • (0 : E n) ∈ I.W := (show (0 : E n) ∈ {x | x ∈ C.Ω ∧ r • x ∈ I.W} from hW ▸ hz).2
    rw [smul_zero] at hh
    exact (C8.zero_mem_frontier_W I).2 ((C8.W_isOpen I).interior_eq.symm ▸ hh)
  intro p hp
  have hx := hp.1
  have hy := hp.2.1
  have hsep : r • p.1 ≠ r • p.2 := (smul_right_injective _ hr.ne').ne hp.2.2.1
  have hD := (ENNReal.ofReal_le_iff_le_toReal (hDistU p.1 p.2 hx hy).ne).mp (hLower _ _ hx hy)
  have hDpos : 0 < cdist g I.U (r • p.1) (r • p.2) :=
    (mul_pos (Real.sqrt_pos.mpr hell) (norm_pos_iff.mpr (sub_ne_zero.mpr hsep))).trans_le hD
  refine ⟨hUA _ hx, hUA _ hy, hsep, ?_⟩
  by_cases hyW : p.2 ∈ C.W
  · have hyW' : r • p.2 ∈ I.W := (show p.2 ∈ {x | x ∈ C.Ω ∧ r • x ∈ I.W} from hW ▸ hyW).2
    have hz : sdist g I.U I.W (r • p.2) ≤ 0 := by
      unfold sdist
      rw [ite_eq_left hyW', neg_one_mul]
      exact neg_nonpos.mpr ENNReal.toReal_nonneg
    exact hz.trans_lt (mul_pos (zero_lt_one.trans hA') hDpos)
  · have hfin : (⨅ z ∈ frontier C.W ∩ (C.Ω : Set (E n)), cedist (C.gm 0) C.Ω p.2 z) < ⊤ :=
      (iInf₂_le 0 ⟨hzW, hzero⟩).trans_lt ((hUpper _ _ hy hzero).trans_lt ENNReal.ofReal_lt_top)
    have hdepth := C.sdist_dilation_le I hr hmap hgm hW hy hyW hfin
    have hL : cdist (C.gm 0) C.Ω p.1 p.2 ≤ Real.sqrt B * ‖p.1-p.2‖ := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUpper _ _ hx hy)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hL' : r * cdist (C.gm 0) C.Ω p.1 p.2 ≤
        Real.sqrt B / Real.sqrt ell * cdist g I.U (r • p.1) (r • p.2) := by
      rw [show r • p.1 - r • p.2 = r • (p.1-p.2) by exact (smul_sub r _ _).symm,
        norm_smul, Real.norm_of_nonneg hr.le] at hD
      have h' : r * ‖p.1-p.2‖ ≤ cdist g I.U (r • p.1) (r • p.2) / Real.sqrt ell :=
        (le_div_iff₀ (Real.sqrt_pos.mpr hell)).mpr (by
          rw [mul_comm]
          exact hD)
      calc
        _ ≤ r * (Real.sqrt B * ‖p.1-p.2‖) := mul_le_mul_of_nonneg_left hL hr.le
        _ = Real.sqrt B * (r * ‖p.1-p.2‖) := by ring
        _ ≤ Real.sqrt B * (cdist g I.U (r • p.1) (r • p.2) / Real.sqrt ell) :=
          mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ r * C.psi0 p.2 := hdepth
      _ < r * (A * cdist (C.gm 0) C.Ω p.1 p.2) := mul_lt_mul_of_pos_left hp.2.2.2.2 hr
      _ = A * (r * cdist (C.gm 0) C.Ω p.1 p.2) := by ring
      _ ≤ A * (Real.sqrt B / Real.sqrt ell * cdist g I.U (r • p.1) (r • p.2)) :=
        mul_le_mul_of_nonneg_left hL' hA.le
      _ ≤ _ := by
        dsimp [A']
        rw [add_mul]
        rw [show A * Real.sqrt B / Real.sqrt ell * cdist g I.U (r • p.1) (r • p.2) =
          A * (Real.sqrt B / Real.sqrt ell * cdist g I.U (r • p.1) (r • p.2)) by ring]
        exact le_add_of_nonneg_right (mul_nonneg (by norm_num) hDpos.le)

end LocalCalderon.Thm21.Geom
