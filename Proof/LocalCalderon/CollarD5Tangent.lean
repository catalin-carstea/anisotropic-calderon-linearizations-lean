module

public import Proof.LocalCalderon.CollarD5Phase
import Proof.LocalCalderon.ENodeGlueMetric
import Proof.LocalCalderon.PropGermC4Bridge
import Proof.LocalCalderon.CollarD4IdxInst
import Mathlib

/-! Endpoint tangency from a minimizing curve and the eikonal equation. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter
open scoped ContDiff Topology
open LocalCalderon.Thm21 D4Local
variable {n : ℕ}

theorem cdist_le_adm_length {g : MetricField n} {Ω : Set (E n)} {x y : E n}
    {c : ℝ → E n} (hc : c ∈ Adm Ω x y) : cdist g Ω x y ≤ curveLen g c := by
  have h0 : 0 ≤ curveLen g c :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)
  have hbound : cedist g Ω x y ≤ ENNReal.ofReal (curveLen g c) :=
    (iInf_le _ c).trans (iInf_le _ hc)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal h0] at h

/-- Reparametrized subsegments of a constant-speed curve give the two
one-sided distance comparisons needed to identify the endpoint velocities. -/
theorem cdist_bounds_of_subsegment {g : MetricField n} {Ω : Set (E n)} {x y : E n}
    {c : ℝ → E n} (hc : c ∈ Adm Ω y x) {L : ℝ}
    (hv : ∀ q ∈ Icc (0 : ℝ) 1, gNorm g (c q) (deriv c q) = L) {t : ℝ} (ht : t ∈ Icc 0 1) :
    cdist g Ω (c t) y ≤ t * L ∧ cdist g Ω x (c t) ≤ (1 - t) * L := by
  have affine_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      cdist g Ω (c a) (c b) ≤ (b - a) * L := by
    let f : ℝ → ℝ := fun z => a + (b - a) * z
    have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
    have hfd (z : ℝ) : HasDerivAt f (b - a) z := by
      simpa [f, id] using (((hasDerivAt_id z).const_mul (b - a)).const_add a)
    have hfmem (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : f z ∈ Icc (0 : ℝ) 1 := by
      change 0 ≤ a + (b - a) * z ∧ a + (b - a) * z ≤ 1
      constructor
      · exact add_nonneg ha (mul_nonneg (sub_nonneg.mpr hab) hz.1)
      · linarith [mul_le_mul_of_nonneg_left hz.2 (sub_nonneg.mpr hab)]
    have hc' : c ∘ f ∈ Adm Ω (c a) (c b) :=
      ⟨hc.1.comp hf, by simp [f], by simp [f], fun z hz => hc.2.2.2 _ (hfmem z hz)⟩
    have hlen : curveLen g (c ∘ f) = (b - a) * L := by
      unfold curveLen
      rw [intervalIntegral.integral_congr (g := fun _ : ℝ => (b - a) * L) (fun z hz => ?_)]
      · simp
      · rw [uIcc_of_le zero_le_one] at hz
        have hder := (((hc.1.differentiable one_ne_zero (f z)).hasDerivAt).scomp z (hfd z)).deriv
        rw [hder, Collar.enode_gNorm_smul, abs_of_nonneg (sub_nonneg.mpr hab)]
        change (b - a) * gNorm g (c (f z)) (deriv c (f z)) = (b - a) * L
        rw [hv _ (hfmem z hz)]
    exact hlen ▸ cdist_le_adm_length hc'
  constructor
  · rw [cdist_comm', ← hc.2.1]
    simpa only [sub_zero] using affine_bound le_rfl ht.1 ht.2
  · rw [cdist_comm', ← hc.2.2.1]
    exact affine_bound ht.1 ht.2 le_rfl

theorem endpoint_slope_left {f : ℝ → ℝ} {L D : ℝ} (hf : HasDerivAt f D 1)
    (h1 : f 1 = L) (hle : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ s * L) :
    L ≤ D := by
  apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => L) tendsto_const_nhds
    (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  rw [slope_def_field, h1]
  exact (le_div_iff_of_neg (sub_neg.mpr hs.2)).mpr (by linarith [hle s hs])

theorem endpoint_slope_right {f : ℝ → ℝ} {L D : ℝ} (hf : HasDerivAt f D 0)
    (h0 : f 0 = L) (hle : ∀ s ∈ Ioo (0 : ℝ) 1, f s ≤ (1 - s) * L) :
    D ≤ -L := by
  apply le_of_tendsto_of_tendsto (g := fun _ : ℝ => -L)
    (hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)) tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  rw [slope_def_field, h0]
  exact (div_le_iff₀ (sub_pos.mpr hs.1)).mpr (by linarith [hle s hs])

theorem fderiv_eq_pair_grad {g : MetricField n} {x : E n} (hG : (g x).PosDef)
    (f : E n → ℝ) (U : E n) :
    fderiv ℝ f x U = gInner g x (fun i => U i) (gradVec g f x) := by
  rw [PG.gInner_eq, show gradVec g f x = PG.grF g x (fun i => d1 f i x) from rfl,
    PG.G_mulVec_gr hG, D1.cc_fderiv_apply]
  rfl

private theorem tangent_of_unit_pair {g : MetricField n} {x : E n} (hG : (g x).PosDef)
    {u z : Fin n → ℝ} {L : ℝ} (hL : 0 < L) (hu : gInner g x u u = L ^ 2)
    (hz : gInner g x z z = 1) (hpair : L ≤ gInner g x u z) :
    u = L • z := by
  by_contra hn
  have hp := PG.gInner_pos hG (sub_ne_zero.mpr hn)
  rw [PG.gInner_sub_left, PG.gInner_sub_right, PG.gInner_sub_right,
    PG.gInner_smul_left, PG.gInner_smul_right, PG.gInner_smul_right,
    D1.gInner_symm g x hG.isHermitian z u, hu, PG.gInner_smul_left, hz] at hp
  nlinarith [mul_le_mul_of_nonneg_left hpair hL.le]

/-- The gradients at the two endpoints are the corresponding oriented
unit velocities of a constant-speed distance minimizer. -/
theorem endpoint_gradient_alignment {g : MetricField n} {Ω : Set (E n)} {x y : E n}
    {c : ℝ → E n} (hc : c ∈ Adm Ω y x) {L : ℝ} (hL : 0 < L) (hd : cdist g Ω x y = L)
    (hv : ∀ q ∈ Icc (0 : ℝ) 1, gNorm g (c q) (deriv c q) = L)
    (hGx : (g x).PosDef) (hGy : (g y).PosDef)
    (hDx : DifferentiableAt ℝ (fun z => cdist g Ω z y) x)
    (hDy : DifferentiableAt ℝ (fun z => cdist g Ω x z) y)
    (hx : gInner g x (gradVec g (fun z => cdist g Ω z y) x)
      (gradVec g (fun z => cdist g Ω z y) x) = 1)
    (hy : gInner g y (gradVec g (fun z => cdist g Ω x z) y)
      (gradVec g (fun z => cdist g Ω x z) y) = 1) :
    (fun i => deriv c 1 i) = L • gradVec g (fun z => cdist g Ω z y) x ∧
      (fun i => deriv c 0 i) = -L • gradVec g (fun z => cdist g Ω x z) y := by
  let fx := fun z => cdist g Ω z y
  let fy := fun z => cdist g Ω x z
  have hx1 : HasDerivAt (fx ∘ c) (fderiv ℝ fx x (deriv c 1)) 1 := by
    have h : HasFDerivAt fx (fderiv ℝ fx x) (c 1) := by
      rw [hc.2.2.1]
      exact hDx.hasFDerivAt
    exact h.comp_hasDerivAt 1 (hc.1.differentiable one_ne_zero 1).hasDerivAt
  have hy0 : HasDerivAt (fy ∘ c) (fderiv ℝ fy y (deriv c 0)) 0 := by
    have h : HasFDerivAt fy (fderiv ℝ fy y) (c 0) := by
      rw [hc.2.1]
      exact hDy.hasFDerivAt
    exact h.comp_hasDerivAt 0 (hc.1.differentiable one_ne_zero 0).hasDerivAt
  have hspeed1 : gIn g x (deriv c 1) (deriv c 1) = L ^ 2 := by
    have h := hv 1 ⟨zero_le_one, le_rfl⟩
    rw [hc.2.2.1, gNorm] at h
    have hp : 0 ≤ gIn g x (deriv c 1) (deriv c 1) := by
      rw [gIn, PG.gInner_eq]
      simpa using hGx.posSemidef.dotProduct_mulVec_nonneg (fun i => deriv c 1 i)
    exact (Real.sq_sqrt hp).symm.trans (congrArg (· ^ 2) h)
  have hspeed0 : gIn g y (deriv c 0) (deriv c 0) = L ^ 2 := by
    have h := hv 0 ⟨le_rfl, zero_le_one⟩
    rw [hc.2.1, gNorm] at h
    have hp : 0 ≤ gIn g y (deriv c 0) (deriv c 0) := by
      rw [gIn, PG.gInner_eq]
      simpa using hGy.posSemidef.dotProduct_mulVec_nonneg (fun i => deriv c 0 i)
    exact (Real.sq_sqrt hp).symm.trans (congrArg (· ^ 2) h)
  have hleft := endpoint_slope_left hx1 (by simpa [fx, hc.2.2.1] using hd)
    (fun _ ht => (cdist_bounds_of_subsegment hc hv ⟨ht.1.le, ht.2.le⟩).1)
  have hright := endpoint_slope_right hy0 (by simpa [fy, hc.2.1] using hd)
    (fun _ ht => (cdist_bounds_of_subsegment hc hv ⟨ht.1.le, ht.2.le⟩).2)
  rw [fderiv_eq_pair_grad hGx] at hleft
  rw [fderiv_eq_pair_grad hGy] at hright
  refine ⟨tangent_of_unit_pair hGx hL hspeed1 hx hleft, ?_⟩
  have hz : gInner g y (-gradVec g fy y) (-gradVec g fy y) = 1 := by
    rw [← neg_one_smul ℝ (gradVec g fy y), PG.gInner_smul_left, PG.gInner_smul_right, hy]
    norm_num
  have hpair : L ≤ gInner g y (fun i => deriv c 0 i) (-gradVec g fy y) := by
    rw [← neg_one_smul ℝ (gradVec g fy y), PG.gInner_smul_right]
    linarith
  rw [tangent_of_unit_pair hGy hL hspeed0 hz hpair, smul_neg, neg_smul]

end LocalCalderon.Thm21.Geom
