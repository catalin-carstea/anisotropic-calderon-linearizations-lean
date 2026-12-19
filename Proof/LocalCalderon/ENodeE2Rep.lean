module
public import Proof.LocalCalderon.ENodeE1Errors
public import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

/-! # E2, second clause: `K = G R₁` on the tube, from the joint equation of the defect

The tube `𝒯 = {y ∈ Y°, d(x,y) < R}` is open and connected (each fibre is the exponential image of
a `g`-ball, and the fibres meet the connected diagonal over `Y°`).  The defect
`F = K - G R₁` vanishes over the ball `near_W` of exterior centres (`H = 0` there by `Van`, and
`R₁(·, y) = 0` for `y ∈ W`).  So if `F` is a joint solution of `L_{1,x}`, `L_{2,y}ᵀ` on `𝒯`,
product unique continuation (`productUCP`) gives `F = 0` on `𝒯`: `e12_inner_rep_of_joint`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_innerTube_ΩΩ (C : Collar n) :
    C.innerTube ⊆ (C.Ω : Set (E n)) ×ˢ (C.Ω : Set (E n)) := fun _ hp =>
  ⟨e12_mem_Ω_of_ed_lt C (hp.2.trans ENNReal.ofReal_lt_top),
    C.Y_sub_Ω (interior_subset hp.1)⟩

theorem e12_innerTube_open (C : Collar n) : IsOpen C.innerTube := by
  let O := (C.Ω : Set (E n)) ×ˢ interior C.Y
  have hO : IsOpen O := C.Ω.isOpen.prod isOpen_interior
  have he : ContinuousOn (fun p : P n => C.ed p.1 p.2) O := fun p hp =>
    (C.enode_ed_continuousAt hp.1 (C.Y_sub_Ω (interior_subset hp.2))).continuousWithinAt
  have h := he.isOpen_inter_preimage hO (isOpen_Iio (a := ENNReal.ofReal C.R))
  convert h using 1
  ext p
  constructor
  · intro hp; exact ⟨⟨(e12_innerTube_ΩΩ C hp).1, hp.1⟩, hp.2⟩
  · rintro ⟨hpO, hp⟩; exact ⟨hpO.2, hp⟩

theorem e12_gIn_smul (g : MetricField n) (x : E n) (a : ℝ) (v : E n) :
    gIn g x (a • v) (a • v) = a ^ 2 * gIn g x v v := by
  simp only [gIn, gInner, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem e12_ed_self_lt (C : Collar n) {y : E n} (hy : y ∈ C.Y) :
    C.ed y y < ENNReal.ofReal C.R := by
  rw [C.enode_ed_self (C.Y_sub_Ω hy)]; exact ENNReal.ofReal_pos.2 C.R_pos

/-- Each fibre `{x : d(x,y) < R}` of the tube is connected. -/
theorem e12_fiber_connected (C : Collar n) {y : E n} (hy : y ∈ C.Y) :
    IsConnected {x : E n | C.ed x y < ENNReal.ofReal C.R} := by
  obtain ⟨hExp, h0, -, -, hEd, hCov⟩ := C.normal y hy
  have hR := C.R_pos
  let B' : Set (E n) := {v | gIn C.g y v v < C.R ^ 2}
  have hB'B : ∀ v ∈ B', gIn C.g y v v < (2 * C.R) ^ 2 := fun v hv =>
    lt_of_lt_of_le hv (by nlinarith)
  have hstar : StarConvex ℝ 0 B' := by
    intro v hv a b ha hb hab
    show gIn C.g y (a • (0 : E n) + b • v) (a • (0 : E n) + b • v) < C.R ^ 2
    rw [smul_zero, zero_add, e12_gIn_smul]
    have hv' : gIn C.g y v v < C.R ^ 2 := hv
    have hb1 : b ≤ 1 := by linarith
    by_cases h : 0 ≤ gIn C.g y v v
    · calc b ^ 2 * gIn C.g y v v ≤ 1 * gIn C.g y v v := by
            apply mul_le_mul_of_nonneg_right _ h; nlinarith
        _ < C.R ^ 2 := by linarith
    · rw [not_le] at h
      have : b ^ 2 * gIn C.g y v v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) h.le
      nlinarith
  have h0B : (0 : E n) ∈ B' := by
    show gIn C.g y 0 0 < C.R ^ 2
    have := e12_gIn_smul C.g y 0 (0 : E n)
    rw [zero_smul] at this
    rw [this]; simp; positivity
  have hconn : IsConnected B' := (hstar.isPathConnected h0B).isConnected
  have him := hconn.image (C.ex y) (hExp.continuousOn.mono fun v hv => hB'B v hv)
  convert him using 1
  ext x
  constructor
  · intro hx
    have hx' : C.ed y x < ENNReal.ofReal (2 * C.R) := by
      rw [C.enode_ed_symm]
      exact hx.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    obtain ⟨v, hv, rfl⟩ := hCov x hx'
    refine ⟨v, ?_, rfl⟩
    have he : C.ed y (C.ex y v) = ENNReal.ofReal (gNorm C.g y v) := hEd v hv
    have hx2 : C.ed (C.ex y v) y < ENNReal.ofReal C.R := hx
    rw [C.enode_ed_symm, he] at hx2
    have hN := (ENNReal.ofReal_lt_ofReal_iff hR).1 hx2
    exact (Real.sqrt_lt' hR).1 hN
  · rintro ⟨v, hv, rfl⟩
    show C.ed (C.ex y v) y < ENNReal.ofReal C.R
    have he : C.ed y (C.ex y v) = ENNReal.ofReal (gNorm C.g y v) := hEd v (hB'B v hv)
    rw [C.enode_ed_symm, he]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 ((Real.sqrt_lt' hR).2 hv)

/-- The tube is connected when `Y°` is. -/
theorem e12_innerTube_connected (C : Collar n) (hY : IsConnected (interior C.Y)) :
    IsConnected C.innerTube := by
  let D : Set (P n) := (fun y => (y, y)) '' interior C.Y
  have hD : IsConnected D :=
    hY.image _ (continuous_id.prodMk continuous_id).continuousOn
  have hDT : D ⊆ C.innerTube := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hy, e12_ed_self_lt C (interior_subset hy)⟩
  obtain ⟨y₀, hy₀⟩ := hY.nonempty
  refine ⟨⟨(y₀, y₀), hDT ⟨y₀, hy₀, rfl⟩⟩, ?_⟩
  refine isPreconnected_of_forall (y₀, y₀) fun p hp => ?_
  let Fp : Set (P n) := (fun x => (x, p.2)) '' {x | C.ed x p.2 < ENNReal.ofReal C.R}
  have hF : IsConnected Fp := (e12_fiber_connected C (interior_subset hp.1)).image _
    (continuous_id.prodMk continuous_const).continuousOn
  have hFT : Fp ⊆ C.innerTube := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨hp.1, hx⟩
  refine ⟨D ∪ Fp, union_subset hDT hFT, Or.inl ⟨y₀, hy₀, rfl⟩,
    Or.inr ⟨p.1, hp.2, rfl⟩, ?_⟩
  exact IsPreconnected.union (p.2, p.2) ⟨p.2, hp.1, rfl⟩
    ⟨p.2, e12_ed_self_lt C (interior_subset hp.1), rfl⟩ hD.isPreconnected hF.isPreconnected

/-- The defect `F = K - G R₁` of the representation. -/
def e12Def (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (H' R₁ : P n → ℂ) : P n → ℂ :=
  fun p => S.Kker θ₀ m s H' p - ∫ w, S.G (p.1, w) * R₁ (w, p.2)

theorem e12_cross_open (C : Collar n) : IsOpen (cross (C.Ω : Set (E n)) C.W) :=
  (((C.W_open.prod C.Ω.isOpen).union (C.Ω.isOpen.prod C.W_open))).inter
    isClosed_diagonal.isOpen_compl

/-- The defect vanishes over exterior centres (`y ∈ W`) in the tube. -/
theorem e12_def_zero_W (hn : 1 ≤ n) (S : Setting n) {K : ℕ → ℝ} {Kc : ℝ} (hstd : S.Std K Kc)
    {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ} {N : Set (P n)} {H' : P n → ℂ} {Cc : ℝ}
    {R₁ R₂c : P n → ℂ} (hext : S.ExtAt m s N H') (hE : S.Errors θ₀ m s Cc H' R₁ R₂c) :
    ∀ᵐ p : P n, p ∈ S.C.innerTube → p.2 ∈ S.C.W → e12Def S θ₀ m s H' R₁ p = 0 := by
  have hcross := e12_cross_open S.C
  have hXo : IsOpen (((S.C.Ω : Set (E n)) ×ˢ S.C.W) ∩ offDiag) :=
    (S.C.Ω.isOpen.prod S.C.W_open).inter isClosed_diagonal.isOpen_compl
  have h1 : ∀ᵐ p : P n, p ∈ cross (S.C.Ω : Set (E n)) S.C.W → H' p = S.H p :=
    (ae_restrict_iff' hcross.measurableSet).1 hext.2.2.2.2
  have h2 : ∀ᵐ p : P n, p ∈ ((S.C.Ω : Set (E n)) ×ˢ S.C.W) ∩ offDiag → S.H p = 0 :=
    (ae_restrict_iff' hXo.measurableSet).1 hstd.van
  filter_upwards [h1, h2, e12_ae_offDiag hn] with p hp1 hp2 hpd hpT hpW
  have hpΩ := (e12_innerTube_ΩΩ S.C hpT).1
  have hoff : p ∈ offDiag := fun h => hpd h
  have hH : H' p = 0 := by
    rw [hp1 ⟨Or.inr ⟨hpΩ, hpW⟩, hoff⟩, hp2 ⟨⟨hpΩ, hpW⟩, hoff⟩]
  have hR : ∀ w, R₁ (w, p.2) = 0 := fun w => by
    by_contra h
    exact (hE.1 (w, p.2) h).2.1 hpW
  simp [e12Def, Setting.Kker, hH, hR]

/-- **E2, clause 2, from the joint equation**: if the defect `K - G R₁` solves
`L_{1,x}`, `L_{2,y}ᵀ` weakly on the tube, then `K = G R₁` on the tube. -/
theorem e12_inner_rep_of_joint (hn : 2 ≤ n) (S : Setting n) {K : ℕ → ℝ} {Kc : ℝ}
    (hstd : S.Std K Kc) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ} {N : Set (P n)} {H' : P n → ℂ} {Cc : ℝ}
    {R₁ R₂c : P n → ℂ} (hext : S.ExtAt m s N H') (hE : S.Errors θ₀ m s Cc H' R₁ R₂c)
    (hJ : WeakJoint S.L₁.appT S.L₂.app S.C.innerTube (e12Def S θ₀ m s H' R₁)) :
    S.Kker θ₀ m s H' =ᵐ[volume.restrict S.C.innerTube]
      fun p => ∫ w, S.G (p.1, w) * R₁ (w, p.2) := by
  obtain ⟨b, ρb, hρb, hball, -⟩ := S.C.near_W
  let V : Set (P n) := S.C.innerTube ∩ (univ ×ˢ Metric.ball b ρb)
  have hVo : IsOpen V := (e12_innerTube_open S.C).inter (isOpen_univ.prod Metric.isOpen_ball)
  have hb : b ∈ interior S.C.Y := S.C.Y₀_sub_int (hball (Metric.mem_ball_self hρb)).1
  have hVne : V.Nonempty :=
    ⟨(b, b), ⟨hb, e12_ed_self_lt S.C (interior_subset hb)⟩, mem_univ _,
      Metric.mem_ball_self hρb⟩
  have h0 : e12Def S θ₀ m s H' R₁ =ᵐ[volume.restrict V] 0 := by
    have hz := e12_def_zero_W (by omega) S hstd hext hE
    rw [EventuallyEq, ae_restrict_iff' hVo.measurableSet]
    filter_upwards [hz] with p hp hpV
    exact hp hpV.1 (hball hpV.2.2).2
  have hF := productUCP (U₁ := S.C.Ω) (U₂ := S.C.Ω) S.adm₁ S.adm₂ (e12_innerTube_open S.C)
    (e12_innerTube_connected S.C hstd.cstd.Yconn) (e12_innerTube_ΩΩ S.C) hJ hVo hVne
    inter_subset_left h0
  filter_upwards [hF] with p hp
  exact sub_eq_zero.1 hp

/-- `K = θ H'` is locally `L²` on the tube (it vanishes for `d < 2r`, and `{d ≥ 2r}` in the tube
lies in `Tube ⊆ N`). -/
theorem e12_Kker_L2 (S : Setting n) {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hreg : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) (e12Z S.C)) {N : Set (P n)} {H' : P n → ℂ}
    (hext : S.ExtAt m s N H') : L2LocOn S.C.innerTube (S.Kker θ₀ m s H') := by
  intro Q hQ hQc
  let f : P n → ℝ≥0∞ × ℝ≥0∞ := fun p => (ENNReal.ofReal (2 * S.C.r m s p.2), S.C.ed p.1 p.2)
  let Q' : Set (P n) := Q ∩ f ⁻¹' {q | q.1 ≤ q.2}
  have hcont : ContinuousOn f Q := fun p hp =>
    ((e12_ofReal_r_contAt S.C m s 2 (hQ hp).1).prodMk
      (S.C.enode_ed_continuousAt (e12_innerTube_ΩΩ S.C (hQ hp)).1
        (e12_innerTube_ΩΩ S.C (hQ hp)).2)).continuousWithinAt
  have hQ'cl : IsClosed Q' := hcont.preimage_isClosed_of_isClosed hQc.isClosed isClosed_le_prod
  have hQ'c : IsCompact Q' := hQc.of_isClosed_subset hQ'cl inter_subset_left
  have hQ'T : Q' ⊆ S.C.Tube m s := fun p hp => by
    have hT := hQ hp.1
    have hle : ENNReal.ofReal (2 * S.C.r m s p.2) ≤ S.C.ed p.1 p.2 := hp.2
    have hr := CutReg.r_pos' S.C (m := m) hs p.2
    have hR := S.C.R_pos
    refine ⟨hT.1, (e12_innerTube_ΩΩ S.C hT).1, lt_of_lt_of_le ?_ hle,
      hT.2.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hH : MemLp H' 2 (volume.restrict Q') :=
    hext.2.2.2.1.1 Q' (fun p hp => Or.inr (hext.2.1 (hQ'T hp))) hQ'c
  have hcut : ContinuousOn (fun p => ((S.C.cut θ₀ m s p : ℝ) : ℂ)) Q' :=
    Complex.continuous_ofReal.comp_continuousOn
      (hreg.continuousOn.mono fun p hp => (hQ hp.1).1)
  have hK' : MemLp (S.Kker θ₀ m s H') 2 (volume.restrict Q') := e12_memLp_cmul hQ'c hcut hH
  have hind : MemLp (Q'.indicator (S.Kker θ₀ m s H')) 2 volume :=
    (memLp_indicator_iff_restrict hQ'c.measurableSet.nullMeasurableSet).2 hK'
  refine (hind.restrict Q).ae_eq ?_
  filter_upwards [ae_restrict_mem hQc.measurableSet] with p hpQ
  by_cases hp' : p ∈ Q'
  · rw [indicator_of_mem hp']
  · rw [indicator_of_notMem hp']
    have hlt : S.C.ed p.1 p.2 < ENNReal.ofReal (2 * S.C.r m s p.2) := by
      by_contra h; exact hp' ⟨hpQ, not_lt.1 h⟩
    simp [Setting.Kker, e12_cut_zero hθ S.C hs hlt]

end LocalCalderon.Thm21.E12
