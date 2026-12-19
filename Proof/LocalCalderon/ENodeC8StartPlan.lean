module

public import Proof.LocalCalderon.ENodeC8ScaledInterp
public import Proof.LocalCalderon.ENodeC8StartGeom
import Proof.LocalCalderon.Thm21CrossOps
import Mathlib

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8
open Set Filter Topology _root_.Metric Matrix TopologicalSpace
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21 MT
variable {n : ℕ}

def radialClosed (G : Matrix (Fin n) (Fin n) ℝ) (a : E n) (r : ℝ) : Set (E n) :=
  {z | nrm G (z-a) ≤ r}

theorem radialClosed_compact {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (a : E n) {r : ℝ} (hr : 0 ≤ r) : IsCompact (radialClosed G a r) := by
  have he : radialClosed G a r = {z | radiusSq G (z-a) ∈ Icc 0 (r^2)} := by
    ext x
    change nrm G (x-a) ≤ r ↔ 0 ≤ radiusSq G (x-a) ∧ radiusSq G (x-a) ≤ r^2
    rw [← nrm_sq hG]
    exact ⟨fun hx => ⟨sq_nonneg _, pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2⟩,
      fun hx => (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) hr two_ne_zero).mp hx.2⟩
  rw [he]
  exact radiusSq_band_compact hG a (sq_nonneg r)

theorem radialClosed_isClosed (G : Matrix (Fin n) (Fin n) ℝ) (a : E n) (r : ℝ) :
    IsClosed (radialClosed G a r) :=
  isClosed_le ((continuous_nrm G).comp (continuous_id.sub continuous_const)) continuous_const

theorem radialBall_sub_closed {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (a : E n) {r : ℝ} (hr : 0 < r) : closure (radialBall G a (r^2)) ⊆ radialClosed G a r :=
  closure_minimal (fun x hx => by
    rw [radialBall_eq_nrm hG a hr] at hx
    exact (show nrm G (x-a) < r from hx).le) (radialClosed_isClosed G a r)

theorem radialClosed_norm_bound {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {a x : E n} {r : ℝ} (hx : x ∈ radialClosed G a r) :
    nrm G x ≤ nrm G a + r := by
  rw [show x = a + (x-a) by abel]
  exact (nrm_add_le hG _ _).trans (add_le_add_right hx _)

theorem radialClosed_normal_bound {G : Matrix (Fin n) (Fin n) ℝ} {β : E n →L[ℝ] ℝ}
    {v : E n} (hβv : 0 < β v) (hdual : ∀ x, β x ≤ β v * nrm G x)
    {x : E n} {t r : ℝ} (hr : r < t) (hx : x ∈ radialClosed G (-(t • v)) r) :
    β x < 0 := by
  have h := (hdual (x - -(t • v))).trans (mul_le_mul_of_nonneg_left hx hβv.le)
  simp only [map_sub, map_neg, map_smul, smul_eq_mul] at h
  nlinarith only [h, mul_pos (sub_pos.mpr hr) hβv]

theorem exists_tangent_exponent {σ : ℝ} (hσ : 0 < σ) :
    ∃ e ∈ Ioo (0 : ℝ) (1/32), 1 < σ +
       ((((1/8+e)^2)⁻¹ - ((3/16 : ℝ)^2)⁻¹) /
         (((1/8-2*e)^2)⁻¹ - ((3/16 : ℝ)^2)⁻¹)) := by
  let f : ℝ → ℝ := fun e => (((1/8+e)^2)⁻¹ - ((3/16 : ℝ)^2)⁻¹) /
    (((1/8-2*e)^2)⁻¹ - ((3/16 : ℝ)^2)⁻¹)
  have hF : ContinuousAt f 0 := by
    unfold f
    apply ContinuousAt.div
    · apply ContinuousAt.sub
      · apply ContinuousAt.inv₀ (by fun_prop)
        norm_num
      · exact continuousAt_const
    · apply ContinuousAt.sub
      · apply ContinuousAt.inv₀ (by fun_prop)
        norm_num
      · exact continuousAt_const
    · norm_num
  have hF0 : f 0 = 1 := by norm_num [f]
  have hEvent : ∀ᶠ e in 𝓝 (0 : ℝ), 1 < σ + f e :=
    continuousAt_const.eventually_lt (continuousAt_const.add hF) (by rw [hF0]; linarith)
  have hl : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < 1/32 ∧ 1 < σ + f e :=
    nhdsWithin_le_nhds ((show ∀ᶠ e in 𝓝 (0 : ℝ), e < 1/32 from Iio_mem_nhds (by norm_num)).and hEvent)
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e,hp,ht,hσe⟩ := (hpos.and hl).exists
  exact ⟨e,⟨hp,ht⟩,hσe⟩

/-- Geometric data and estimates for the initial crossing. -/
structure StartPlan (G : Matrix (Fin n) (Fin n) ℝ) (β : E n →L[ℝ] ℝ) where
  X : CrossPlan n
  support : Set (P n)
  support_compact : IsCompact support
  input_subset : X.input ⊆ support
  separated : closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag
  exterior : ∀ q ∈ support, min (β q.1) (β q.2) < 0
  reach_y : ∀ q ∈ X.output, β q.2 < 0 → ∃ w : P n,
    segment ℝ q w ⊆ X.output ∩ {z | β z.2 < 0} ∧ w ∈ X.output ∩ X.input
  width : ℝ
  width_pos : 0 < width
  output_cover : ∀ om, nrm G om = 1 → ball (om,0) width ⊆ X.output


set_option maxHeartbeats 1000000 in
/-- Construct the starting cross using an annular observation estimate and a
radial observation estimate. The predicates can retain numerical constants. -/
theorem startPlan_exists_with_roles_of_interp (hn : 2 ≤ n) (I : Interface n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (Est₁ Est₂ : Set (E n) → Set (E n) → Set (E n) → ℝ → Prop)
    (hAnn : ∀ {Ω S K}, IsOpen Ω → IsConnected Ω → IsOpen S → S.Nonempty → S ⊆ Ω →
      IsCompact K → K ⊆ Ω → ∃ σ ∈ Ioc (0 : ℝ) 1, Est₁ Ω S K σ)
    (hMono : ∀ {Ω S O K : Set (E n)} {τ σ : ℝ}, O ⊆ K → K ⊆ Ω → S ⊆ Ω →
      0 ≤ τ → τ ≤ σ → σ ≤ 1 → Est₁ Ω S K σ → Est₁ Ω S O τ)
    (hRad : ∀ (a : E n) {a₀ a₁ a₂ b c₁ c₂ c : ℝ}, 0 < a₀ → a₀ < a₁ → a₁ < a₂ →
      a₂ < b → b < c₁ → c₁ < c₂ → c₂ < c →
      Est₂ (radialBall G a c) (radialBall G a a₂) (radialBall G a b)
        ((b⁻¹ - c₁⁻¹) / (a₀⁻¹ - c₁⁻¹))) :
    ∃ W : StartPlan G (fderiv ℝ I.ρ 0), ∃ σ₁ σ₂ : ℝ,
      σ₁ ∈ Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Ioo (0 : ℝ) 1 ∧ 1 < σ₁ + σ₂ ∧
        Est₁ W.X.Ω₁ W.X.S₁ W.X.O₁ σ₁ ∧ Est₂ W.X.Ω₂ W.X.S₂ W.X.O₂ σ₂ := by
  let β := fderiv ℝ I.ρ 0
  obtain ⟨v,hv,hβv,hdual⟩ := normal_dual_direction hG I.regular
  let Ω₁ := {x : E n | nrm G x ∈ Ioo (1/2 : ℝ) (3/2)}
  let O₁ := {x : E n | nrm G x ∈ Ioo (9/10 : ℝ) (11/10)}
  let K₁ := {x : E n | nrm G x ∈ Icc (9/10 : ℝ) (11/10)}
  let S₁ := radialBall G (-v) ((1/10 : ℝ)^2)
  have hΩ₁o : IsOpen Ω₁ := isOpen_Ioo.preimage (continuous_nrm G)
  have hΩ₁c : IsConnected Ω₁ := radialAnnulus_connected hn hG (by norm_num) (by norm_num)
  have hO₁o : IsOpen O₁ := isOpen_Ioo.preimage (continuous_nrm G)
  have hK₁c : IsCompact K₁ := by
    apply (radialClosed_compact hG 0 (by norm_num : (0 : ℝ) ≤ 11/10)).of_isClosed_subset
      (isClosed_Icc.preimage (continuous_nrm G))
    intro x hx
    change nrm G (x - 0) ≤ 11/10
    simpa only [sub_zero] using hx.2
  have hK₁sub : K₁ ⊆ Ω₁ := fun _ hx => ⟨(by norm_num : (1/2 : ℝ) < 9/10).trans_le hx.1,
    hx.2.trans_lt (by norm_num)⟩
  have hO₁sub : O₁ ⊆ K₁ := fun _ hx => ⟨hx.1.le,hx.2.le⟩
  have hS₁o : IsOpen S₁ := radialBall_isOpen _ _ _
  have hS₁ne : S₁.Nonempty := by
    refine ⟨-v, ?_⟩
    change radiusSq G (-v - -v) < (1/10 : ℝ)^2
    norm_num [radiusSq,qd,bf]
  have hS₁sub : S₁ ⊆ Ω₁ := by
    rw [show S₁ = radialBall G (-v) ((1/10 : ℝ)^2) from rfl, radialBall_eq_nrm hG _ (by norm_num)]
    intro x hx
    have hu := nrm_add_le hG (-v) (x - -v)
    rw [show -v + (x - -v) = x by abel, nrm_neg, hv] at hu
    have hl := nrm_add_le hG (-x) (x - -v)
    rw [show -x + (x - -v) = v by abel, nrm_neg, hv] at hl
    change nrm G (x - -v) < 1/10 at hx
    exact ⟨by linarith only [hl,hx], by linarith only [hu,hx]⟩
  obtain ⟨σ₁', hσ₁', hI₁'⟩ := hAnn hΩ₁o hΩ₁c hS₁o hS₁ne hS₁sub hK₁c hK₁sub
  let σ₁ := σ₁' / 2
  have hσ₁ : σ₁ ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hσ₁'.1, (half_lt_self hσ₁'.1).trans_le hσ₁'.2⟩
  have hI₁ : Est₁ Ω₁ S₁ O₁ σ₁ :=
    hMono hO₁sub hK₁sub hS₁sub hσ₁.1.le (half_le_self hσ₁'.1.le) hσ₁'.2 hI₁'
  obtain ⟨e,he,hσe⟩ := exists_tangent_exponent hσ₁.1
  let a := -((1/8 : ℝ) • v)
  let a₂ := 1/8-e
  let b := 1/8+e
  let Ω₂ := radialBall G a ((1/4 : ℝ)^2)
  let S₂ := radialBall G a (a₂^2)
  let O₂ := radialBall G a (b^2)
  have ha₂ : 0 < a₂ := by dsimp [a₂]; linarith [he.2]
  have hb : 0 < b := by dsimp [b]; linarith [he.1]
  have ha₂b : a₂ < b := by dsimp [a₂,b]; linarith [he.1]
  have hb₁ : b < 3/16 := by dsimp [b]; linarith [he.2]
  have hbn : nrm G a = 1/8 := by unfold a; rw [nrm_neg,nrm_smul,hv]; norm_num
  let a₀ := (1/8-2*e)^2
  let a₁ := (1/8-(3/2)*e)^2
  let c₁ := (3/16 : ℝ)^2
  let c₂ := (7/32 : ℝ)^2
  have hlow : 0 < 1/8-2*e := by linarith [he.2]
  have h0a : 0 < a₀ := by dsimp [a₀]; positivity
  have h01 : a₀ < a₁ := pow_lt_pow_left₀ (by linarith [he.1]) hlow.le two_ne_zero
  have h12 : a₁ < a₂^2 := pow_lt_pow_left₀ (by dsimp [a₂]; linarith [he.1])
    (by linarith [he.2]) two_ne_zero
  have h2b : a₂^2 < b^2 := pow_lt_pow_left₀ ha₂b ha₂.le two_ne_zero
  have hb1 : b^2 < c₁ := pow_lt_pow_left₀ hb₁ hb.le two_ne_zero
  have h12c : c₁ < c₂ := by norm_num [c₁,c₂]
  have h2c : c₂ < (1/4 : ℝ)^2 := by norm_num [c₂]
  let σ₂ := ((b^2)⁻¹ - c₁⁻¹) / (a₀⁻¹ - c₁⁻¹)
  have hci : c₁⁻¹ < (b^2)⁻¹ := (inv_lt_inv₀ (by norm_num [c₁]) (sq_pos_of_pos hb)).2 hb1
  have hbi : (b^2)⁻¹ < a₀⁻¹ := (inv_lt_inv₀ (sq_pos_of_pos hb) h0a).2 ((h01.trans h12).trans h2b)
  have hden := sub_pos.mpr (hci.trans hbi)
  have hσ₂ : σ₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr hci) hden, (div_lt_one hden).mpr (by linarith)⟩
  have hI₂ : Est₂ Ω₂ S₂ O₂ σ₂ := hRad a h0a h01 h12 h2b hb1 h12c h2c
  let B₁ := radialClosed G 0 (3/2)
  let B₂ := radialClosed G a (1/4)
  let D₁ := radialClosed G (-v) (1/10)
  let D₂ := radialClosed G a a₂
  let C := (B₁ ×ˢ D₂) ∪ (D₁ ×ˢ B₂)
  have hB₁c : IsCompact B₁ := radialClosed_compact hG _ (by norm_num)
  have hB₂c : IsCompact B₂ := radialClosed_compact hG _ (by norm_num)
  have hD₁c : IsCompact D₁ := radialClosed_compact hG _ (by norm_num)
  have hD₂c : IsCompact D₂ := radialClosed_compact hG _ ha₂.le
  have hB₁ : Ω₁ ⊆ B₁ := fun x hx => by simpa [B₁,radialClosed] using hx.2.le
  have hB₂ : closure Ω₂ ⊆ B₂ := radialBall_sub_closed hG _ (by norm_num)
  have hD₁ : S₁ ⊆ D₁ := subset_closure.trans (radialBall_sub_closed hG _ (by norm_num))
  have hD₂ : S₂ ⊆ D₂ := subset_closure.trans (radialBall_sub_closed hG _ ha₂)
  have hΩ₂c : IsConnected Ω₂ := radialBall_connected hG _ (by norm_num)
  have hS₂Ω : S₂ ⊆ Ω₂ := radialBall_mono G a (h2b.le.trans (hb1.le.trans (h12c.le.trans h2c.le)))
  have hO₂Ω : O₂ ⊆ Ω₂ := radialBall_mono G a (hb1.le.trans (h12c.le.trans h2c.le))
  let X : CrossPlan n := ⟨Ω₁,Ω₂,S₁,S₂,O₁,O₂,
    hΩ₁o,radialBall_isOpen _ _ _,hB₁c.isBounded.subset hB₁,hB₂c.isBounded.subset
      (subset_closure.trans hB₂),hΩ₁c,hΩ₂c,hS₁o,radialBall_isOpen _ _ _,hO₁o,radialBall_isOpen _ _ _,
    hS₁sub,hS₂Ω,hO₁sub.trans hK₁sub,hO₂Ω⟩
  have hsep : closure X.Ω₁ ×ˢ closure X.Ω₂ ⊆ offDiag := by
    have hL : closure Ω₁ ⊆ {x | 1/2 ≤ nrm G x} :=
      closure_minimal (fun _ hx => hx.1.le) (isClosed_le continuous_const (continuous_nrm G))
    rintro ⟨x,y⟩ ⟨hx,hy⟩ hxy
    have hx' : 1/2 ≤ nrm G x := hL hx
    have hy' : nrm G y ≤ 3/8 := (radialClosed_norm_bound hG (hB₂ hy)).trans (by rw [hbn]; norm_num)
    have he : x = y := hxy
    rw [he] at hx'
    linarith
  have hExt : ∀ q ∈ C, min (β q.1) (β q.2) < 0 := by
    rintro q (hq | hq)
    · exact (min_le_right ..).trans_lt (radialClosed_normal_bound hβv hdual (by
        dsimp [a₂]; linarith [he.1]) hq.2)
    · have hz : q.1 ∈ radialClosed G (-((1 : ℝ) • v)) (1/10) := by
        simpa [D₁] using hq.1
      exact (min_le_left ..).trans_lt (radialClosed_normal_bound hβv hdual (by norm_num) hz)
  obtain ⟨k,hk,M,hM,hnorm⟩ := nrm_bounds hG
  let d := min e (1/10) / (2*M)
  have hd : 0 < d := div_pos (lt_min he.1 (by norm_num)) (by positivity)
  have hcover : ∀ om : E n, nrm G om = 1 → ball (om,0) d ⊆ X.output := by
    intro om hom q hq
    have hqd : dist q.1 om < d ∧ dist q.2 0 < d := by
      simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using hq
    have hbnd : M * d = min e (1/10) / 2 := by dsimp [d]; field_simp
    have hq₁ : nrm G (q.1-om) < 1/10 := by
      have h := (hnorm (q.1-om)).2.trans_lt
        (mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hqd.1) hM)
      rw [hbnd] at h
      linarith only [h, min_le_right e (1/10)]
    have hq₂ : nrm G q.2 < e := by
      have h := (hnorm q.2).2.trans_lt
        (mul_lt_mul_of_pos_left (by simpa using hqd.2) hM)
      rw [hbnd] at h
      linarith only [h, min_le_left e (1/10), he.1]
    have htop := nrm_add_le hG om (q.1-om)
    rw [show om + (q.1-om) = q.1 by abel, hom] at htop
    have hbot := nrm_add_le hG q.1 (om-q.1)
    rw [show q.1+(om-q.1) = om by abel, hom,
      show om-q.1 = -(q.1-om) by abel, nrm_neg] at hbot
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    change q.2 ∈ radialBall G a (b^2)
    rw [radialBall_eq_nrm hG _ hb]
    have h := nrm_add_le hG q.2 (-a)
    rw [nrm_neg, hbn] at h
    change nrm G (q.2-a) < b
    dsimp [b]
    rw [sub_eq_add_neg]
    linarith
  have hReach : ∀ q ∈ X.output, β q.2 < 0 → ∃ w : P n,
      segment ℝ q w ⊆ X.output ∩ {z | β z.2 < 0} ∧ w ∈ X.output ∩ X.input := by
    intro q hq hqβ
    have haS : a ∈ S₂ := by
      change radiusSq G (a-a) < a₂^2
      simpa [radiusSq,qd,bf] using sq_pos_of_pos ha₂
    have haO : a ∈ O₂ := (radialBall_mono G a (pow_le_pow_left₀ ha₂.le ha₂b.le 2)) haS
    have hβa : β a < 0 := by
      change β (-((1/8 : ℝ) • v)) < 0
      rw [map_neg, map_smul, smul_eq_mul]
      linarith
    have hConv : Convex ℝ O₂ := radialBall_convex hG a hb
    have hConv' : Convex ℝ {z : E n | β z < 0} := (convex_Iio (0 : ℝ)).linear_preimage β.toLinearMap
    have hConvProd : Convex ℝ ({q.1} ×ˢ (O₂ ∩ {z : E n | β z < 0})) :=
      (convex_singleton q.1).prod (hConv.inter hConv')
    have hqa : ((q.1,a) : P n) ∈ {q.1} ×ˢ (O₂ ∩ {z : E n | β z < 0}) :=
      ⟨rfl,haO,hβa⟩
    have hqq : q ∈ {q.1} ×ˢ (O₂ ∩ {z : E n | β z < 0}) :=
      ⟨rfl,hq.2,hqβ⟩
    refine ⟨(q.1,a), (hConvProd.segment_subset hqq hqa).trans ?_,
      ⟨⟨hq.1,haO⟩, Or.inl ⟨hO₁sub.trans hK₁sub hq.1,haS⟩⟩⟩
    rintro p ⟨hp,hp₂,hpβ⟩
    change p.1 = q.1 at hp
    exact ⟨⟨hp.symm ▸ hq.1,hp₂⟩,hpβ⟩
  let W : StartPlan G β := ⟨X,C,(hB₁c.prod hD₂c).union (hD₁c.prod hB₂c),
    union_subset_union (prod_mono hB₁ hD₂) (prod_mono hD₁ (subset_closure.trans hB₂)),
    hsep,hExt,hReach,d,hd,hcover⟩
  exact ⟨W,σ₁,σ₂,hσ₁,hσ₂,hσe,hI₁,hI₂⟩

set_option maxHeartbeats 1000000 in
/-- A normalized starting cross with one factor an annulus and the other
a ball tangent to the reference interface in the limit of small observation gap. -/
theorem startPlan_exists_with_roles (transposeFirst : Bool) (hn : 2 ≤ n) (I : Interface n) {L₁ L₂ : Op n}
    (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (heq : g₁ 0 = g₂ 0) (κ₁ κ₂ : E n → ℂ)
    (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹) :
    ∃ W : StartPlan (g₁ 0) (fderiv ℝ I.ρ 0), ∃ σ₁ σ₂ : ℝ,
      σ₁ ∈ Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Ioo (0 : ℝ) 1 ∧ 1 < σ₁ + σ₂ ∧
      (∀ᶠ p in smallScale n,
        Interp (if transposeFirst then (opAtScale L₁ p.1 p.2).appT else (opAtScale L₁ p.1 p.2).app)
          W.X.Ω₁ W.X.S₁ W.X.O₁ σ₁ ∧
        Interp (if !transposeFirst then (opAtScale L₂ p.1 p.2).appT else (opAtScale L₂ p.1 p.2).app)
          W.X.Ω₂ W.X.S₂ W.X.O₂ σ₂) := by
  let T₁ := fun p : E n × ℝ => if transposeFirst then (opAtScale L₁ p.1 p.2).appT
    else (opAtScale L₁ p.1 p.2).app
  let T₂ := fun p : E n × ℝ => if !transposeFirst then (opAtScale L₂ p.1 p.2).appT
    else (opAtScale L₂ p.1 p.2).app
  let Est (T : (E n × ℝ) → (E n → ℂ) → E n → ℂ) Ω S O σ :=
    ∀ᶠ p in smallScale n, Interp (T p) Ω S O σ
  have i₀ : Fin n := ⟨0, by omega⟩
  have hlocal : ∀ p φ, ContDiff ℝ ∞ φ → ∀ x ∉ tsupport φ, T₁ p φ x = 0 := by
    intro p φ hφ x hx
    cases transposeFirst
    · exact Cross.app_local _ (Cross.ev_zero_of_notMem hx)
    · exact Cross.appT_local _ (Cross.ev_zero_of_notMem hx)
  obtain ⟨W, σ₁, σ₂, hσ₁, hσ₂, hσ, hI₁, hI₂⟩ :=
    startPlan_exists_with_roles_of_interp hn I (hg₁.2 0 I.zero_mem) (Est T₁) (Est T₂)
      (fun hΩo hΩ hSo hSne hSΩ hK hKΩ =>
        interp_from_radial_balls T₁ (hg₁.2 0 I.zero_mem) hΩo hΩ hSo hSne hSΩ hK hKΩ hlocal
          (fun y a b c ha hab hbc _ =>
            scaled_radial_ball_interp i₀ h₁ I.zero_mem hg₁ κ₁ hpr₁ transposeFirst y ha hab hbc))
      (fun hOK hKΩ hSΩ hτ hτσ hσ hI => hI.mono fun _ h =>
        interp_output_mono hOK hKΩ (interp_lower_exponent hSΩ hτ hτσ hσ h))
      (fun a {a₀ a₁ a₂ b c₁ c₂ c} h0a h01 h12 h2b hb1 h12c h2c => by
        simpa only [Est, T₂, heq] using
          scaled_radial_interp i₀ h₂ I.zero_mem hg₂ κ₂ hpr₂ (!transposeFirst) a h0a h01 h12 h2b hb1 h12c h2c)
  exact ⟨W, σ₁, σ₂, hσ₁, hσ₂, hσ, hI₁.and hI₂⟩


theorem startPlan_exists (hn : 2 ≤ n) (I : Interface n) {L₁ L₂ : Op n}
    (h₁ : L₁.Admissible I.U) (h₂ : L₂.Admissible I.U)
    {g₁ g₂ : MetricField n} (hg₁ : SmoothElliptic I.U g₁) (hg₂ : SmoothElliptic I.U g₂)
    (heq : g₁ 0 = g₂ 0) (κ₁ κ₂ : E n → ℂ)
    (hpr₁ : ∀ x ∈ I.U, L₁.a x = κ₁ x • cplx (g₁ x)⁻¹)
    (hpr₂ : ∀ x ∈ I.U, L₂.a x = κ₂ x • cplx (g₂ x)⁻¹) :
    ∃ W : StartPlan (g₁ 0) (fderiv ℝ I.ρ 0), ∃ σ₁ σ₂ : ℝ,
      σ₁ ∈ Ioo (0 : ℝ) 1 ∧ σ₂ ∈ Ioo (0 : ℝ) 1 ∧ 1 < σ₁ + σ₂ ∧
      (∀ᶠ p in smallScale n,
        Interp (opAtScale L₁ p.1 p.2).appT W.X.Ω₁ W.X.S₁ W.X.O₁ σ₁ ∧
        Interp (opAtScale L₂ p.1 p.2).app W.X.Ω₂ W.X.S₂ W.X.O₂ σ₂) :=
  startPlan_exists_with_roles true hn I h₁ h₂ hg₁ hg₂ heq κ₁ κ₂ hpr₁ hpr₂

/-- The compact input cross remains strictly in the prescribed region when
the normalized exterior height is perturbed. -/
theorem StartPlan.exterior_stable (I : Interface n) {G : Matrix (Fin n) (Fin n) ℝ}
    (W : StartPlan G (fderiv ℝ I.ρ 0)) :
    ∀ᶠ p in 𝓝 ((0,0) : E n × ℝ), ∀ q ∈ W.support,
      min (heightAtScale I.ρ p.1 p.2 q.1) (heightAtScale I.ρ p.1 p.2 q.2) < 0 := by
  refine W.support_compact.eventually_forall_of_forall_eventually fun q hq => ?_
  have hmap₁ : Continuous (fun p : (E n × ℝ) × P n => (p.1,p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hmap₂ : Continuous (fun p : (E n × ℝ) × P n => (p.1,p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have h₁ := (heightAtScale_continuous_zero I.smooth 0 q.1).comp
    (x := ((0,0),q)) hmap₁.continuousAt
  have h₂ := (heightAtScale_continuous_zero I.smooth 0 q.2).comp
    (x := ((0,0),q)) hmap₂.continuousAt
  exact (h₁.min h₂).eventually_lt continuousAt_const (by simpa [heightAtScale] using W.exterior q hq)

end LocalCalderon.Thm21.Geom.C8
