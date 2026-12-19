module
public import Proof.LocalCalderon.CutReg
public import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

/-! # E1 support: geometry of the cutoff `θ = θ₀(d/r)`

The band `e12Bd = {y ∈ Y°, 2r ≤ d ≤ 3r}`: off the band (inside `{y ∈ Y°}`) the cutoff is
locally constant; the band lies in the tube, away from the diagonal, and its parts over compact
sets of centres are compact. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

/-- The closed band `2r ≤ d ≤ 3r` over `Y°`. -/
def e12Bd (C : Collar n) (m : ℕ) (s : ℝ) : Set (P n) :=
  {p | p.2 ∈ interior C.Y ∧ ENNReal.ofReal (2 * C.r m s p.2) ≤ C.ed p.1 p.2 ∧
    C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2)}

/-- Centres in `Y°`. -/
def e12Z (C : Collar n) : Set (P n) := {p | p.2 ∈ interior C.Y}

theorem e12_Z_open (C : Collar n) : IsOpen (e12Z C) :=
  isOpen_interior.preimage continuous_snd

theorem e12_mem_Ω_of_ed_lt (C : Collar n) {x y : E n} (h : C.ed x y < ⊤) : x ∈ C.Ω := by
  by_contra hx
  rw [C.enode_ed_eq_top_of_not_mem x y hx] at h
  exact lt_irrefl _ h

theorem e12_far (C : Collar n) : ∃ Kc : Set (E n), IsCompact Kc ∧ Kc ⊆ C.Ω ∧
    ∀ y ∈ C.Y, ∀ x, C.ed x y < ENNReal.ofReal (2 * C.R) → x ∈ Kc := by
  obtain ⟨Kc, hK, hKΩ, hnear⟩ := C.near_collar
  refine ⟨Kc, hK, fun x hx => C.Ωc_sub (hKΩ hx), fun y hy x hxy => ?_⟩
  rw [C.enode_ed_symm] at hxy
  exact (hnear y hy x hxy).1

theorem e12_r_contAt (C : Collar n) (m : ℕ) (s : ℝ) {y : E n} (hy : y ∈ interior C.Y) :
    ContinuousAt (C.r m s) y :=
  (C.enode_r_continuousOn m s).continuousAt (mem_interior_iff_mem_nhds.1 hy)

theorem e12_d_eq (C : Collar n) (x y : E n) : C.d x y = (C.ed x y).toReal := rfl

theorem e12_ofReal_r_contAt (C : Collar n) (m : ℕ) (s : ℝ) (c : ℝ) {p : P n}
    (hp : p.2 ∈ interior C.Y) :
    ContinuousAt (fun q : P n => ENNReal.ofReal (c * C.r m s q.2)) p :=
  ENNReal.continuous_ofReal.continuousAt.comp
    ((continuousAt_const.mul (e12_r_contAt C m s hp)).comp continuous_snd.continuousAt)

theorem e12_lt_ev (C : Collar n) (m : ℕ) (s c : ℝ) {p : P n} (hp2 : p.2 ∈ interior C.Y)
    (hlt : C.ed p.1 p.2 < ENNReal.ofReal (c * C.r m s p.2)) :
    ∀ᶠ q in 𝓝 p, q.2 ∈ interior C.Y ∧ C.ed q.1 q.2 < ENNReal.ofReal (c * C.r m s q.2) := by
  have hx : p.1 ∈ C.Ω := e12_mem_Ω_of_ed_lt C (hlt.trans ENNReal.ofReal_lt_top)
  have hy : p.2 ∈ C.Ω := C.Y_sub_Ω (interior_subset hp2)
  filter_upwards [(C.enode_ed_continuousAt hx hy).eventually_lt
    (e12_ofReal_r_contAt C m s c hp2) hlt,
    (isOpen_interior.preimage continuous_snd).mem_nhds hp2] with q h1 h2
  exact ⟨h2, h1⟩

theorem e12_gt_ev (C : Collar n) (m : ℕ) (s : ℝ) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R)
    {p : P n} (hp2 : p.2 ∈ interior C.Y)
    (hgt : ENNReal.ofReal (3 * C.r m s p.2) < C.ed p.1 p.2) :
    ∀ᶠ q in 𝓝 p, q.2 ∈ interior C.Y ∧ ENNReal.ofReal (3 * C.r m s q.2) < C.ed q.1 q.2 := by
  have hZ : ∀ᶠ q in 𝓝 p, q.2 ∈ interior C.Y :=
    (isOpen_interior.preimage continuous_snd).mem_nhds hp2
  have hy : p.2 ∈ C.Ω := C.Y_sub_Ω (interior_subset hp2)
  by_cases hx : p.1 ∈ C.Ω
  · filter_upwards [(e12_ofReal_r_contAt C m s 3 hp2).eventually_lt
      (C.enode_ed_continuousAt hx hy) hgt, hZ] with q h1 h2
    exact ⟨h2, h1⟩
  · obtain ⟨Kc, hK, hKΩ, hfar⟩ := e12_far C
    have hpK : p.1 ∉ Kc := fun h => hx (hKΩ h)
    have hev : ∀ᶠ q in 𝓝 p, q.1 ∉ Kc :=
      continuous_fst.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds hpK)
    filter_upwards [hev, hZ] with q h1 h2
    refine ⟨h2, ?_⟩
    have hY : q.2 ∈ C.Y := interior_subset h2
    have h3 : ENNReal.ofReal (2 * C.R) ≤ C.ed q.1 q.2 :=
      not_lt.1 fun h => h1 (hfar q.2 hY q.1 h)
    refine lt_of_lt_of_le ?_ h3
    have := hsmall q.2 hY
    have hR := C.R_pos
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)

theorem e12_cut_zero {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) {p : P n} (h : C.ed p.1 p.2 < ENNReal.ofReal (2 * C.r m s p.2)) :
    C.cut θ₀ m s p = 0 := by
  have hr := CutReg.r_pos' C (m := m) hs p.2
  have hne : C.ed p.1 p.2 ≠ ⊤ := (h.trans ENNReal.ofReal_lt_top).ne
  rw [show p = (p.1, p.2) from rfl, CutReg.cut_eq hθ C hne hr]
  apply hθ.2.1
  have h1 : C.d p.1 p.2 < 2 * C.r m s p.2 := by
    have := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).2 h
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  rw [div_le_iff₀ hr]; linarith

theorem e12_cut_one {θ₀ : ℝ → ℝ} (C : Collar n) {m : ℕ} {s : ℝ} {p : P n}
    (h : ENNReal.ofReal (3 * C.r m s p.2) ≤ C.ed p.1 p.2) : C.cut θ₀ m s p = 1 := by
  unfold Collar.cut; rw [ite_eq_right_iff.2 fun h' => absurd h' (not_lt.2 h)]

/-- Off the band, inside `{y ∈ Y°}`, the cutoff is locally constant (`0` or `1`), and nearby
points are off the band as well. -/
theorem e12_cut_locConst {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {p : P n} (hp : p ∈ e12Z C)
    (hb : p ∉ e12Bd C m s) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ (C.cut θ₀ m s =ᶠ[𝓝 p] fun _ => c) ∧
      ∀ᶠ q in 𝓝 p, q ∉ e12Bd C m s := by
  have hp2 : p.2 ∈ interior C.Y := hp
  simp only [e12Bd, mem_ofPred_eq, not_and_or, not_le] at hb
  rcases hb with hb | hb | hb
  · exact absurd hp2 hb
  · refine ⟨0, Or.inl rfl, ?_, ?_⟩
    · filter_upwards [e12_lt_ev C m s 2 hp2 hb] with q hq
      exact e12_cut_zero hθ C hs hq.2
    · filter_upwards [e12_lt_ev C m s 2 hp2 hb] with q hq hq'
      exact not_le.2 hq.2 hq'.2.1
  · refine ⟨1, Or.inr rfl, ?_, ?_⟩
    · filter_upwards [e12_gt_ev C m s hsmall hp2 hb] with q hq
      exact e12_cut_one C hq.2.le
    · filter_upwards [e12_gt_ev C m s hsmall hp2 hb] with q hq hq'
      exact not_le.2 hq.2 hq'.2.2

theorem e12_Bd_props (C : Collar n) {m : ℕ} {s : ℝ} (hs : 0 < s)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {p : P n} (hp : p ∈ e12Bd C m s) :
    p ∈ C.Tube m s ∧ p.1 ∈ C.Ω ∧ p.2 ∈ C.Ω ∧ p.1 ≠ p.2 ∧
      C.ed p.1 p.2 < ENNReal.ofReal C.R := by
  obtain ⟨hp2, h2, h3⟩ := hp
  have hr := CutReg.r_pos' C (m := m) hs p.2
  have hY : p.2 ∈ C.Y := interior_subset hp2
  have hR := hsmall p.2 hY
  have hltR : C.ed p.1 p.2 < ENNReal.ofReal C.R :=
    h3.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hR)
  have hx : p.1 ∈ C.Ω := e12_mem_Ω_of_ed_lt C (hltR.trans ENNReal.ofReal_lt_top)
  have hy : p.2 ∈ C.Ω := C.Y_sub_Ω hY
  refine ⟨⟨hp2, hx, ?_, ?_⟩, hx, hy, ?_, hltR⟩
  · refine lt_of_lt_of_le ?_ h2
    refine (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · exact hltR.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith [C.R_pos]))
  · intro he
    have h0 : C.ed p.1 p.2 = 0 := by rw [he]; exact C.enode_ed_self hy
    rw [h0] at h2
    exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm h2 bot_le)) (by linarith)

/-- The band over a compact set of centres in `Y` is compact. -/
theorem e12_band_compact (C : Collar n) {m : ℕ} {s : ℝ}
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {Q : Set (E n)} (hQ : IsCompact Q)
    (hQY : Q ⊆ C.Y) :
    IsCompact {p : P n | p.2 ∈ Q ∧ ENNReal.ofReal (2 * C.r m s p.2) ≤ C.ed p.1 p.2 ∧
      C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2)} := by
  obtain ⟨Kc, hK, hKΩ, hfar⟩ := e12_far C
  let S : Set (P n) := Kc ×ˢ Q
  let f : P n → ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ := fun q =>
    (C.ed q.1 q.2, ENNReal.ofReal (2 * C.r m s q.2), ENNReal.ofReal (3 * C.r m s q.2))
  let t : Set (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) := {z | z.2.1 ≤ z.1 ∧ z.1 ≤ z.2.2}
  have ht : IsClosed t :=
    (isClosed_le continuous_snd.fst continuous_fst).inter
      (isClosed_le continuous_fst continuous_snd.snd)
  have hrc : ContinuousOn (fun q : P n => C.r m s q.2) S :=
    (C.enode_r_continuousOn m s).comp continuousOn_snd (fun q hq => hQY hq.2)
  have hf : ContinuousOn f S := by
    refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
    · intro q hq
      exact (C.enode_ed_continuousAt (hKΩ hq.1) (C.Y_sub_Ω (hQY hq.2))).continuousWithinAt
    · exact ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hrc)
    · exact ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hrc)
  have hcl := hf.preimage_isClosed_of_isClosed ((hK.prod hQ).isClosed) ht
  refine (hK.prod hQ).of_isClosed_subset ?_ ?_
  · convert hcl using 1
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, S, f, t, mem_prod]
    constructor
    · rintro ⟨hq, h2, h3⟩
      have hR := hsmall q.2 (hQY hq)
      refine ⟨⟨hfar q.2 (hQY hq) q.1 (h3.trans_lt ?_), hq⟩, h2, h3⟩
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2 (by linarith [C.R_pos])
    · rintro ⟨⟨-, hq⟩, h2, h3⟩
      exact ⟨hq, h2, h3⟩
  · rintro q ⟨hq, h2, h3⟩
    have hR := hsmall q.2 (hQY hq)
    refine ⟨hfar q.2 (hQY hq) q.1 (h3.trans_lt ?_), hq⟩
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [C.R_pos])).2 (by linarith [C.R_pos])

/-- The band meets every compact subset of `{y ∈ Y°}` in a compact set. -/
theorem e12_Bd_inter_compact (C : Collar n) {m : ℕ} {s : ℝ}
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {K : Set (P n)} (hK : IsCompact K)
    (hKZ : K ⊆ e12Z C) : IsCompact (e12Bd C m s ∩ K) := by
  have hQ : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hQY : Prod.snd '' K ⊆ C.Y := by
    rintro _ ⟨q, hq, rfl⟩; exact interior_subset (hKZ hq)
  convert (e12_band_compact C hsmall hQ hQY).inter_right hK.isClosed using 1
  ext q
  constructor
  · rintro ⟨⟨-, h2, h3⟩, hqK⟩
    exact ⟨⟨⟨q, hqK, rfl⟩, h2, h3⟩, hqK⟩
  · rintro ⟨⟨-, h2, h3⟩, hqK⟩
    exact ⟨⟨hKZ hqK, h2, h3⟩, hqK⟩

theorem e12_Bd_closure (θ₀ : ℝ → ℝ) (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) :
    closure (e12Bd C m s) ∩ e12Z C ⊆ e12Bd C m s := by
  rintro p ⟨hcl, hZ⟩
  by_contra hb
  obtain ⟨c, -, -, hev⟩ := e12_cut_locConst (θ₀ := θ₀) hθ C hs hsmall hZ hb
  exact (mem_closure_iff_frequently.1 hcl) hev

theorem e12_Bd_measurable (θ₀ : ℝ → ℝ) (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) :
    MeasurableSet (e12Bd C m s) := by
  have : e12Bd C m s = closure (e12Bd C m s) ∩ e12Z C :=
    Subset.antisymm (fun p hp => ⟨subset_closure hp, hp.1⟩) (e12_Bd_closure θ₀ hθ C hs hsmall)
  rw [this]
  exact isClosed_closure.measurableSet.inter (e12_Z_open C).measurableSet

/-- On the band but off the open annulus, the cutoff takes the value `0` or `1`. -/
theorem e12_cut_sphere {θ₀ : ℝ → ℝ} (hθ : IsStep θ₀) (C : Collar n) {m : ℕ} {s : ℝ}
    (hs : 0 < s) {p : P n} (hp : p ∈ e12Bd C m s) (hann : p.1 ∉ C.ann m s p.2) :
    C.cut θ₀ m s p = 0 ∨ C.cut θ₀ m s p = 1 := by
  obtain ⟨-, h2, h3⟩ := hp
  simp only [Collar.ann, mem_ofPred_eq, not_and_or, not_lt] at hann
  rcases hann with h | h
  · left
    have he : C.ed p.1 p.2 = ENNReal.ofReal (2 * C.r m s p.2) := le_antisymm h h2
    have hr := CutReg.r_pos' C (m := m) hs p.2
    have hne : C.ed p.1 p.2 ≠ ⊤ := by rw [he]; exact ENNReal.ofReal_ne_top
    rw [show p = (p.1, p.2) from rfl, CutReg.cut_eq hθ C hne hr]
    apply hθ.2.1
    have : C.d p.1 p.2 = 2 * C.r m s p.2 := by
      rw [e12_d_eq, he, ENNReal.toReal_ofReal (by positivity)]
    rw [this, mul_div_assoc, div_self hr.ne', mul_one]
  · right
    exact e12_cut_one C (le_antisymm h3 h ▸ le_rfl)

end LocalCalderon.Thm21.E12
