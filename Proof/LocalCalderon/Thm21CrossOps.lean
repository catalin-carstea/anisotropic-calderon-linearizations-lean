module

public import Proof.LocalCalderon.Thm21Defs
import Mathlib

/-! Operator facts for `crossExtension` (TeX 2486–2541): the operators `L.appT` (in `x`) and
`L.app` (in `y`) are linear over constants, local, and send test functions (on the factor or on
the product) to bounded, a.e.-measurable functions supported in the support of the test. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Cross
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- Smooth test functions on `Ω`. -/
def TestFn (Ω : Set (E n)) (ψ : E n → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω

/-- Abstract properties of an operator acting on test functions of one variable. -/
structure GoodOp (T : (E n → ℂ) → E n → ℂ) (Ω : Set (E n)) : Prop where
  cmul : ∀ (c : ℂ) (v : E n → ℂ) (x : E n), T (fun z => c * v z) x = c * T v x
  meas : ∀ ψ, TestFn Ω ψ → AEStronglyMeasurable (T ψ) volume
  bdd : ∀ ψ, TestFn Ω ψ → ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (E n)), ‖T ψ x‖ ≤ C
  zero : ∀ ψ, TestFn Ω ψ → ∀ x ∉ tsupport ψ, T ψ x = 0

/-- The operator applied in the first variable to product test functions. -/
def GoodX (T : (E n → ℂ) → E n → ℂ) (Ω : Set (E n)) : Prop :=
  ∀ φ : P n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω ×ˢ univ →
    AEStronglyMeasurable (inX T φ) volume ∧ (∃ C : ℝ, ∀ᵐ p ∂(volume : Measure (P n)),
      ‖inX T φ p‖ ≤ C) ∧ ∀ p ∉ tsupport φ, inX T φ p = 0

/-- The operator applied in the second variable to product test functions. -/
def GoodY (T : (E n → ℂ) → E n → ℂ) (Ω : Set (E n)) : Prop :=
  ∀ φ : P n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ univ ×ˢ Ω →
    AEStronglyMeasurable (inY T φ) volume ∧ (∃ C : ℝ, ∀ᵐ p ∂(volume : Measure (P n)),
      ‖inY T φ p‖ ≤ C) ∧ ∀ p ∉ tsupport φ, inY T φ p = 0

/-! ### Generic calculus -/

theorem contDiff_of_tsub {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {O : Set X} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hs : tsupport f ⊆ O) : ContDiff ℝ ∞ f := by
  refine contDiff_of_contDiffOn_union_of_isOpen hf (t := (tsupport f)ᶜ)
    ((contDiffOn_const (c := (0 : F))).congr fun x hx => image_eq_zero_of_notMem_tsupport hx)
    ?_ hO (isClosed_tsupport f).isOpen_compl
  ext x; by_cases hx : x ∈ tsupport f
  · simp [hs hx]
  · simp [hx]

theorem continuous_of_tsub {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    {f : X → F} {O : Set X} (hO : IsOpen O) (hf : ContinuousOn f O) (hs : tsupport f ⊆ O) :
    Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ O
  · exact hf.continuousAt (hO.mem_nhds hx)
  · have hx' : x ∉ tsupport f := fun h => hx (hs h)
    have hev : f =ᶠ[𝓝 x] fun _ => (0 : F) := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx'] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    exact (continuousAt_const).congr hev.symm

/-- The product of a function smooth on `O` with a smooth function supported in `O`. -/
theorem contDiff_mul_of_tsub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A φ : X → ℂ} {O : Set X} (hO : IsOpen O) (hA : ContDiffOn ℝ ∞ A O) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ O) : ContDiff ℝ ∞ (fun z => A z * φ z) :=
  contDiff_of_tsub hO (hA.mul hφ.contDiffOn) ((tsupport_mul_subset_right).trans hs)

theorem fderiv_cmul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℂ) (f : X → ℂ)
    (x : X) : fderiv ℝ (fun z => c * f z) x = c • fderiv ℝ f x := by
  have h : (fun z => c * f z) = c • f := rfl
  rw [h, fderiv_const_smul_field]; rfl

theorem d1_cmul (c : ℂ) (f : E n → ℂ) (i : Fin n) (x : E n) :
    d1 (fun z => c * f z) i x = c * d1 f i x := by
  unfold d1; rw [fderiv_cmul]; rfl

theorem d2_cmul (c : ℂ) (f : E n → ℂ) (i k : Fin n) (x : E n) :
    d2 (fun z => c * f z) i k x = c * d2 f i k x := by
  unfold d2
  have h : (fun z => fderiv ℝ (fun z => c * f z) z (axis k)) =
      fun z => c * fderiv ℝ f z (axis k) := funext fun z => d1_cmul c f k z
  rw [h]; exact d1_cmul c _ i x

theorem appT_cmul (L : Op n) (c : ℂ) (v : E n → ℂ) (x : E n) :
    L.appT (fun z => c * v z) x = c * L.appT v x := by
  unfold Op.appT
  have h2 : ∀ i k, d2 (fun z => L.a z i k * (c * v z)) i k x =
      c * d2 (fun z => L.a z i k * v z) i k x := fun i k => by
    rw [← d2_cmul]; congr 1; funext z; ring
  have h1 : ∀ i, d1 (fun z => L.b z i * (c * v z)) i x = c * d1 (fun z => L.b z i * v z) i x :=
    fun i => by rw [← d1_cmul]; congr 1; funext z; ring
  simp only [h2, h1, ← Finset.mul_sum]
  ring

theorem app_cmul (L : Op n) (c : ℂ) (v : E n → ℂ) (x : E n) :
    L.app (fun z => c * v z) x = c * L.app v x := by
  have h1 : fderiv ℝ (fun z => c * v z) = c • fderiv ℝ v := by
    have h : (fun z => c * v z) = c • v := rfl
    rw [h, fderiv_const_smul_field]
  have h2 : fderiv ℝ (fderiv ℝ (fun z => c * v z)) = c • fderiv ℝ (fderiv ℝ v) := by
    rw [h1, fderiv_const_smul_field]
  unfold Op.app Op.jet
  rw [h2, h1]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  simp only [mul_left_comm _ c, ← Finset.mul_sum]
  ring

/-! ### Locality -/

theorem fderiv_eq_zero_of_ev {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {x : X}
    (h : ∀ᶠ z in 𝓝 x, f z = 0) : fderiv ℝ f x = 0 := by
  have : f =ᶠ[𝓝 x] fun _ => (0 : F) := h
  rw [this.fderiv_eq]; simp

theorem ev_fderiv_eq_zero {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X → F} {x : X}
    (h : ∀ᶠ z in 𝓝 x, f z = 0) : ∀ᶠ z in 𝓝 x, fderiv ℝ f z = 0 := by
  filter_upwards [h.eventually_nhds] with z hz
  exact fderiv_eq_zero_of_ev hz

theorem appT_local (L : Op n) {v : E n → ℂ} {x : E n} (h : ∀ᶠ z in 𝓝 x, v z = 0) :
    L.appT v x = 0 := by
  unfold Op.appT d2 d1
  have hm : ∀ B : E n → ℂ, ∀ᶠ z in 𝓝 x, B z * v z = 0 := fun B => by
    filter_upwards [h] with z hz; simp [hz]
  have e1 : ∀ i, fderiv ℝ (fun z => L.b z i * v z) x = 0 := fun i =>
    fderiv_eq_zero_of_ev (hm _)
  have e2 : ∀ i k, fderiv ℝ (fun z => fderiv ℝ (fun z => L.a z i k * v z) z (axis k)) x = 0 :=
    fun i k => fderiv_eq_zero_of_ev (by
      filter_upwards [ev_fderiv_eq_zero (hm (fun z => L.a z i k))] with z hz
      simp [hz])
  simp [e1, e2, h.self_of_nhds]

theorem app_local (L : Op n) {v : E n → ℂ} {x : E n} (h : ∀ᶠ z in 𝓝 x, v z = 0) :
    L.app v x = 0 := by
  unfold Op.app Op.jet
  have e1 : fderiv ℝ v x = 0 := fderiv_eq_zero_of_ev h
  have e2 : fderiv ℝ (fderiv ℝ v) x = 0 := fderiv_eq_zero_of_ev (ev_fderiv_eq_zero h)
  simp [e1, e2, h.self_of_nhds]

theorem ev_zero_of_notMem {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x : X}
    (hx : x ∉ tsupport f) : ∀ᶠ z in 𝓝 x, f z = 0 := by
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with z hz
  exact image_eq_zero_of_notMem_tsupport hz

/-- Slices of the product: off `tsupport φ`, the `x`-slice vanishes near `x`. -/
theorem ev_slice_x {φ : P n → ℂ} {p : P n} (hp : p ∉ tsupport φ) :
    ∀ᶠ z in 𝓝 p.1, φ (z, p.2) = 0 := by
  have hc : Continuous fun z : E n => (z, p.2) := continuous_id.prodMk continuous_const
  exact hc.continuousAt.eventually (ev_zero_of_notMem hp)

theorem ev_slice_y {φ : P n → ℂ} {p : P n} (hp : p ∉ tsupport φ) :
    ∀ᶠ z in 𝓝 p.2, φ (p.1, z) = 0 := by
  have hc : Continuous fun z : E n => (p.1, z) := continuous_const.prodMk continuous_id
  exact hc.continuousAt.eventually (ev_zero_of_notMem hp)

/-! ### Boundedness and measurability -/

theorem indicator_good {Ω : Set (E n)} {c : E n → ℂ} (hc : LInfLoc Ω c) {K : Set (E n)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    AEStronglyMeasurable (K.indicator c) volume ∧
      ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (E n)), ‖K.indicator c x‖ ≤ C := by
  have hm := hc K hKΩ hK
  refine ⟨(aestronglyMeasurable_indicator_iff hK.measurableSet).mpr hm.aestronglyMeasurable,
    (eLpNorm c ⊤ (volume.restrict K)).toReal, ?_⟩
  have h1 : ∀ᵐ x ∂(volume.restrict K), ‖c x‖ₑ ≤ eLpNorm c ⊤ (volume.restrict K) := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]; exact ae_le_eLpNormEssSup
  rw [ae_restrict_iff' hK.measurableSet] at h1
  filter_upwards [h1] with x hx
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK]
    have := hx hxK
    rw [← ofReal_norm] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hm.eLpNorm_ne_top).mp this
  · rw [indicator_of_notMem hxK, norm_zero]; exact ENNReal.toReal_nonneg

/-- Decomposition criterion: continuous part with compact support plus bounded measurable
multiple of a bounded function. -/
theorem good_of_decomp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f Q c' φ : X → ℂ}
    (hf : ∀ p, f p = Q p + c' p * φ p) (hQ : Continuous Q) (hQc : HasCompactSupport Q)
    (hc'm : AEStronglyMeasurable c' μ) {C : ℝ} (hc'b : ∀ᵐ p ∂μ, ‖c' p‖ ≤ C)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    AEStronglyMeasurable f μ ∧ ∃ C' : ℝ, ∀ᵐ p ∂μ, ‖f p‖ ≤ C' := by
  have hfe : f = fun p => Q p + c' p * φ p := funext hf
  obtain ⟨A, hA⟩ := hQ.bounded_above_of_compact_support hQc
  obtain ⟨B, hB⟩ := hφ.bounded_above_of_compact_support hφc
  refine ⟨hfe ▸ (hQ.aestronglyMeasurable.add (hc'm.mul hφ.aestronglyMeasurable)),
    A + C * B, ?_⟩
  filter_upwards [hc'b] with p hp
  rw [hf]
  calc ‖Q p + c' p * φ p‖ ≤ ‖Q p‖ + ‖c' p‖ * ‖φ p‖ := (norm_add_le _ _).trans
        (add_le_add le_rfl (norm_mul_le _ _))
    _ ≤ A + C * B := add_le_add (hA p) (mul_le_mul hp (hB p) (norm_nonneg _)
        ((norm_nonneg _).trans hp))

/-! ### Continuity of derivative terms -/

theorem continuous_d1 {F : E n → ℂ} (hF : ContDiff ℝ ∞ F) (i : Fin n) : Continuous (d1 F i) := by
  unfold d1
  exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_d2 {F : E n → ℂ} (hF : ContDiff ℝ ∞ F) (i k : Fin n) :
    Continuous (d2 F i k) := by
  unfold d2
  have h : ContDiff ℝ ∞ (fun z => fderiv ℝ F z (axis k)) :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

theorem contDiff_slice_fderiv_x {Φ : P n → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun p : P n => fderiv ℝ (fun z => Φ (z, p.2)) p.1) := by
  have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : P n) (z : E n) => Φ (z, p.2)) :=
    hΦ.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact hu.fderiv contDiff_fst (by simp)

theorem continuous_d1x {Φ : P n → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (i : Fin n) :
    Continuous (fun p : P n => d1 (fun z => Φ (z, p.2)) i p.1) := by
  unfold d1
  exact (contDiff_slice_fderiv_x hΦ).continuous.clm_apply continuous_const

theorem continuous_d2x {Φ : P n → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (i k : Fin n) :
    Continuous (fun p : P n => d2 (fun z => Φ (z, p.2)) i k p.1) := by
  unfold d2
  have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : P n) (z : E n) =>
      fderiv ℝ (fun z' => Φ (z', p.2)) z (axis k)) := by
    have h0 : ContDiff ℝ ∞ (Function.uncurry fun (q : P n × E n) (z' : E n) => Φ (z', q.1.2)) :=
      hΦ.comp (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))
    have h1 := (h0.fderiv contDiff_snd (n := ∞) (by simp)).clm_apply
      (contDiff_const (c := (axis k : E n)))
    exact h1
  exact ((hu.fderiv contDiff_fst (n := ∞) (by simp)).continuous).clm_apply continuous_const

theorem contDiff_slice_fderiv_y {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : P n => fderiv ℝ (fun y => φ (p.1, y)) p.2) := by
  have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : P n) (y : E n) => φ (p.1, y)) :=
    hφ.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hu.fderiv contDiff_snd (by simp)

theorem contDiff_slice_fderiv2_y {φ : P n → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun p : P n => fderiv ℝ (fderiv ℝ (fun y => φ (p.1, y))) p.2) := by
  have hu : ContDiff ℝ ∞ (Function.uncurry fun (p : P n) (y : E n) =>
      fderiv ℝ (fun y' => φ (p.1, y')) y) := by
    have h0 : ContDiff ℝ ∞ (Function.uncurry fun (q : P n × E n) (y' : E n) => φ (q.1.1, y')) :=
      hφ.comp ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk contDiff_snd)
    exact h0.fderiv contDiff_snd (n := ∞) (by simp)
  exact hu.fderiv contDiff_snd (n := ∞) (by simp)

/-! ### The operators are good -/

theorem goodOp_appT {L : Op n} {Ω : Set (E n)} (hL : L.Admissible Ω) (hΩ : IsOpen Ω) :
    GoodOp L.appT Ω := by
  obtain ⟨ha, hb, hc, -⟩ := hL
  refine ⟨appT_cmul L, ?_, ?_, ?_⟩
  rotate_right
  · intro ψ _ x hx; exact appT_local L (ev_zero_of_notMem hx)
  all_goals
    intro ψ hψ
    obtain ⟨hψs, hψc, hψΩ⟩ := hψ
    obtain ⟨hcm, C, hcb⟩ := indicator_good hc hψc hψΩ
    set Q : E n → ℂ := fun x => -(∑ i, ∑ k, d2 (fun z => L.a z i k * ψ z) i k x) -
      ∑ i, d1 (fun z => L.b z i * ψ z) i x
    have hf : ∀ x, L.appT ψ x = Q x + (tsupport ψ).indicator L.c x * ψ x := fun x => by
      by_cases hx : x ∈ tsupport ψ
      · simp only [Q, Op.appT, indicator_of_mem hx]
      · simp only [Q, Op.appT, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have hQ : Continuous Q := by
      refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        continuous_d2 (contDiff_mul_of_tsub hΩ (ha i k) hψs hψΩ) i k).neg.sub
        (continuous_finsetSum _ fun i _ => continuous_d1 (contDiff_mul_of_tsub hΩ (hb i) hψs hψΩ) i)
    have hQc : HasCompactSupport Q := by
      refine hψc.mono' fun x hx => ?_
      by_contra hxs
      apply hx
      have h1 := appT_local L (ev_zero_of_notMem hxs)
      rw [hf x, image_eq_zero_of_notMem_tsupport hxs, mul_zero, add_zero] at h1
      exact h1
    have := good_of_decomp hf hQ hQc hcm hcb hψs.continuous hψc
  · exact this.1
  · exact this.2

theorem goodOp_app {L : Op n} {Ω : Set (E n)} (hL : L.Admissible Ω) (hΩ : IsOpen Ω) :
    GoodOp L.app Ω := by
  obtain ⟨ha, hb, hc, -⟩ := hL
  refine ⟨app_cmul L, ?_, ?_, ?_⟩
  rotate_right
  · intro ψ _ x hx; exact app_local L (ev_zero_of_notMem hx)
  all_goals
    intro ψ hψ
    obtain ⟨hψs, hψc, hψΩ⟩ := hψ
    obtain ⟨hcm, C, hcb⟩ := indicator_good hc hψc hψΩ
    set Q : E n → ℂ := fun x => L.app ψ x - L.c x * ψ x
    have hf : ∀ x, L.app ψ x = Q x + (tsupport ψ).indicator L.c x * ψ x := fun x => by
      by_cases hx : x ∈ tsupport ψ
      · simp only [Q, indicator_of_mem hx]; ring
      · simp only [Q, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]; ring
    have hQe : Q = fun x => -(∑ i, ∑ k, L.a x i k * fderiv ℝ (fderiv ℝ ψ) x (axis i) (axis k)) +
        ∑ i, L.b x i * fderiv ℝ ψ x (axis i) := by
      funext x; simp only [Q, Op.app, Op.jet]; ring
    have hQs : Function.support Q ⊆ tsupport ψ := fun x hx => by
      by_contra hxs
      apply hx
      simp only [Q, app_local L (ev_zero_of_notMem hxs), image_eq_zero_of_notMem_tsupport hxs,
        mul_zero, sub_zero]
    have hQc : HasCompactSupport Q := hψc.mono' hQs
    have hQ : Continuous Q := by
      refine continuous_of_tsub hΩ ?_ ((closure_minimal hQs (isClosed_tsupport ψ)).trans hψΩ)
      rw [hQe]
      have h2 := hψs.continuous_fderiv (n := ∞) (by simp)
      have h3 := (hψs.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
      exact ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
        (ha i k).continuousOn.mul ((h3.clm_apply continuous_const).clm_apply
          continuous_const).continuousOn)).neg.add
        (continuousOn_finsetSum _ fun i _ => (hb i).continuousOn.mul
          (h2.clm_apply continuous_const).continuousOn)
    have := good_of_decomp hf hQ hQc hcm hcb hψs.continuous hψc
  · exact this.1
  · exact this.2

theorem goodX_appT {L : Op n} {Ω : Set (E n)} (hL : L.Admissible Ω) (hΩ : IsOpen Ω) :
    GoodX L.appT Ω := by
  obtain ⟨ha, hb, hc, -⟩ := hL
  intro φ hφs hφc hφΩ
  have hzero : ∀ p ∉ tsupport φ, inX L.appT φ p = 0 := fun p hp => appT_local L (ev_slice_x hp)
  refine ⟨?_, ?_, hzero⟩
  all_goals
    set K₁ : Set (E n) := Prod.fst '' tsupport φ
    have hK₁ : IsCompact K₁ := hφc.isCompact.image continuous_fst
    have hK₁Ω : K₁ ⊆ Ω := by rintro _ ⟨p, hp, rfl⟩; exact (hφΩ hp).1
    obtain ⟨hcm, C, hcb⟩ := indicator_good hc hK₁ hK₁Ω
    have hc'm : AEStronglyMeasurable (fun p : P n => K₁.indicator L.c p.1) volume := by
      rw [Measure.volume_eq_prod]; exact hcm.comp_fst
    have hc'b : ∀ᵐ p ∂(volume : Measure (P n)), ‖K₁.indicator L.c p.1‖ ≤ C := by
      rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae hcb
    set Q : P n → ℂ := fun p => -(∑ i, ∑ k, d2 (fun z => L.a z i k * φ (z, p.2)) i k p.1) -
      ∑ i, d1 (fun z => L.b z i * φ (z, p.2)) i p.1
    have hf : ∀ p, inX L.appT φ p = Q p + K₁.indicator L.c p.1 * φ p := fun p => by
      by_cases hp : p ∈ tsupport φ
      · simp only [Q, inX, Op.appT, Prod.mk.eta]
        rw [indicator_of_mem (show p.1 ∈ K₁ from mem_image_of_mem Prod.fst hp)]
      · simp only [Q, inX, Op.appT, image_eq_zero_of_notMem_tsupport hp, mul_zero]
    have hQ : Continuous Q := by
      have hsm : ∀ B : E n → ℂ, ContDiffOn ℝ ∞ B Ω →
          ContDiff ℝ ∞ (fun q : P n => B q.1 * φ q) := fun B hB =>
        contDiff_mul_of_tsub (hΩ.prod isOpen_univ)
          (hB.comp contDiff_fst.contDiffOn (fun q hq => hq.1)) hφs hφΩ
      exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        continuous_d2x (hsm _ (ha i k)) i k).neg.sub
        (continuous_finsetSum _ fun i _ => continuous_d1x (hsm _ (hb i)) i)
    have hQs : Function.support Q ⊆ tsupport φ := fun p hp => by
      by_contra hps
      apply hp
      have h1 := hzero p hps
      rw [hf p, image_eq_zero_of_notMem_tsupport hps, mul_zero, add_zero] at h1
      exact h1
    have := good_of_decomp hf hQ (hφc.mono' hQs) hc'm hc'b hφs.continuous hφc
  · exact this.1
  · exact this.2

theorem goodY_app {L : Op n} {Ω : Set (E n)} (hL : L.Admissible Ω) (hΩ : IsOpen Ω) :
    GoodY L.app Ω := by
  obtain ⟨ha, hb, hc, -⟩ := hL
  intro φ hφs hφc hφΩ
  have hzero : ∀ p ∉ tsupport φ, inY L.app φ p = 0 := fun p hp => app_local L (ev_slice_y hp)
  refine ⟨?_, ?_, hzero⟩
  all_goals
    set K₂ : Set (E n) := Prod.snd '' tsupport φ
    have hK₂ : IsCompact K₂ := hφc.isCompact.image continuous_snd
    have hK₂Ω : K₂ ⊆ Ω := by rintro _ ⟨p, hp, rfl⟩; exact (hφΩ hp).2
    obtain ⟨hcm, C, hcb⟩ := indicator_good hc hK₂ hK₂Ω
    have hc'm : AEStronglyMeasurable (fun p : P n => K₂.indicator L.c p.2) volume := by
      rw [Measure.volume_eq_prod]; exact hcm.comp_snd
    have hc'b : ∀ᵐ p ∂(volume : Measure (P n)), ‖K₂.indicator L.c p.2‖ ≤ C := by
      rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae hcb
    set Q : P n → ℂ := fun p => inY L.app φ p - L.c p.2 * φ p
    have hf : ∀ p, inY L.app φ p = Q p + K₂.indicator L.c p.2 * φ p := fun p => by
      by_cases hp : p ∈ tsupport φ
      · simp only [Q]
        rw [indicator_of_mem (show p.2 ∈ K₂ from mem_image_of_mem Prod.snd hp)]; ring
      · simp only [Q, image_eq_zero_of_notMem_tsupport hp, mul_zero]; ring
    have hQe : Q = fun p => -(∑ i, ∑ k, L.a p.2 i k *
        fderiv ℝ (fderiv ℝ (fun y => φ (p.1, y))) p.2 (axis i) (axis k)) +
        ∑ i, L.b p.2 i * fderiv ℝ (fun y => φ (p.1, y)) p.2 (axis i) := by
      funext p; simp only [Q, inY, Op.app, Op.jet]; ring
    have hQs : Function.support Q ⊆ tsupport φ := fun p hp => by
      by_contra hps
      apply hp
      simp only [Q, hzero p hps, image_eq_zero_of_notMem_tsupport hps, mul_zero, sub_zero]
    have hQ : Continuous Q := by
      refine continuous_of_tsub (isOpen_univ.prod hΩ) ?_
        ((closure_minimal hQs (isClosed_tsupport φ)).trans hφΩ)
      rw [hQe]
      have h2 := (contDiff_slice_fderiv_y hφs).continuous
      have h3 := (contDiff_slice_fderiv2_y hφs).continuous
      have hco : ∀ B : E n → ℂ, ContDiffOn ℝ ∞ B Ω →
          ContinuousOn (fun p : P n => B p.2) (univ ×ˢ Ω) := fun B hB =>
        hB.continuousOn.comp continuous_snd.continuousOn (fun p hp => hp.2)
      exact ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ =>
        (hco _ (ha i k)).mul ((h3.clm_apply continuous_const).clm_apply
          continuous_const).continuousOn)).neg.add
        (continuousOn_finsetSum _ fun i _ => (hco _ (hb i)).mul
          (h2.clm_apply continuous_const).continuousOn)
    have := good_of_decomp hf hQ (hφc.mono' hQs) hc'm hc'b hφs.continuous hφc
  · exact this.1
  · exact this.2

end LocalCalderon.Thm21.Cross
