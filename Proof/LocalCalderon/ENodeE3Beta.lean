module
public import Proof.LocalCalderon.ENodeE3Slice
public import Proof.LocalCalderon.Thm21CrossOps
public import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! The `B`-term `B_y((1-θ)φ)` of the second error (E3): smoothness, support, bounds. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- `(1 - θ(x,y)) φ(y)`. -/
def e3F (C : Collar n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (φ : E n → ℂ) (p : P n) : ℂ :=
  (1 - (C.cut θ₀ m s p : ℂ)) * φ p.2

/-- The size of the coefficients of `B`. -/
def e3cn (c2 : E n → Matrix (Fin n) (Fin n) ℂ) (c1 : E n → Fin n → ℂ) (c0 : E n → ℂ)
    (y : E n) : ℝ :=
  (∑ i, ∑ k, ‖c2 y i k‖) + (∑ i, ‖c1 y i‖) + ‖c0 y‖

/-- The region where `e3F` lives. -/
def e3Z (C : Collar n) (m : ℕ) (s : ℝ) (D Q : Set (E n)) : Set (P n) :=
  (D ×ˢ Q) ∩ {p : P n | C.ed p.1 p.2 ≤ ENNReal.ofReal (3 * C.r m s p.2)}

theorem e3_cut_ne (C : Collar n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) {p : P n}
    (h : (1 - (C.cut θ₀ m s p : ℂ)) ≠ 0) : C.ed p.1 p.2 < ENNReal.ofReal (3 * C.r m s p.2) := by
  by_contra hc
  apply h
  unfold Collar.cut
  rw [if_neg hc]; simp

theorem e3F_support (C : Collar n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {Kc : Set (E n)}
    (hnear : ∀ y ∈ C.Y, ∀ x, C.ed y x < ENNReal.ofReal (2 * C.R) → x ∈ Kc)
    {φ : E n → ℂ} (hφY : tsupport φ ⊆ C.Y) {p : P n} (hp : e3F C θ₀ m s φ p ≠ 0) :
    p ∈ e3Z C m s Kc (tsupport φ) := by
  have h1 : (1 - (C.cut θ₀ m s p : ℂ)) ≠ 0 := left_ne_zero_of_mul hp
  have h2 : φ p.2 ≠ 0 := right_ne_zero_of_mul hp
  have hq : p.2 ∈ tsupport φ := subset_tsupport _ h2
  have hd := e3_cut_ne C θ₀ m s h1
  have hlt := e3_lt_two_R C m s hsmall (hφY hq) hd.le
  rw [C.enode_ed_symm] at hlt
  exact ⟨⟨hnear p.2 (hφY hq) p.1 hlt, hq⟩, hd.le⟩

theorem e3F_tsupport (C : Collar n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hsmall : ∀ y ∈ C.Y, 3 * C.r m s y < C.R) {Kc : Set (E n)} (hKc : IsCompact Kc)
    (hKcΩ : Kc ⊆ C.Ω)
    (hnear : ∀ y ∈ C.Y, ∀ x, C.ed y x < ENNReal.ofReal (2 * C.R) → x ∈ Kc)
    {φ : E n → ℂ} (hφc : HasCompactSupport φ) (hφY : tsupport φ ⊆ C.Y) :
    IsCompact (e3Z C m s Kc (tsupport φ)) ∧ tsupport (e3F C θ₀ m s φ) ⊆ e3Z C m s Kc (tsupport φ) := by
  have hZ : IsCompact (e3Z C m s Kc (tsupport φ)) := e3_Z_compact C m s hKc hKcΩ hφc hφY
  exact ⟨hZ, closure_minimal (fun p hp => e3F_support C θ₀ m s hsmall hnear hφY hp) hZ.isClosed⟩

theorem e3F_contDiff (C : Collar n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hcut : ContDiffOn ℝ ∞ (C.cut θ₀ m s) {p : P n | p.2 ∈ interior C.Y})
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφY : tsupport φ ⊆ interior C.Y) :
    ContDiff ℝ ∞ (e3F C θ₀ m s φ) := by
  have hO : IsOpen {p : P n | p.2 ∈ interior C.Y} := isOpen_interior.preimage continuous_snd
  have hA : ContDiffOn ℝ ∞ (fun p : P n => 1 - (C.cut θ₀ m s p : ℂ)) {p : P n | p.2 ∈ interior C.Y} :=
    contDiffOn_const.sub (Complex.ofRealCLM.contDiff.comp_contDiffOn hcut)
  have hs : tsupport (fun p : P n => φ p.2) ⊆ {p : P n | p.2 ∈ interior C.Y} := by
    refine closure_minimal (fun p hp => ?_) ((isClosed_tsupport φ).preimage continuous_snd)
      |>.trans (fun p hp => hφY hp)
    exact subset_tsupport _ hp
  exact Cross.contDiff_mul_of_tsub hO hA (hφ.comp contDiff_snd) hs

/-- `B` applied in `y` to `(1-θ(x,·)) φ`. -/
def e3β (S : Setting n) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ) (φ : E n → ℂ) (p : P n) : ℂ :=
  S.B (fun y' => e3F S.C θ₀ m s φ (p.1, y')) p.2

/-- Generic: a continuous function vanishing off a compact set is bounded. -/
theorem e3_bdd_of_vanish {X : Type*} [TopologicalSpace X] [R1Space X] {f : X → ℝ} (hf : Continuous f)
    {Z : Set X} (hZ : IsCompact Z) (h0 : ∀ p ∉ Z, f p = 0) : ∃ M, ∀ p, f p ≤ M := by
  have hc : HasCompactSupport f := HasCompactSupport.intro hZ h0
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  exact ⟨M, fun p => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hM p))⟩

theorem e3_beta_smooth (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R) {Kc : Set (E n)} (hKc : IsCompact Kc)
    (hKcΩ : Kc ⊆ S.C.Ω)
    (hnear : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ Kc)
    {φ : E n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφY : tsupport φ ⊆ interior S.C.Y) :
    (∀ p ∉ e3Z S.C m s Kc (tsupport φ), e3β S θ₀ m s φ p = 0) ∧
    (∃ M, 0 ≤ M ∧ ∀ p, ‖e3β S θ₀ m s φ p‖ ≤ M * e3cn c2 c1 c0 p.2) ∧
    AEStronglyMeasurable (e3β S θ₀ m s φ) volume := by
  set F := e3F S.C θ₀ m s φ with hFdef
  have hF : ContDiff ℝ ∞ F := e3F_contDiff S.C θ₀ m s hcut hφ hφY
  obtain ⟨hZ, hFZ⟩ := e3F_tsupport S.C θ₀ m s hsmall hKc hKcΩ hnear hφc
    (hφY.trans interior_subset)
  set Z := e3Z S.C m s Kc (tsupport φ)
  have hsl : ∀ x : E n, ContDiff ℝ ∞ (fun y => F (x, y)) := fun x =>
    hF.comp (contDiff_const.prodMk contDiff_id)
  set D1 : P n → Fin n → ℂ := fun p i => d1 (fun y => F (p.1, y)) i p.2
  set D2 : P n → Fin n → Fin n → ℂ := fun p i k => d2 (fun y => F (p.1, y)) i k p.2
  have hform : ∀ p, e3β S θ₀ m s φ p =
      -(∑ i, ∑ k, c2 p.2 i k * D2 p i k) + ∑ i, c1 p.2 i * D1 p i + c0 p.2 * F p := by
    intro p
    exact hB.1 _ (hsl p.1) p.2
  have hD1c : ∀ i, Continuous fun p => D1 p i := fun i =>
    (Cross.contDiff_slice_fderiv_y hF).continuous.clm_apply continuous_const
  have hD2e : ∀ p i k, D2 p i k =
      fderiv ℝ (fderiv ℝ (fun y => F (p.1, y))) p.2 (axis i) (axis k) := fun p i k =>
    PU.d2_eq_fderiv ((hsl p.1).contDiffAt.of_le (by simp)) i k
  have hD2c : ∀ i k, Continuous fun p => D2 p i k := fun i k => by
    simp_rw [hD2e]
    exact ((Cross.contDiff_slice_fderiv2_y hF).continuous.clm_apply continuous_const).clm_apply
      continuous_const
  have hvan : ∀ p ∉ Z, D1 p = 0 ∧ D2 p = 0 ∧ F p = 0 := by
    intro p hp
    have hp' : p ∉ tsupport F := fun h => hp (hFZ h)
    have hev : (fun y => F (p.1, y)) =ᶠ[𝓝 p.2] 0 := Cross.ev_slice_y hp'
    refine ⟨funext fun i => PU.d1_eq_zero_of_eventuallyEq hev i,
      funext fun i => funext fun k => PU.d2_eq_zero_of_eventuallyEq hev i k,
      image_eq_zero_of_notMem_tsupport hp'⟩
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hvan p hp
    rw [hform p, h1, h2, h3]; simp
  · set N : P n → ℝ := fun p => (∑ i, ∑ k, ‖D2 p i k‖) + (∑ i, ‖D1 p i‖) + ‖F p‖
    have hN : Continuous N :=
      ((continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun k _ =>
          (hD2c i k).norm).add
        (continuous_finsetSum Finset.univ fun i _ => (hD1c i).norm)).add hF.continuous.norm
    obtain ⟨M, hM⟩ := e3_bdd_of_vanish hN hZ fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hvan p hp
      simp [N, h1, h2, h3]
    have hM0 : 0 ≤ M := (show 0 ≤ N 0 by positivity).trans (hM 0)
    refine ⟨M, hM0, fun p => ?_⟩
    have hb2 : ∀ i k, ‖D2 p i k‖ ≤ M := fun i k => by
      refine le_trans ?_ (hM p)
      have h1 : ‖D2 p i k‖ ≤ ∑ k', ‖D2 p i k'‖ :=
        Finset.single_le_sum (f := fun k' => ‖D2 p i k'‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ k)
      have h2 : ∑ k', ‖D2 p i k'‖ ≤ ∑ i', ∑ k', ‖D2 p i' k'‖ :=
        Finset.single_le_sum (f := fun i' => ∑ k', ‖D2 p i' k'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have : 0 ≤ (∑ i, ‖D1 p i‖) + ‖F p‖ := by positivity
      simp only [N]; linarith
    have hb1 : ∀ i, ‖D1 p i‖ ≤ M := fun i => by
      refine le_trans ?_ (hM p)
      have h1 : ‖D1 p i‖ ≤ ∑ i', ‖D1 p i'‖ :=
        Finset.single_le_sum (f := fun i' => ‖D1 p i'‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
      have : 0 ≤ ∑ i, ∑ k, ‖D2 p i k‖ := by positivity
      have : 0 ≤ ‖F p‖ := norm_nonneg _
      simp only [N]; linarith
    have hb0 : ‖F p‖ ≤ M := by
      refine le_trans ?_ (hM p)
      have : 0 ≤ ∑ i, ∑ k, ‖D2 p i k‖ := by positivity
      have : 0 ≤ ∑ i, ‖D1 p i‖ := by positivity
      simp only [N]; linarith
    rw [hform p]
    calc ‖-(∑ i, ∑ k, c2 p.2 i k * D2 p i k) + ∑ i, c1 p.2 i * D1 p i + c0 p.2 * F p‖
        ≤ (∑ i, ∑ k, ‖c2 p.2 i k‖ * M) + (∑ i, ‖c1 p.2 i‖ * M) + ‖c0 p.2‖ * M := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ ?_)) ?_)
          · rw [norm_neg]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb2 i k) (norm_nonneg _)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb1 i) (norm_nonneg _)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb0 (norm_nonneg _)
      _ = M * e3cn c2 c1 c0 p.2 := by
          simp only [e3cn, ← Finset.sum_mul]; ring
  · set Q := tsupport φ
    have hQ : IsCompact Q := hφc
    have hQΩ : Q ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hφY hy))
    have hind : ∀ {c : E n → ℂ}, L2Loc (S.C.Ω : Set (E n)) c →
        AEStronglyMeasurable (fun p : P n => Q.indicator c p.2) volume := by
      intro c hc
      have h1 : AEStronglyMeasurable (Q.indicator c) volume :=
        (aestronglyMeasurable_indicator_iff hQ.measurableSet).2
          (hc Q hQΩ hQ).aestronglyMeasurable
      rw [Measure.volume_eq_prod]
      exact h1.comp_snd
    have heq : e3β S θ₀ m s φ = fun p =>
        -(∑ i, ∑ k, Q.indicator (fun y => c2 y i k) p.2 * D2 p i k) +
          ∑ i, Q.indicator (fun y => c1 y i) p.2 * D1 p i + Q.indicator c0 p.2 * F p := by
      funext p
      rw [hform p]
      by_cases hq : p.2 ∈ Q
      · simp only [indicator_of_mem hq]
      · have hp : p ∉ Z := fun h => hq h.1.2
        obtain ⟨h1, h2, h3⟩ := hvan p hp
        simp [h1, h2, h3, indicator_of_notMem hq]
    rw [heq]
    refine AEStronglyMeasurable.add (AEStronglyMeasurable.add ?_ ?_) ?_
    · refine AEStronglyMeasurable.neg ?_
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      exact (hind (hB.2.1 i k)).mul (hD2c i k).aestronglyMeasurable
    · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      exact (hind (hB.2.2.1 i)).mul (hD1c i).aestronglyMeasurable
    · exact (hind hB.2.2.2.1).mul hF.continuous.aestronglyMeasurable

theorem e3_B_cmul (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {g : E n → ℂ}
    (hg : ContDiff ℝ ∞ g) (c : ℂ) (y : E n) : S.B (fun z => c * g z) y = c * S.B g y := by
  rw [hB.1 _ (contDiff_const.mul hg), hB.1 _ hg]
  simp only [Cross.d1_cmul, Cross.d2_cmul, Finset.mul_sum, mul_add, mul_neg]
  congr 1; congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- In the multiplication case, the multiplier is the zeroth order coefficient. -/
theorem e3_b0_eq (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 b0 : E n → ℂ} (hB : S.BForm c2 c1 c0)
    (hmul : ∀ φ y, S.B φ y = b0 y * φ y) (y : E n) : b0 y = c0 y := by
  have h1 := hB.1 (fun _ => (1 : ℂ)) contDiff_const y
  rw [hmul] at h1
  have hd1 : ∀ i, d1 (fun _ : E n => (1 : ℂ)) i y = 0 := fun i => by simp [d1]
  have hd2 : ∀ i k, d2 (fun _ : E n => (1 : ℂ)) i k y = 0 := fun i k => by simp [d2]
  simpa [hd1, hd2] using h1

theorem e3_beta_mul (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 b0 : E n → ℂ} (hB : S.BForm c2 c1 c0)
    (hmul : ∀ φ y, S.B φ y = b0 y * φ y) (θ₀ : ℝ → ℝ) (m : ℕ) (s : ℝ)
    (hcut : ContDiffOn ℝ ∞ (S.C.cut θ₀ m s) {p : P n | p.2 ∈ interior S.C.Y})
    (hsmall : ∀ y ∈ S.C.Y, 3 * S.C.r m s y < S.C.R) {Kc : Set (E n)} (hKc : IsCompact Kc)
    (hKcΩ : Kc ⊆ S.C.Ω)
    (hnear : ∀ y ∈ S.C.Y, ∀ x, S.C.ed y x < ENNReal.ofReal (2 * S.C.R) → x ∈ Kc)
    {φ : E n → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφY : tsupport φ ⊆ interior S.C.Y) :
    (∀ p ∉ e3Z S.C m s Kc (tsupport φ), e3β S θ₀ m s φ p = 0) ∧
    (∃ M, 0 ≤ M ∧ ∀ p, ‖e3β S θ₀ m s φ p‖ ≤ M * e3cn c2 c1 c0 p.2) ∧
    AEStronglyMeasurable (e3β S θ₀ m s φ) volume := by
  set F := e3F S.C θ₀ m s φ with hFdef
  obtain ⟨hZ, hFZ⟩ := e3F_tsupport S.C θ₀ m s hsmall hKc hKcΩ hnear hφc
    (hφY.trans interior_subset)
  set Z := e3Z S.C m s Kc (tsupport φ)
  have hO : IsOpen {p : P n | p.2 ∈ interior S.C.Y} := isOpen_interior.preimage continuous_snd
  have hF : Continuous F := by
    refine Cross.continuous_of_tsub hO ?_ (hFZ.trans fun p hp => hφY hp.1.2)
    exact (continuousOn_const.sub (Complex.continuous_ofReal.comp_continuousOn hcut.continuousOn)).mul
      (hφ.comp continuous_snd).continuousOn
  have hform : ∀ p, e3β S θ₀ m s φ p = c0 p.2 * F p := fun p => by
    simp only [e3β]; rw [hmul, e3_b0_eq S hB hmul]
  have hvan : ∀ p ∉ Z, F p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport fun h => hp (hFZ h)
  refine ⟨fun p hp => by rw [hform, hvan p hp, mul_zero], ?_, ?_⟩
  · obtain ⟨M, hM⟩ := e3_bdd_of_vanish hF.norm hZ fun p hp => by simp [hvan p hp]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine ⟨M, hM0, fun p => ?_⟩
    rw [hform, norm_mul]
    have h1 : ‖c0 p.2‖ ≤ e3cn c2 c1 c0 p.2 := by
      simp only [e3cn]
      have : 0 ≤ ∑ i, ∑ k, ‖c2 p.2 i k‖ := by positivity
      have : 0 ≤ ∑ i, ‖c1 p.2 i‖ := by positivity
      linarith
    calc ‖c0 p.2‖ * ‖F p‖ ≤ e3cn c2 c1 c0 p.2 * M :=
          mul_le_mul h1 (hM p) (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = M * e3cn c2 c1 c0 p.2 := mul_comm _ _
  · set Q := tsupport φ
    have hQ : IsCompact Q := hφc
    have hQΩ : Q ⊆ S.C.Ω := fun y hy => S.C.Y_sub_Ω (interior_subset (hφY hy))
    have h1 : AEStronglyMeasurable (Q.indicator c0) volume :=
      (aestronglyMeasurable_indicator_iff hQ.measurableSet).2
        (hB.2.2.2.1 Q hQΩ hQ).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : P n => Q.indicator c0 p.2) volume := by
      rw [Measure.volume_eq_prod]; exact h1.comp_snd
    have heq : e3β S θ₀ m s φ = fun p => Q.indicator c0 p.2 * F p := by
      funext p; rw [hform]
      by_cases hq : p.2 ∈ Q
      · rw [indicator_of_mem hq]
      · rw [hvan p fun h => hq h.1.2, mul_zero, mul_zero]
    rw [heq]; exact h2.mul hF.aestronglyMeasurable

end LocalCalderon.Thm21.Geom
