module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.ENodeE5Geom
public import Proof.LocalCalderon.ENodeE5Holder
import Proof.LocalCalderon.ENodeGlueMetric
import Mathlib

/-! # E5: the annulus `2r < d < 3r`: size, measurability, Cauchy-Schwarz against `M2` -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter MeasureTheory Metric
open LocalCalderon.Thm21.Geom.CutReg
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- Points of the annulus are near `y`. -/
theorem ann_facts {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K) {w : E n} (hw : w ∈ C.ann m s y) :
    ‖w - y‖ ≤ EC n K * C.r m s y ∧ w ∈ (C.Ω : Set (E n)) ∧ C.r m s y ≤ 2 * C.r m s w := by
  have hr := BG.Collar_r_pos C (m := m) hs.1 y
  have hlt : C.ed w y < ENNReal.ofReal (4 * C.r m s y) :=
    hw.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨a, -, b, c⟩ := near_facts C hC hs hy h1 h2 hlt
  exact ⟨a, b, c⟩

theorem ann_measurable {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K) : MeasurableSet (C.ann m s y) := by
  have hyΩ : y ∈ (C.Ω : Set (E n)) := C.Y_sub_Ω hy
  have hcont : ContinuousOn (fun w => C.ed w y) (C.Ω : Set (E n)) := fun w hw => by
    have hc : ContinuousAt (fun q : P n => C.ed q.1 q.2) (w, y) :=
      C.enode_ed_continuousAt (p := (w, y)) hw hyΩ
    exact (ContinuousAt.comp (f := fun w : E n => (w, y)) hc
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hopen := hcont.isOpen_inter_preimage C.Ω.isOpen
    (isOpen_Ioo (a := ENNReal.ofReal (2 * C.r m s y)) (b := ENNReal.ofReal (3 * C.r m s y)))
  have : C.ann m s y = (C.Ω : Set (E n)) ∩ (fun w => C.ed w y) ⁻¹'
      Ioo (ENNReal.ofReal (2 * C.r m s y)) (ENNReal.ofReal (3 * C.r m s y)) := by
    ext w
    constructor
    · intro hw; exact ⟨(ann_facts C hC hs hy h1 h2 hw).2.1, hw⟩
    · intro hw; exact hw.2
  rw [this]; exact hopen.measurableSet

theorem ann_volume {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K) :
    volume (C.ann m s y) ≤
      ENNReal.ofReal ((EC n K * C.r m s y) ^ n) * volume (ball (0 : E n) 1) := by
  have hE := EC_pos (n := n) K
  have hr := BG.Collar_r_pos C (m := m) hs.1 y
  rw [← volume_closedBall_E y (by positivity)]
  exact measure_mono fun w hw => by
    simpa [mem_closedBall, dist_eq_norm] using (ann_facts C hC hs hy h1 h2 hw).1

/-- Cauchy-Schwarz on the annulus against `M2`. -/
theorem ann_hoelder {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K) (H : P n → ℂ) :
    ∫⁻ w in C.ann m s y, ‖H (w, y)‖ₑ ≤
      (ENNReal.ofReal ((EC n K * C.r m s y) ^ n) * volume (ball (0 : E n) 1)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (C.r m s y ^ 2) * C.M2 m s H y) ^ (1 / 2 : ℝ) := by
  have hr := BG.Collar_r_pos C (m := m) hs.1 y
  have hA := ann_measurable C hC hs hy h1 h2
  have h := lintegral_le_sqrt_mul volume (C.ann m s y) hA (fun w => ‖H (w, y)‖ₑ)
  have hM : ENNReal.ofReal (C.r m s y ^ 2) * C.M2 m s H y =
      ∫⁻ w in C.ann m s y, ‖H (w, y)‖ₑ ^ 2 := by
    unfold Collar.M2
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_mul]
    rfl
  rw [hM]
  refine h.trans ?_
  gcongr
  exact ann_volume C hC hs hy h1 h2

/-- The pairing bound (pair1) for a test function with bounded size and differential on the
annulus, in terms of `M2`. -/
theorem pair1_bound {K : ℕ → ℝ} {Kc : ℝ} (S : Setting n) (hStd : S.Std K Kc) {θ₀ : ℝ → ℝ}
    {m : ℕ} {s Cc : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) {H' R₁ R₂c : P n → ℂ}
    (hE : S.Errors θ₀ m s Cc H' R₁ R₂c) {y : E n} (hy : y ∈ S.C.Y)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K) {g : E n → ℂ}
    (hg : ContDiffOn ℝ 1 g (S.C.annWide m s y)) {a₀ a₁ : ℝ}
    (hg0 : ∀ w ∈ S.C.ann m s y, ‖g w‖ ≤ a₀) (hg1 : ∀ w ∈ S.C.ann m s y, ‖fderiv ℝ g w‖ ≤ a₁) :
    ‖∫ w, R₁ (w, y) * g w‖ₑ ≤ ENNReal.ofReal Cc *
      ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * a₀ + (S.C.r m s y)⁻¹ * a₁) *
      ((ENNReal.ofReal ((EC n K * S.C.r m s y) ^ n) * volume (ball (0 : E n) 1)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (S.C.r m s y ^ 2) * S.C.M2 m s H' y) ^ (1 / 2 : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hp1, -⟩ := hE
  have hC := hStd.bounded
  have hA := ann_measurable S.C hC hs hy h1 h2
  have hr := BG.Collar_r_pos S.C (m := m) hs.1 y
  have hpt : ∫⁻ w in S.C.ann m s y, ‖H' (w, y)‖ₑ *
        ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * ‖g w‖ + (S.C.r m s y)⁻¹ * ‖fderiv ℝ g w‖) ≤
      ∫⁻ w in S.C.ann m s y, ‖H' (w, y)‖ₑ *
        ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * a₀ + (S.C.r m s y)⁻¹ * a₁) := by
    refine setLIntegral_mono' hA fun w hw => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have := hg0 w hw
    have := hg1 w hw
    gcongr
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at hpt
  have hH := ann_hoelder S.C hC hs hy h1 h2 H'
  calc ‖∫ w, R₁ (w, y) * g w‖ₑ ≤ ENNReal.ofReal Cc * ∫⁻ w in S.C.ann m s y, ‖H' (w, y)‖ₑ *
        ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * ‖g w‖ + (S.C.r m s y)⁻¹ * ‖fderiv ℝ g w‖) :=
        hp1 y hy g hg
    _ ≤ ENNReal.ofReal Cc * ((∫⁻ w in S.C.ann m s y, ‖H' (w, y)‖ₑ) *
        ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * a₀ + (S.C.r m s y)⁻¹ * a₁)) :=
        mul_le_mul' le_rfl hpt
    _ = ENNReal.ofReal Cc * ENNReal.ofReal ((S.C.r m s y ^ 2)⁻¹ * a₀ + (S.C.r m s y)⁻¹ * a₁) *
        ∫⁻ w in S.C.ann m s y, ‖H' (w, y)‖ₑ := by ring
    _ ≤ _ := mul_le_mul' le_rfl hH

end LocalCalderon.Thm21.Geom.E5
