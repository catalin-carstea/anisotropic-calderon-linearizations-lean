module
public import Proof.LocalCalderon.ENodeDefs
public import Proof.LocalCalderon.CutRegGeom
import Proof.LocalCalderon.CutRegRadius
import Proof.LocalCalderon.CutRegScalar
import Proof.LocalCalderon.CollarBG
import Proof.LocalCalderon.CollarD4Euclid
import Proof.LocalCalderon.CollarD4Comp
import Mathlib

/-! # E5: geometry of the collar at scale `r`: Euclidean size of `ed`-balls, and `r` Lipschitz -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E5
open LocalCalderon.Thm21 LocalCalderon.Thm21.Geom Set Filter Metric
open LocalCalderon.Thm21.Geom.CutReg LocalCalderon.Thm21.Geom.D4Local
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

/-- `ed x y < 4 r` forces `‖x - y‖ ≤ EC r`. -/
theorem norm_le_of_ed_lt {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {x y : E n} {r : ℝ}
    (h : C.ed x y < ENNReal.ofReal (4 * r)) : ‖x - y‖ ≤ EC n K * r := by
  by_contra hlt
  exact absurd h (not_lt.mpr (ed_lower C hC (not_le.mp hlt)))

theorem seg_collar {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {y : E n} (hy : y ∈ C.Y)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ RhoE n K) :
    ∀ x ∈ Metric.ball y ρ, ∀ t ∈ Icc (0 : ℝ) 1, y + t • (x - y) ∈ (C.Ωc : Set (E n)) ∧
      |C.t (y + t • (x - y))| < 1 / 16 := by
  have hK := K0_pos C hC
  have hL := LamC_pos (n := n) K
  have hR : (K 0)⁻¹ ≤ C.R := hC.2.2.2.2.2.2.2.2.2.2.1
  have hup : ∀ x ∈ (C.Ω : Set (E n)), ∀ v : E n, gIn C.g x v v ≤ LamC n K * ‖v‖ ^ 2 :=
    fun x hx v => (g_two_sided C hC hx v).2
  have hlt : Real.sqrt (LamC n K) * ρ < 2 * C.R := by
    have h1 : Real.sqrt (LamC n K) * ρ ≤ (|K 0| + 1)⁻¹ := by
      calc Real.sqrt (LamC n K) * ρ ≤ Real.sqrt (LamC n K) * RhoE n K := by gcongr
        _ = (|K 0| + 1)⁻¹ := by
          have : 0 < Real.sqrt (LamC n K) := Real.sqrt_pos.mpr hL
          unfold RhoE; field_simp
    have h2 : (|K 0| + 1)⁻¹ < (K 0)⁻¹ := by
      apply inv_strictAnti₀ hK
      have := le_abs_self (K 0); linarith
    have h3 : 0 < (K 0)⁻¹ := inv_pos.mpr hK
    linarith
  intro x hx t ht
  have := euclid_ball_in_collar C hL hup hy hρ0 hlt x hx
  exact this.2.2 t ht

/-- `r` is Lipschitz with a constant that tends to `0` with `m`, on segments from `y ∈ Y`. -/
theorem r_lip {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y) {x : E n} (hx : ‖x - y‖ < RhoE n K) :
    |C.r m s x - C.r m s y| ≤ (m * BG.W0 ^ (m - 1) * |K 1|) * ‖x - y‖ := by
  have hρ := RhoE_pos (n := n) K
  have hseg := seg_collar C hC hy hρ le_rfl x (by simpa [dist_eq_norm] using hx)
  have hconv : Convex ℝ (segment ℝ y x) := convex_segment y x
  have hmem : ∀ z ∈ segment ℝ y x, z ∈ (C.Ωc : Set (E n)) ∧ C.t z ≤ 1 / 16 := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨τ, hτ, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := hseg τ hτ
    exact ⟨h1, (abs_lt.mp h2).2.le⟩
  have hbd : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ (C.r m s) z‖ ≤ m * BG.W0 ^ (m - 1) * |K 1| := by
    intro z hz
    obtain ⟨hzc, hzt⟩ := hmem z hz
    have hW0 := BG.W0_pos
    have hwle : wS s (C.t z) ≤ BG.W0 := BG.wS_le_W0 hs.1 hs.2 hzt
    have hwpos : 0 < wS s (C.t z) := RadiusAux.wS_pos s _ hs.1
    have ht : HasFDerivAt C.t (fderiv ℝ C.ψ z) z := by
      have hd : DifferentiableAt ℝ C.ψ z :=
        (C.ψ_smooth.differentiableOn (by simp)).differentiableAt (C.Ωc.isOpen.mem_nhds hzc)
      show HasFDerivAt (fun z => C.ψ z - C.t₀) _ z
      exact hd.hasFDerivAt.sub_const _
    have hg := ((hasDerivAt_wS' hs.1 (C.t z)).pow m)
    have hcomp := hg.comp_hasFDerivAt z ht
    have hr : C.r m s = (wS s ^ m) ∘ C.t := r_eq_comp C hs.1
    rw [hr, hcomp.fderiv]
    rw [norm_smul]
    have hK1 : ‖fderiv ℝ C.ψ z‖ ≤ |K 1| := by
      have := hC.2.2.1 1 z hzc
      rw [norm_iteratedFDeriv_one] at this
      exact this.trans (le_abs_self _)
    have hg1 : ‖(m : ℝ) * wS s (C.t z) ^ (m - 1) * gS s (C.t z)‖ ≤ m * BG.W0 ^ (m - 1) := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (pow_nonneg hwpos.le _), Real.norm_of_nonneg (gS_nonneg _ _)]
      have := gS_le_one s (C.t z)
      have h2 : wS s (C.t z) ^ (m - 1) ≤ BG.W0 ^ (m - 1) := pow_le_pow_left₀ hwpos.le hwle _
      calc (m : ℝ) * wS s (C.t z) ^ (m - 1) * gS s (C.t z)
          ≤ (m : ℝ) * BG.W0 ^ (m - 1) * 1 := by
            have := gS_nonneg s (C.t z); gcongr
        _ = _ := mul_one _
    exact mul_le_mul hg1 hK1 (norm_nonneg _) (by positivity)
  have hdiff : ∀ z ∈ segment ℝ y x, DifferentiableAt ℝ (C.r m s) z := fun z hz =>
    ((r_contDiffOn C hs.1).differentiableOn (by simp)).differentiableAt
      (C.Ωc.isOpen.mem_nhds (hmem z hz).1)
  have := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (left_mem_segment ℝ y x)
    (right_mem_segment ℝ y x)
  rw [Real.norm_eq_abs] at this
  simpa [norm_sub_rev, mul_comm, mul_assoc, mul_left_comm] using this

/-- Largeness of `m`: all the smallness conditions on `r ≤ W0^m` used by E5. -/
theorem exists_m0 (K : ℕ → ℝ) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
    ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2 ∧ EC n K * BG.W0 ^ m < RhoE n K ∧
      3 * BG.W0 ^ m * |K 0| < 2 ∧ BG.W0 ^ m ≤ 1 / 2 := by
  have hW0 := BG.W0_pos
  have hW1 := BG.W0_lt_one
  have hT : Tendsto (fun m : ℕ => (m : ℝ) * BG.W0 ^ m) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := BG.W0)
      (by rw [abs_of_pos hW0]; exact hW1)
  have hP : Tendsto (fun m : ℕ => BG.W0 ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hW0.le hW1
  have hE := EC_pos (n := n) K
  have hR := RhoE_pos (n := n) K
  set c : ℝ := |K 1| * EC n K / BG.W0 + 1 with hc
  have hcpos : 0 < c := by positivity
  have h1 := (hT.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 / c by positivity)))
  have h2 := (hP.eventually (gt_mem_nhds (show (0:ℝ) < RhoE n K / EC n K by positivity)))
  have h3 := (hP.eventually (gt_mem_nhds (show (0:ℝ) < 2 / (3 * (|K 0| + 1)) by positivity)))
  have h4 := (hP.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨max N 1, le_max_right _ _, fun m hm => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hN m (le_trans (le_max_left _ _) hm)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  have hpow : (m : ℝ) * BG.W0 ^ (m - 1) = (m : ℝ) * BG.W0 ^ m / BG.W0 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]; field_simp
  refine ⟨?_, ?_, ?_, a4.le⟩
  · rw [hpow]
    have : (m : ℝ) * BG.W0 ^ m * c < 1 / 2 := by rwa [lt_div_iff₀ hcpos] at a1
    have h5 : (m : ℝ) * BG.W0 ^ m / BG.W0 * |K 1| * EC n K =
        (m : ℝ) * BG.W0 ^ m * (|K 1| * EC n K / BG.W0) := by field_simp
    rw [h5]
    have h6 : 0 ≤ (m : ℝ) * BG.W0 ^ m := by positivity
    nlinarith [show c = |K 1| * EC n K / BG.W0 + 1 from hc]
  · rw [lt_div_iff₀ hE] at a2; linarith
  · rw [lt_div_iff₀ (by positivity)] at a3
    have := abs_nonneg (K 0)
    nlinarith

/-- Everything E5 needs about a point `x` with `ed x y < 4 r(y)`. -/
theorem near_facts {K : ℕ → ℝ} (C : Collar n) (hC : C.Bounded K) {m : ℕ} {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) {y : E n} (hy : y ∈ C.Y)
    (h1 : ((m : ℝ) * BG.W0 ^ (m - 1) * |K 1|) * EC n K ≤ 1 / 2)
    (h2 : EC n K * BG.W0 ^ m < RhoE n K) {x : E n}
    (hx : C.ed x y < ENNReal.ofReal (4 * C.r m s y)) :
    ‖x - y‖ ≤ EC n K * C.r m s y ∧ ‖x - y‖ < RhoE n K ∧ x ∈ (C.Ω : Set (E n)) ∧
      C.r m s y ≤ 2 * C.r m s x := by
  have hE := EC_pos (n := n) K
  have hrpos : 0 < C.r m s y := BG.Collar_r_pos C hs.1 y
  have hrW : C.r m s y ≤ BG.W0 ^ m := r_le_W0pow C hs hy
  have hn := norm_le_of_ed_lt C hC hx
  have hlt : ‖x - y‖ < RhoE n K :=
    lt_of_le_of_lt hn (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrW hE.le) h2)
  have hΩ : x ∈ (C.Ω : Set (E n)) := by
    have := ball_in_Omega C hC hy (RhoE_pos K) le_rfl x (by simpa [dist_eq_norm] using hlt) 1
      ⟨zero_le_one, le_rfl⟩
    simpa using this
  refine ⟨hn, hlt, hΩ, ?_⟩
  have hl := r_lip C hC (m := m) hs hy hlt
  have hε : (m * BG.W0 ^ (m - 1) * |K 1|) * ‖x - y‖ ≤ C.r m s y / 2 := by
    have h3 : (m * BG.W0 ^ (m - 1) * |K 1|) * ‖x - y‖ ≤
        (m * BG.W0 ^ (m - 1) * |K 1|) * (EC n K * C.r m s y) :=
      mul_le_mul_of_nonneg_left hn (by have := BG.W0_pos; positivity)
    calc _ ≤ _ := h3
      _ = ((m * BG.W0 ^ (m - 1) * |K 1|) * EC n K) * C.r m s y := by ring
      _ ≤ (1 / 2) * C.r m s y := mul_le_mul_of_nonneg_right h1 hrpos.le
      _ = _ := by ring
  have := (abs_le.mp (hl.trans hε)).1
  linarith

end LocalCalderon.Thm21.Geom.E5
