module

public import Proof.LocalCalderon.CollarD5Dual
public import Proof.LocalCalderon.CollarCurvMetricEnt
import Proof.LocalCalderon.CollarCurvMetric
import Proof.LocalCalderon.CollarD4Comp
import Mathlib

/-! Uniform coordinate bounds for the second connection correction. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set Filter LocalCalderon.Thm21 PG D1 D4Local
open scoped ContDiff Topology
variable {n : ℕ}

/-- The radii on the compact collar tend to zero uniformly in the positive slice parameter. -/
theorem radius_small_at_Y {δ : ℝ} (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n) y, y ∈ C.Y → C.r m s y < δ := by
  have hc := tendsto_pow_atTop_nhds_zero_of_lt_one BG.W0_pos.le BG.W0_lt_one
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hc.eventually (gt_mem_nhds hδ))
  refine ⟨m₀, fun m hm s hs C y hy => ?_⟩
  have hw := BG.wS_le_W0 hs.1 hs.2 (t_le_of_mem_Y C hy)
  have hp := RadiusAux.wS_pos s (C.t y) hs.1
  have hr : C.r m s y ≤ BG.W0 ^ m := by
    simpa only [Collar.r, rS, hs.1.ne', ite_false] using pow_le_pow_left₀ hp.le hw m
  exact hr.trans_lt (hm₀ m hm)

private theorem h_posDef (C : Collar n) (m : ℕ) {s : ℝ} (hs : 0 < s)
    (j : Fin 2) {y : E n} (hy : y ∈ C.Ω) : (C.h m s j y).PosDef :=
  (cc_gam_posDef C j hy).smul (inv_pos.mpr (pow_pos (cc_r_pos C m hs y) 2))

/-- The two second-factor directions in the mixed test have coordinate size
bounded by the collar radius. -/
theorem second_direction_bounds (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      C.MetricBound C₀ m s → ∀ p : P n, p.2 ∈ C.Y → ∀ {f : P n → ℝ}, DifferentiableAt ℝ f p →
      let h := C.h m s 0
      let k := C.h m s 1
      let q := ry f p
      gInner h p.2 (grF h p.2 q) (grF h p.2 q) = 1 →
      ∀ v : Fin n → ℝ, gInner k p.2 v v = gInner k p.2 (aF k p.2 q) (aF k p.2 q) →
      ∀ i, |v i| ≤ Real.sqrt (2 * ccΛ K) * C.r m s p.2 := by
  let B := (n : ℝ) ^ 2 * |C₀| * ccBK K
  let δ := (2 * (|B| + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith [abs_nonneg B]
  obtain ⟨m₀, hm₀⟩ := radius_small_at_Y (n := n) hδ
  refine ⟨m₀, fun m hm s hs C hC hMB p hy f hf => ?_⟩
  dsimp only
  intro he v hv i
  have hyc := ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  have hyΩ := C.Ωc_sub hyc
  let h := C.h m s 0
  let k := C.h m s 1
  let r := C.r m s p.2
  let q := ry f p
  have hr : 0 < r := cc_r_pos C m hs.1 _
  have hΛ := cc_Λ_pos C hC hyΩ
  have hBK : 0 ≤ ccBK K := (abs_nonneg _).trans ((cc_collar_jet C hC hyΩ 0).2.2.1 i i)
  have hq (j : Fin n) : |q j| ≤ Real.sqrt (ccBK K) * r⁻¹ := ry_entry_bound C hC hs.1 hyc hf he j
  have hΔ0 (j l : Fin n) : |((C.gam 1 p.2)⁻¹ - (C.gam 0 p.2)⁻¹) j l| ≤ |C₀| * r ^ 2 :=
    ((hMB p.2 hy j l).1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hdiff (j l : Fin n) : |((k p.2)⁻¹ - (h p.2)⁻¹) j l| ≤ |C₀| * r ^ 4 := by
    have h' := cc_D_entry C hC (m := m) hs.1 hyc hΔ0 j l
    convert h' using 1; ring
  let q₂ := gInner k p.2 (grF k p.2 q) (grF k p.2 q)
  have herr := dual_norm_entry_error (h_posDef C m hs.1 0 hyΩ) (h_posDef C m hs.1 1 hyΩ) q hq hdiff
  rw [show gInner (C.h m s 0) p.2 (grF (C.h m s 0) p.2 q) (grF (C.h m s 0) p.2 q) = 1 from he] at herr
  change |q₂ - 1| ≤ (n : ℝ) ^ 2 * (|C₀| * r ^ 4 * (Real.sqrt (ccBK K) * r⁻¹) ^ 2) at herr
  rw [mul_pow, Real.sq_sqrt hBK] at herr
  have herr' : |q₂ - 1| ≤ B * r ^ 2 := by
    convert herr using 1
    dsimp only [B]
    field_simp [hr.ne']
  have hrδ := hm₀ m hm s hs C p.2 hy
  have hr1 : r ≤ 1 := hrδ.le.trans hδ1
  have hBr : B * r ^ 2 ≤ 1 / 2 := by
    calc
      B * r ^ 2 ≤ |B| * r ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ (|B| + 1) * r := by
        calc
          _ ≤ |B| * r := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
          _ ≤ _ := by gcongr; linarith
      _ ≤ (|B| + 1) * δ := mul_le_mul_of_nonneg_left hrδ.le (by positivity)
      _ = 1 / 2 := by dsimp [δ]; field_simp
  have hq₂ : 1 / 2 ≤ q₂ := by linarith [(abs_le.mp (herr'.trans hBr)).1]
  have hvlen : gInner k p.2 v v ≤ 2 := by
    have hqne := gradient_components_nonzero he
    rw [hv, gInner_aF (h_posDef C m hs.1 1 hyΩ) hqne, dot_aF (h_posDef C m hs.1 1 hyΩ) hqne, mul_one]
    change q₂⁻¹ ≤ 2
    have H : q₂⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).2 hq₂
    norm_num at H
    exact H
  let V : E n := WithLp.toLp 2 v
  have hco : (r ^ 2 * ccΛ K)⁻¹ * ‖V‖ ^ 2 ≤ 2 :=
    (h_coercive C hC m hs.1 1 hyΩ V).trans hvlen
  have hnorm : ‖V‖ ^ 2 ≤ 2 * ccΛ K * r ^ 2 := by
    have M : 0 < r ^ 2 * ccΛ K := by positivity
    have hco' := (div_le_iff₀ M).1 (by simpa only [inv_mul_eq_div] using hco)
    convert hco' using 1; ring
  have hh := Real.sqrt_le_sqrt hnorm
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le] at hh
  exact (PiLp.norm_apply_le V i).trans hh

/-- The coordinate connection difference carries two powers of the radius. -/
theorem second_connection_entries (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ m ≥ 2, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (C : Collar n), C.Bounded K →
      C.MetricBound C₀ m s → ∀ y ∈ C.Y, ∀ i j l,
      |christoffel (C.h m s 1) y i j l - christoffel (C.h m s 0) y i j l| ≤
        B * C.r m s y ^ 2 * (1 + C.β m s y) := by
  obtain ⟨A, hA⟩ := jet_bound (n := n) K 1 le_rfl
  let B := ccΓd n K |C₀| |A|
  refine ⟨|B|, abs_nonneg _, fun m hm s hs C hC hM y hy i j l => ?_⟩
  let r := C.r m s y
  let β := C.β m s y
  have hr := cc_r_pos C m hs.1 y
  have hβ := D4Local.beta_pos_Y C (m := m) (by omega) hs hy
  have hyc := ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  have ht := t_le_of_mem_Y C hy
  have hu (a b : Fin n) : |((C.gam 1 y)⁻¹ - (C.gam 0 y)⁻¹) a b| ≤ |C₀| * r ^ 2 :=
    ((hM y hy a b).1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hu' (a b : Fin n) :
      ‖fderiv ℝ (fun x => ((C.gam 1 x)⁻¹ - (C.gam 0 x)⁻¹) a b) y‖ ≤ |C₀| * r ^ 2 :=
    ((hM y hy a b).2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hv (a : Fin n) : |d1 (C.vr m s) a y| ≤ |A| * β := by
    have H := hA m hm s hs C hC y hyc ht
    rw [pow_one] at H
    exact ((cc_abs_d1_le_one _ y a).trans H).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hβ.le)
  have hBK : 0 ≤ ccBK K := (abs_nonneg _).trans ((cc_collar_jet C hC (C.Ωc_sub hyc) 0).2.2.1 i i)
  have hentry := cc_Γdiff_entry C hC (m := m) hs.1 hyc
    (u := |C₀| * r ^ 2) (β1 := |A| * β) hu hu' hv i j l
  refine hentry.trans ?_
  let L := ccΓd n K |C₀| 0
  let J := ccΓd n K |C₀| |A| - L
  have hL : 0 ≤ L := by dsimp [L, ccΓd, ccDd]; positivity
  have hJ : 0 ≤ J := by
    have e : J =
        (n : ℝ) * (n * (ccBK K * |C₀| * ccBK K)) * (n * (ccBK K * |A|)) +
          ccBK K * (n * (|C₀| * |A|)) := by dsimp [J, L, ccΓd, ccDd]; ring
    rw [e]
    positivity
  have e : ccΓd n K (|C₀| * r ^ 2) (|A| * β) = r ^ 2 * (L + J * β) := by
    dsimp [L, J, ccΓd, ccDd]
    ring
  rw [e]
  have hB : L + J = B := by dsimp [B, J]; ring
  have hineq : L + J * β ≤ |B| * (1 + β) := calc
    _ ≤ (L + J) * (1 + β) := by nlinarith [mul_nonneg hL hβ.le]
    _ ≤ _ := by rw [hB]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  calc
    _ ≤ r ^ 2 * (|B| * (1 + β)) := mul_le_mul_of_nonneg_left hineq (sq_nonneg _)
    _ = _ := by ring

/-- Uniform error in the mixed quadratic form on the admissible second directions. -/
theorem second_connection_error (K : ℕ → ℝ) (C₀ : ℝ) :
    ∃ B ≥ (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ (C : Collar n), C.Bounded K → C.MetricBound C₀ m s →
      ∀ p : P n, p.2 ∈ C.Y → ∀ {f : P n → ℝ}, DifferentiableAt ℝ f p →
      let h := C.h m s 0
      let k := C.h m s 1
      let q := ry f p
      gInner h p.2 (grF h p.2 q) (grF h p.2 q) = 1 →
      ∀ u v : Fin n → ℝ, gInner k p.2 v v = gInner k p.2 (aF k p.2 q) (aF k p.2 q) →
        QF h h f p u v - QF h k f p u v ≤ B * C.r m s p.2 ^ 3 * (1 + C.β m s p.2) := by
  obtain ⟨A, hA, hΓ⟩ := second_connection_entries (n := n) K C₀
  obtain ⟨m₀, hv⟩ := second_direction_bounds (n := n) K C₀
  let D := Real.sqrt (ccBK K)
  let E := Real.sqrt (2 * ccΛ K)
  refine ⟨(n : ℝ) ^ 3 * (A * D * E ^ 2), by positivity, 2 + m₀, ?_⟩
  intro m hm s hs C hC hM p hy f hf
  dsimp only
  intro he u v hlen
  let r := C.r m s p.2
  let β := C.β m s p.2
  have hr : 0 < r := cc_r_pos C m hs.1 _
  have hyc := ((C.Y_def ▸ hy) : _ ∧ _ ∧ _).1
  have hq (l : Fin n) : |ry f p l| ≤ D * r⁻¹ := ry_entry_bound C hC hs.1 hyc hf he l
  have hv' (i : Fin n) : |v i| ≤ E * r := hv m (by omega) s hs C hC hM p hy hf he v hlen i
  have ht (i j l : Fin n) :
      |(christoffel (C.h m s 1) p.2 l i j - christoffel (C.h m s 0) p.2 l i j) * ry f p l| ≤
        A * D * r * (1 + β) := by
    have H := cc_abs_mul_le (hΓ m (by omega) s hs C hC hM p.2 hy l i j) (hq l)
    convert H using 1
    field_simp [hr.ne']
    rfl
  have ht' (i j : Fin n) :
      |(∑ l, (christoffel (C.h m s 1) p.2 l i j - christoffel (C.h m s 0) p.2 l i j) *
        ry f p l) * v i * v j| ≤ (n : ℝ) * (A * D * E ^ 2) * r ^ 3 * (1 + β) := by
    have H := cc_abs_mul_le (cc_abs_mul_le (cc_abs_sum_le (ht i j)) (hv' i)) (hv' j)
    convert H using 1
    ring
  rw [QF_second_connection]
  refine (le_abs_self _).trans ((cc_abs_sum_le fun i => cc_abs_sum_le (ht' i)).trans ?_)
  ring_nf
  exact le_rfl

end LocalCalderon.Thm21.Geom
