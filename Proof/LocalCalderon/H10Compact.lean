module

public import Proof.LocalCalderon.H10Assembly
public import Proof.LocalCalderon.H10Forward
import Mathlib

/-! # Compactness of the value map

Rellich compactness on `M` makes the value map `H → L²(M)` a compact operator. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace LocalCalderon
open Set MeasureTheory Filter
open scoped ContDiff Manifold Topology ENNReal

-- Adapted from Mathlib/Topology/Sequences.lean, `IsSeqCompact.totallyBounded` (Mathlib)
/-- A set in which every sequence has a convergent subsequence is totally bounded.
Adapted from `IsSeqCompact.totallyBounded` (Mathlib). -/
theorem totallyBounded_of_seq {X : Type*} [UniformSpace X] {s : Set X}
    (h : ∀ u : ℕ → X, (∀ n, u n ∈ s) →
      ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a)) :
    TotallyBounded s := by
  intro V V_in
  contrapose! h
  obtain ⟨u, u_in, hu⟩ :
      ∃ u : ℕ → X, (∀ n, u n ∈ s) ∧ ∀ n m, m < n → u n ∉ SetRel.ball V (u m) := by
    simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at h
    simpa only [forall_and, forall_mem_image, not_and] using! seq_of_forall_finite_exists h
  refine ⟨u, u_in, fun x φ hφ huφ => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ p q, p ≥ N → q ≥ N → (u (φ p), u (φ q)) ∈ V :=
    huφ.cauchySeq.mem_entourage V_in
  exact hu (φ <| N + 1) (φ N) (hφ <| Nat.lt_add_one N) (hN (N + 1) N N.le_succ le_rfl)

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

local notation "J" => 𝓡∂ (m + 1)

namespace FinAtlas

variable (𝒜 : FinAtlas (m + 1) M) {μ : Measure M} [IsFiniteMeasure μ]

/-- The Rellich energy of an element of `H` is controlled by its norm. -/
theorem lintegral_energy_le (g : Metric (m + 1) M) {Λ : ℝ} (hΛ : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ)
    (a : Lp (Jet (m + 1)) 2 μ) :
    ∫⁻ x, ENNReal.ofReal (‖uOf a x‖ ^ 2 + formNormSq g (𝒜.DuOf a) x) ∂μ ≤
      ENNReal.ofReal (1 + ((m + 1 : ℕ) : ℝ) * Λ) * ENNReal.ofReal (‖a‖ ^ 2) := by
  have hN : ∀ x : M, 0 ≤ ((m + 1 : ℕ) : ℝ) * Λ := fun x =>
    mul_nonneg (Nat.cast_nonneg _) (le_trans (abs_nonneg _) (hΛ x 0 0))
  have hpt : ∀ x, ‖uOf a x‖ ^ 2 + formNormSq g (𝒜.DuOf a) x ≤
      (1 + ((m + 1 : ℕ) : ℝ) * Λ) * ‖a x‖ ^ 2 := by
    intro x
    rw [formNormSq_eq_fns]
    have h2 := fns_le g (𝒜.sel x) (𝒜.sel_source x) (fun i j => hΛ x i j) (𝒜.DuOf a x)
    have hr : ∀ j, 𝒜.DuOf a x (fr (𝒜.sel x) x j) = a x (some j) := fun j =>
      recon_fr _ (𝒜.sel_source x) _ j
    simp only [hr] at h2
    rw [norm_sq_jet]
    have hs : 0 ≤ ∑ j : Fin (m + 1), ‖a x (some j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : uOf a x = a x none := rfl
    rw [this]
    nlinarith [sq_nonneg ‖a x none‖, mul_nonneg (hN x) (sq_nonneg ‖a x none‖)]
  rw [L2_norm_sq, ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
    (Eventually.of_forall fun x => sq_nonneg _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (by linarith [hN x])]
  exact ENNReal.ofReal_le_ofReal (hpt x)

/-- **Compactness of the value map**, from Rellich compactness on `M`. -/
theorem isCompactOperator_KH {g : Metric (m + 1) M} (hμ : MetricVolume g μ)
    (hR : ManifoldRellich g μ) {Λ : ℝ} (hΛ : ∀ x i j, |𝒜.Gm g x i j| ≤ Λ) :
    IsCompactOperator (KH 𝒜 μ) := by
  refine (isCompactOperator_iff_image_ball_subset_compact (KH 𝒜 μ).toLinearMap one_pos).2
    ⟨closure (KH 𝒜 μ '' Metric.ball 0 1), ?_, subset_closure⟩
  refine (totallyBounded_of_seq ?_).closure.isCompact_of_isClosed isClosed_closure
  intro u hu
  choose a ha hau using hu
  set B : ℝ := 1 + ((m + 1 : ℕ) : ℝ) * Λ
  have hbd : ∀ k, ∫⁻ x, ENNReal.ofReal (‖uOf (a k : Lp (Jet (m + 1)) 2 μ) x‖ ^ 2 +
      formNormSq g (𝒜.DuOf (a k : Lp (Jet (m + 1)) 2 μ)) x) ∂μ ≤ ENNReal.ofReal B := by
    intro k
    refine (𝒜.lintegral_energy_le g hΛ _).trans ?_
    have hk : ‖(a k : Lp (Jet (m + 1)) 2 μ)‖ < 1 := by
      have := ha k
      rw [Metric.mem_ball, dist_zero_right] at this
      rwa [Submodule.norm_coe]
    have h1 : ENNReal.ofReal (‖(a k : Lp (Jet (m + 1)) 2 μ)‖ ^ 2) ≤ 1 := by
      rw [ENNReal.ofReal_le_one]
      nlinarith [norm_nonneg (a k : Lp (Jet (m + 1)) 2 μ)]
    calc _ ≤ ENNReal.ofReal B * 1 := mul_le_mul' le_rfl h1
      _ = _ := mul_one _
  obtain ⟨φ, hφ, v, hv, hconv⟩ := hR (fun k => uOf (a k : Lp (Jet (m + 1)) 2 μ))
    (fun k => 𝒜.DuOf (a k : Lp (Jet (m + 1)) 2 μ)) (ENNReal.ofReal B) ENNReal.ofReal_ne_top
    (fun k => 𝒜.h1Zero_of_mem_H hμ hΛ (a k).2) hbd
  refine ⟨hv.toLp v, φ, hφ, ?_⟩
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine hconv.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [coeFn_KH (a (φ k)), hv.coeFn_toLp] with x hx hx'
  simp only [Function.comp_apply, Pi.sub_apply, ← hau (φ k), hx, hx']

end FinAtlas

end LocalCalderon
