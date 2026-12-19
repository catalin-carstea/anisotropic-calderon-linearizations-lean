module

public import Proof.LocalCalderon.Thm21CarlemanSmooth
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Pointwise gain: from strict pseudoconvexity in the `a`-picture on a compact set `K'`
(`hstr`) to the hypotheses `hgradE`, `hzeroE` of `carleman_smooth_weight`, with a smooth `μ`.

Uses the Finsler-type compactness argument. -/

@[expose] public section

noncomputable section
open MeasureTheory Metric Filter Topology
open scoped ContDiff
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace LocalCalderon.Carleman

variable {d : ℕ}

/-- A smooth substitute for `t ↦ t⁻¹`, equal to it on `[n₀, ∞)`. -/
def rinv (n₀ t : ℝ) : ℝ := Real.smoothTransition ((2 * t - n₀) / n₀) / t

theorem contDiff_rinv {n₀ : ℝ} (hn₀ : 0 < n₀) : ContDiff ℝ ∞ (rinv n₀) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have h1 : Set.Iio (n₀ / 2) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by linarith)
    have : rinv n₀ =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [h1] with s hs
      simp only [rinv]
      rw [Real.smoothTransition.zero_of_nonpos, zero_div]
      rw [div_nonpos_iff]
      right
      exact ⟨by simp only [Set.mem_Iio] at hs; linarith, hn₀.le⟩
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => (2 * s - n₀) / n₀) t := by fun_prop
    exact (Real.smoothTransition.contDiff.contDiffAt.comp t h1).div contDiffAt_id ht

theorem rinv_eq {n₀ t : ℝ} (hn₀ : 0 < n₀) (ht : n₀ ≤ t) : rinv n₀ t = t⁻¹ := by
  have : 1 ≤ (2 * t - n₀) / n₀ := by
    rw [le_div_iff₀ hn₀]; linarith
  simp [rinv, Real.smoothTransition.one_of_one_le this]

/-- The homogeneous strictness form. -/
def Ht (a : Fin d → Fin d → E d → ℝ) (ψ : E d → ℝ) (x : E d) (ξ : Fin d → ℝ) : ℝ :=
  2 * Pf a ψ x * quad a x ξ + Nf a ψ x * E1 a ψ x ξ

/-- Linear form `S`. -/
def Sl (a : Fin d → Fin d → E d → ℝ) (ψ : E d → ℝ) (x : E d) (ξ : Fin d → ℝ) : ℝ :=
  ∑ j, bv a ψ j x * ξ j

theorem quad_hom' (a : Fin d → Fin d → E d → ℝ) (x : E d) (t : ℝ) (ξ : Fin d → ℝ) :
    quad a x (t • ξ) = t ^ 2 * quad a x ξ := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem E1_hom (a : Fin d → Fin d → E d → ℝ) (ψ : E d → ℝ) (x : E d) (t : ℝ)
    (ξ : Fin d → ℝ) : E1 a ψ x (t • ξ) = t ^ 2 * E1 a ψ x ξ := by
  have h₁ : (∑ i, ∑ j, ∑ k, a i k x * (t * ξ k) * pd i (bv a ψ j) x * (t * ξ j)) =
      t ^ 2 * ∑ i, ∑ j, ∑ k, a i k x * ξ k * pd i (bv a ψ j) x * ξ j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  have h₂ : (∑ j, bv a ψ j x * ∑ i, ∑ k, pd j (a i k) x * (t * ξ i) * (t * ξ k)) =
      t ^ 2 * ∑ j, bv a ψ j x * ∑ i, ∑ k, pd j (a i k) x * ξ i * ξ k := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => by ring
  simp only [E1, Pi.smul_apply, smul_eq_mul, h₁, h₂]
  ring

theorem Sl_hom (a : Fin d → Fin d → E d → ℝ) (ψ : E d → ℝ) (x : E d) (t : ℝ)
    (ξ : Fin d → ℝ) : Sl a ψ x (t • ξ) = t * Sl a ψ x ξ := by
  simp only [Sl, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

section
variable {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k)) {ψ : E d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
include ha hψ

theorem continuous_E1 : Continuous (fun p : E d × (Fin d → ℝ) => E1 a ψ p.1 p.2) := by
  have hbc : ∀ j, ContDiff ℝ ∞ (bv a ψ j) := contDiff_bv ha hψ
  have : ∀ i j, Continuous (pd i (bv a ψ j)) := fun i j => (contDiff_pd (hbc j)).continuous
  have : ∀ i j k, Continuous (pd j (a i k)) := fun i j k => (contDiff_pd (ha i k)).continuous
  have : ∀ j, Continuous (bv a ψ j) := fun j => (hbc j).continuous
  simp only [E1]; fun_prop

theorem continuous_Ht : Continuous (fun p : E d × (Fin d → ℝ) => Ht a ψ p.1 p.2) := by
  have h1 := continuous_E1 ha hψ
  have h2 : Continuous (Pf a ψ) := by
    have hbc : ∀ j, ContDiff ℝ ∞ (bv a ψ j) := contDiff_bv ha hψ
    have hNc := contDiff_Nf ha hψ
    have : ∀ j, Continuous (bv a ψ j) := fun j => (hbc j).continuous
    have : ∀ j, Continuous (pd j (Nf a ψ)) := fun j => (contDiff_pd hNc).continuous
    unfold Pf; fun_prop
  have h3 : Continuous (Nf a ψ) := (contDiff_Nf ha hψ).continuous
  have : ∀ i k, Continuous (a i k) := fun i k => (ha i k).continuous
  simp only [Ht, quad]; fun_prop

theorem continuous_Sl : Continuous (fun p : E d × (Fin d → ℝ) => Sl a ψ p.1 p.2) := by
  have : ∀ j, Continuous (bv a ψ j) := fun j => (contDiff_bv ha hψ j).continuous
  simp only [Sl]; fun_prop

/-- Finsler-type step: positivity of `Ht` on `{S = 0}` gives coercivity of `Ht + n S²`. -/
theorem finsler {K : Set (E d)} (hK : IsCompact K)
    (hstr : ∀ x ∈ K, ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Sl a ψ x ξ = 0 → 0 < Ht a ψ x ξ) :
    ∃ n : ℕ, ∃ α > 0, ∀ x ∈ K, ∀ ξ, α * ‖ξ‖ ^ 2 ≤ Ht a ψ x ξ + n * Sl a ψ x ξ ^ 2 := by
  set s : Set (E d × (Fin d → ℝ)) := K ×ˢ sphere (0 : Fin d → ℝ) 1 with hs
  have hsc : IsCompact s := hK.prod (isCompact_sphere _ _)
  let t : ℕ → Set (E d × (Fin d → ℝ)) :=
    fun n => {p | Ht a ψ p.1 p.2 + n * Sl a ψ p.1 p.2 ^ 2 ≤ 0}
  have htc : ∀ n, IsClosed (t n) := fun n => by
    have h1 := continuous_Ht ha hψ
    have h2 := continuous_Sl ha hψ
    exact isClosed_le (by fun_prop) continuous_const
  have hdir : Directed (· ⊇ ·) t := by
    intro m n
    refine ⟨max m n, fun p hp => ?_, fun p hp => ?_⟩
    · simp only [t, Set.mem_setOf_eq] at hp ⊢
      have : (m : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_left m n
      nlinarith [sq_nonneg (Sl a ψ p.1 p.2)]
    · simp only [t, Set.mem_setOf_eq] at hp ⊢
      have : (n : ℝ) ≤ (max m n : ℕ) := by exact_mod_cast le_max_right m n
      nlinarith [sq_nonneg (Sl a ψ p.1 p.2)]
  have hdisj : Disjoint s (⋂ n, t n) := by
    rw [Set.disjoint_left]
    rintro ⟨x, ξ⟩ hp hall
    rw [Set.mem_iInter] at hall
    have hξ : ξ ≠ 0 := by
      rintro rfl
      simp [hs] at hp
    have hS : Sl a ψ x ξ = 0 := by
      by_contra hne
      have hpos : 0 < Sl a ψ x ξ ^ 2 := by positivity
      obtain ⟨n, hn⟩ := exists_nat_gt (|Ht a ψ x ξ| / Sl a ψ x ξ ^ 2)
      have h1 := hall n
      simp only [t, Set.mem_setOf_eq] at h1
      have h2 : |Ht a ψ x ξ| < n * Sl a ψ x ξ ^ 2 := by
        rwa [div_lt_iff₀ hpos] at hn
      linarith [neg_abs_le (Ht a ψ x ξ)]
    have := hstr x hp.1 ξ hξ hS
    have h1 := hall 0
    simp only [t, Set.mem_setOf_eq, Nat.cast_zero, zero_mul, add_zero] at h1
    linarith
  haveI : Nonempty ℕ := ⟨0⟩
  obtain ⟨n, hn⟩ := hsc.elim_directed_family_closed t htc hdisj hdir
  have hhom : ∀ x (r : ℝ) ξ, (Ht a ψ x (r • ξ) + n * Sl a ψ x (r • ξ) ^ 2) =
      r ^ 2 * (Ht a ψ x ξ + n * Sl a ψ x ξ ^ 2) := by
    intro x r ξ
    simp only [Ht, quad_hom', E1_hom, Sl_hom]
    ring
  have hpos : ∀ x ∈ K, ∀ ξ : Fin d → ℝ, ξ ≠ 0 → 0 < Ht a ψ x ξ + n * Sl a ψ x ξ ^ 2 := by
    intro x hx ξ hξ
    have hn' : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
    have hu : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : Fin d → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn']
    have h1 := Set.disjoint_left.1 hn (show (x, ‖ξ‖⁻¹ • ξ) ∈ s from ⟨hx, hu⟩)
    simp only [t, Set.mem_setOf_eq, not_le] at h1
    have h2 := hhom x ‖ξ‖ (‖ξ‖⁻¹ • ξ)
    rw [smul_smul, mul_inv_cancel₀ hn', one_smul] at h2
    rw [h2]
    positivity
  obtain ⟨α, hα, hαK⟩ := quad_lower hK (fun x ξ => Ht a ψ x ξ + n * Sl a ψ x ξ ^ 2)
    (by
      have h1 := continuous_Ht ha hψ
      have h2 := continuous_Sl ha hψ
      fun_prop) (fun x r ξ => hhom x r ξ) hpos
  exact ⟨n, α, hα, hαK⟩

end

section
variable {a : Fin d → Fin d → E d → ℝ} (ha : ∀ i k, ContDiff ℝ ∞ (a i k)) {ψ : E d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ)
include ha hψ

/-- Pointwise gain on a compact set of strictness, with a smooth multiplier `μ`. -/
theorem pointwise_gain {K : Set (E d)} (hK : IsCompact K)
    (hN : ∀ x ∈ K, 0 < Nf a ψ x)
    (hstr : ∀ x ∈ K, ∀ ξ : Fin d → ℝ, ξ ≠ 0 → Sl a ψ x ξ = 0 → 0 < Ht a ψ x ξ) :
    ∃ μ : E d → ℝ, ContDiff ℝ ∞ μ ∧ ∃ c m1 n1 : ℝ, 0 ≤ c ∧ 0 < m1 ∧ 0 < n1 ∧
      (∀ x ∈ K, ∀ ξ : Fin d → ℝ, m1 * nsq ξ ≤ E1 a ψ x ξ + 4 * μ x * quad a x ξ +
        2 * c * (∑ j, bv a ψ j x * ξ j) ^ 2) ∧
      (∀ x ∈ K, n1 ≤ 2 * Pf a ψ x - 4 * μ x * Nf a ψ x) := by
  obtain ⟨n, α, hα, hαK⟩ := finsler ha hψ hK hstr
  have hbc : ∀ j, ContDiff ℝ ∞ (bv a ψ j) := contDiff_bv ha hψ
  have hNc := contDiff_Nf ha hψ
  have hPc : ContDiff ℝ ∞ (Pf a ψ) := by
    have := fun j => contDiff_pd hNc (i := j)
    unfold Pf; fun_prop
  obtain ⟨n₀, hn₀, hn₀K⟩ := exists_pos_lower_of_compact hK hNc.continuous.continuousOn hN
  obtain ⟨N₁₀, hN₁₀⟩ := exists_upper_of_compact hK hNc.continuous.continuousOn
  set N₁ := max N₁₀ 1 with hN₁
  have hN₁1 : 1 ≤ N₁ := le_max_right _ _
  have hNle : ∀ x ∈ K, Nf a ψ x ≤ N₁ := fun x hx =>
    ((le_abs_self _).trans (hN₁₀ x hx)).trans (le_max_left _ _)
  have hacont : ∀ i k, Continuous (a i k) := fun i k => (ha i k).continuous
  obtain ⟨Cq₀, hCq₀⟩ := quad_upper hK (quad a) (by simp only [quad]; fun_prop)
    (fun x t ξ => quad_hom' a x t ξ)
  set Cq := max Cq₀ 1 with hCq
  have hCq1 : 1 ≤ Cq := le_max_right _ _
  have hquadle : ∀ x ∈ K, ∀ ξ, quad a x ξ ≤ Cq * ‖ξ‖ ^ 2 := fun x hx ξ =>
    ((le_abs_self _).trans (hCq₀ x hx ξ)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set ε := α / (8 * N₁ * Cq) with hε
  have hεpos : 0 < ε := by positivity
  refine ⟨fun x => Pf a ψ x * rinv n₀ (Nf a ψ x) / 2 - ε, ?_, n / (2 * n₀),
    α / (2 * N₁ * (d + 1)), 4 * ε * n₀, by positivity, by positivity, by positivity, ?_, ?_⟩
  · have := contDiff_rinv hn₀
    fun_prop
  · intro x hx ξ
    have hNx := hN x hx
    have hμ : Pf a ψ x * rinv n₀ (Nf a ψ x) / 2 - ε = Pf a ψ x / (2 * Nf a ψ x) - ε := by
      rw [rinv_eq hn₀ (hn₀K x hx)]; field_simp
    simp only []
    rw [hμ]
    have h1 := hαK x hx ξ
    have h2 := hquadle x hx ξ
    have h3 := nsq_le ξ
    have hnN : (n : ℝ) ≤ 2 * (n / (2 * n₀)) * Nf a ψ x := by
      have : (n : ℝ) = 2 * (n / (2 * n₀)) * n₀ := by field_simp
      calc (n : ℝ) = 2 * (n / (2 * n₀)) * n₀ := this
        _ ≤ _ := mul_le_mul_of_nonneg_left (hn₀K x hx) (by positivity)
    have hS2 := sq_nonneg (Sl a ψ x ξ)
    have hnq : 4 * ε * Nf a ψ x * quad a x ξ ≤ α / 2 * ‖ξ‖ ^ 2 := by
      have hξ2 : 0 ≤ ‖ξ‖ ^ 2 := by positivity
      have e0 : 4 * ε * N₁ * Cq = α / 2 := by rw [hε]; field_simp; ring
      have e1 : Nf a ψ x * quad a x ξ ≤ N₁ * Cq * ‖ξ‖ ^ 2 := by
        rcases le_total 0 (quad a x ξ) with hq | hq
        · calc Nf a ψ x * quad a x ξ ≤ N₁ * quad a x ξ :=
              mul_le_mul_of_nonneg_right (hNle x hx) hq
            _ ≤ N₁ * (Cq * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
        · have : Nf a ψ x * quad a x ξ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNx.le hq
          have : 0 ≤ N₁ * Cq * ‖ξ‖ ^ 2 := by positivity
          linarith
      calc 4 * ε * Nf a ψ x * quad a x ξ = 4 * ε * (Nf a ψ x * quad a x ξ) := by ring
        _ ≤ 4 * ε * (N₁ * Cq * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = (4 * ε * N₁ * Cq) * ‖ξ‖ ^ 2 := by ring
        _ = _ := by rw [e0]
    have hm : Nf a ψ x * (α / (2 * N₁ * (d + 1)) * nsq ξ) ≤ α / 2 * ‖ξ‖ ^ 2 := by
      have hd1 : nsq ξ ≤ (d + 1) * ‖ξ‖ ^ 2 :=
        h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      have e2 : N₁ * (α / (2 * N₁ * (d + 1))) * ((d + 1) * ‖ξ‖ ^ 2) = α / 2 * ‖ξ‖ ^ 2 := by
        field_simp
      calc Nf a ψ x * (α / (2 * N₁ * (d + 1)) * nsq ξ)
          ≤ N₁ * (α / (2 * N₁ * (d + 1)) * nsq ξ) :=
            mul_le_mul_of_nonneg_right (hNle x hx) (mul_nonneg (by positivity) (nsq_nonneg ξ))
        _ ≤ N₁ * (α / (2 * N₁ * (d + 1)) * ((d + 1) * ‖ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd1 (by positivity))
              (by positivity)
        _ = _ := by rw [← e2]; ring
    have hS2n : n * Sl a ψ x ξ ^ 2 ≤ 2 * (n / (2 * n₀)) * Nf a ψ x * Sl a ψ x ξ ^ 2 :=
      mul_le_mul_of_nonneg_right hnN hS2
    have hmain : Nf a ψ x * (α / (2 * N₁ * (d + 1)) * nsq ξ) ≤
        Nf a ψ x * (E1 a ψ x ξ + 4 * (Pf a ψ x / (2 * Nf a ψ x) - ε) * quad a x ξ +
          2 * (n / (2 * n₀)) * Sl a ψ x ξ ^ 2) := by
      have e3 : Nf a ψ x * (E1 a ψ x ξ + 4 * (Pf a ψ x / (2 * Nf a ψ x) - ε) * quad a x ξ +
          2 * (n / (2 * n₀)) * Sl a ψ x ξ ^ 2) =
          Ht a ψ x ξ - 4 * ε * Nf a ψ x * quad a x ξ +
            2 * (n / (2 * n₀)) * Nf a ψ x * Sl a ψ x ξ ^ 2 := by
        simp only [Ht]
        field_simp
        ring
      rw [e3]
      linarith
    exact le_of_mul_le_mul_left hmain hNx
  · intro x hx
    have hNx := hN x hx
    simp only []
    rw [rinv_eq hn₀ (hn₀K x hx)]
    have : 2 * Pf a ψ x - 4 * (Pf a ψ x * (Nf a ψ x)⁻¹ / 2 - ε) * Nf a ψ x =
        4 * ε * Nf a ψ x := by
      field_simp
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hn₀K x hx) (by positivity)

end

end LocalCalderon.Carleman
