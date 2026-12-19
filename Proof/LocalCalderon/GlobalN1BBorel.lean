module

public import Mathlib

/-! # N1, group B1: Borel's lemma with parameters

`borel_parametric`: for smooth `a k : ℝ^d → V` there is a smooth `F : ℝ^d × ℝ → V` whose normal
Taylor coefficients at `t = 0` are the `a k`.  The construction is the cutoff series
`∑ ζ(t/ε_k) t^k/k! a_k(x)`, with `ε_k` chosen so that the first `k-1` derivatives of the `k`-th term
are at most `2^{-k}` (compactly supported case), and a dyadic partition of unity in `x`.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace LocalCalderon.GlobalN1.Borel

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Cutoff: `1` on `[-1,1]`, supported in `(-2,2)`. -/
def zeta : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Rescaled monomial profile. -/
def phi (k : ℕ) (s : ℝ) : ℝ := zeta s * (s ^ k / (k.factorial : ℝ))

theorem phi_contDiff (k : ℕ) : ContDiff ℝ ∞ (phi k) :=
  zeta.contDiff.mul ((contDiff_id.pow k).div_const _)

theorem phi_compact (k : ℕ) : HasCompactSupport (phi k) :=
  zeta.hasCompactSupport.mul_right

theorem phi_bound (k i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, ‖iteratedFDeriv ℝ i (phi k) s‖ ≤ B := by
  have hc : Continuous (fun s => ‖iteratedFDeriv ℝ i (phi k) s‖) :=
    ((phi_contDiff k).continuous_iteratedFDeriv (by simp)).norm
  have hs : HasCompactSupport (fun s => ‖iteratedFDeriv ℝ i (phi k) s‖) :=
    ((phi_compact k).iteratedFDeriv i).norm
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max C 0, le_max_right _ _, fun s => (by simpa using hC s : ‖iteratedFDeriv ℝ i (phi k) s‖ ≤ C).trans (le_max_left _ _)⟩

/-- The `k`-th term of the 1-variable Borel series with cutoff scale `ε`. -/
def ff (k : ℕ) (ε : ℝ) (t : ℝ) : ℝ := ε ^ k * phi k (ε⁻¹ * t)

theorem ff_contDiff (k : ℕ) (ε : ℝ) : ContDiff ℝ ∞ (ff k ε) :=
  contDiff_const.mul ((phi_contDiff k).comp (contDiff_const.mul contDiff_id))

theorem iteratedDeriv_ff (k : ℕ) (ε : ℝ) (i : ℕ) (t : ℝ) :
    iteratedDeriv i (ff k ε) t = ε ^ k * ((ε⁻¹) ^ i * iteratedDeriv i (phi k) (ε⁻¹ * t)) := by
  unfold ff
  have hd : ContDiff ℝ ∞ (fun t : ℝ => phi k (ε⁻¹ * t)) :=
    (phi_contDiff k).comp (contDiff_const.mul contDiff_id)
  rw [iteratedDeriv_const_mul (f := fun t : ℝ => phi k (ε⁻¹ * t)) (c := ε ^ k)
    ((hd.of_le (by simp)).contDiffAt)]
  have := iteratedDeriv_comp_const_mul (n := i) ((phi_contDiff k).of_le (by simp)) ε⁻¹
  rw [this]

theorem ff_bound (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {i : ℕ} (hi : i < k) {B : ℝ}
    (hB : ∀ s, ‖iteratedFDeriv ℝ i (phi k) s‖ ≤ B) (t : ℝ) :
    ‖iteratedFDeriv ℝ i (ff k ε) t‖ ≤ ε * B := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_ff, norm_mul, norm_mul, norm_pow,
    norm_pow, norm_inv, Real.norm_of_nonneg hε.le]
  have h1 : ‖iteratedDeriv i (phi k) (ε⁻¹ * t)‖ ≤ B := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hB _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h2 : ε ^ k * (ε⁻¹ ^ i) = ε * ε ^ (k - 1 - i) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = i + 1 + j := ⟨k - i - 1, by omega⟩
    simp only [inv_pow]
    rw [show i + 1 + j - 1 - i = j by omega, pow_add, pow_add, pow_one]
    field_simp
  calc ε ^ k * (ε⁻¹ ^ i * ‖iteratedDeriv i (phi k) (ε⁻¹ * t)‖)
      = (ε ^ k * ε⁻¹ ^ i) * ‖iteratedDeriv i (phi k) (ε⁻¹ * t)‖ := by ring
    _ ≤ (ε * ε ^ (k - 1 - i)) * B := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ε * B := by
        have : ε ^ (k - 1 - i) ≤ 1 := pow_le_one₀ hε.le hε1
        nlinarith [mul_nonneg hε.le hB0]

theorem ff_eventually {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ff k ε =ᶠ[𝓝 0] fun t => t ^ k / (k.factorial : ℝ) := by
  have : Metric.ball (0:ℝ) ε ∈ 𝓝 (0:ℝ) := Metric.ball_mem_nhds _ hε
  filter_upwards [this] with t ht
  have h1 : ε⁻¹ * t ∈ Metric.closedBall (0:ℝ) 1 := by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_inv,
      Real.norm_of_nonneg hε.le, Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ hε]; simpa using ht.le
  have h2 : zeta (ε⁻¹ * t) = 1 := zeta.one_of_mem_closedBall h1
  unfold ff phi
  rw [h2, mul_pow, inv_pow]
  field_simp

theorem iteratedDeriv_ff_zero {k : ℕ} {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    iteratedDeriv j (ff k ε) 0 = if j = k then 1 else 0 := by
  rw [(ff_eventually hε).iteratedDeriv_eq, iteratedDeriv_div_const, iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · exact div_self (by positivity)
  · simp

/-- 1-variable Borel step. -/
theorem jets_1d {c : ℕ → V} {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k)
    (hbd : ∀ k j : ℕ, j < k → ∀ t,
      ‖iteratedFDeriv ℝ j (fun t => ff k (ε k) t • c k) t‖ ≤ (1/2 : ℝ) ^ k) (j : ℕ) :
    iteratedDeriv j (fun t => ∑' k, ff k (ε k) t • c k) 0 = c j := by
  set term : ℕ → ℝ → V := fun k t => ff k (ε k) t • c k with hterm
  have hcd : ∀ k, ContDiff ℝ ∞ (term k) := fun k => (ff_contDiff k (ε k)).smul contDiff_const
  set T : ℕ → ℝ → V := fun n => term (n + (j + 1)) with hT
  have hsum : Summable (fun n : ℕ => (1/2 : ℝ) ^ (n + (j+1))) := by
    have := (summable_geometric_two).comp_injective (add_left_injective (j+1))
    simpa [Function.comp_def, one_div, inv_pow] using this
  have hv : ∀ m : ℕ, (m : ℕ∞) ≤ (j : ℕ∞) → Summable (fun n : ℕ => (1/2 : ℝ) ^ (n + (j+1))) :=
    fun _ _ => hsum
  have hb : ∀ (m : ℕ) (n : ℕ) (x : ℝ), (m : ℕ∞) ≤ (j : ℕ∞) →
      ‖iteratedFDeriv ℝ m (T n) x‖ ≤ (1/2 : ℝ) ^ (n + (j+1)) := by
    intro m n x hm
    have hm' : m ≤ j := by exact_mod_cast hm
    exact hbd (n + (j+1)) m (by omega) x
  have hTd : ∀ n, ContDiff ℝ (j : ℕ∞) (T n) := fun n => (hcd _).of_le (by simp)
  have htail := iteratedFDeriv_tsum (𝕜 := ℝ) (N := (j:ℕ∞)) (f := T) hTd hv hb (k := j) le_rfl
  -- derivative of the tail vanishes at 0
  have hTz : ∀ n, iteratedFDeriv ℝ j (T n) 0 = 0 := by
    intro n
    have h0 : iteratedDeriv j (T n) 0 = 0 := by
      simp only [hT, hterm]
      rw [iteratedDeriv_smul_const ((ff_contDiff _ _).contDiffAt.of_le (by simp))]
      rw [iteratedDeriv_ff_zero (hε _)]
      simp [show ¬ j = n + (j+1) by omega]
    have := norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ) (n := j) (f := T n) (x := 0)
    rw [h0, norm_zero] at this
    exact norm_eq_zero.1 this
  have htail0 : iteratedDeriv j (fun t => ∑' n, T n t) 0 = 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv, htail]
    simp [hTz]
  -- split the full sum
  have hsplit : ∀ t, ∑' k, term k t = ∑ k ∈ Finset.range (j+1), term k t + ∑' n, T n t := by
    intro t
    have hs : Summable (fun k => term k t) := by
      rw [← summable_nat_add_iff (j+1)]
      refine Summable.of_norm_bounded hsum (fun n => ?_)
      have := hbd (n + (j+1)) 0 (by omega) t
      simpa [norm_iteratedFDeriv_zero] using this
    exact (hs.sum_add_tsum_nat_add (j+1)).symm
  have hfun : (fun t => ∑' k, term k t) =
      fun t => ∑ k ∈ Finset.range (j+1), term k t + ∑' n, T n t := funext hsplit
  show iteratedDeriv j (fun t => ∑' k, term k t) 0 = c j
  rw [hfun]
  have htailC : ContDiff ℝ (j : ℕ∞) (fun t => ∑' n, T n t) :=
    contDiff_tsum (N := (j:ℕ∞)) hTd hv hb
  have hhead : ContDiff ℝ (j : ℕ∞) (fun t => ∑ k ∈ Finset.range (j+1), term k t) :=
    ContDiff.sum fun k _ => (hcd k).of_le (by simp)
  rw [iteratedDeriv_fun_add hhead.contDiffAt htailC.contDiffAt, htail0, add_zero]
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_fun_sum_apply
    (fun k _ => ((hcd k).of_le (by simp)).contDiffAt), sum_apply]
  have hk : ∀ k ∈ Finset.range (j+1), (iteratedFDeriv ℝ j (term k) 0) (fun _ => 1) =
      if j = k then c k else 0 := by
    intro k _
    rw [← iteratedDeriv_eq_iteratedFDeriv]
    simp only [hterm]
    rw [iteratedDeriv_smul_const ((ff_contDiff _ _).contDiffAt.of_le (by simp)),
      iteratedDeriv_ff_zero (hε _)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hk]
  simp

theorem norm_iteratedFDeriv_comp_proj_le {G E F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : G →L[ℝ] E) (hg : ‖g‖ ≤ 1) {f : E → F} (hf : ContDiff ℝ ∞ f) (i : ℕ) (x : G) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ := by
  rw [g.iteratedFDeriv_comp_right hf x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have : ∏ _j : Fin i, ‖g‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hg
  calc _ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ * 1 := by gcongr
    _ = _ := mul_one _

section core
variable {d : ℕ}

/-- Compactly supported Borel lemma with parameters. -/
theorem borel_core (a : ℕ → (Fin d → ℝ) → V) (ha : ∀ k, ContDiff ℝ ∞ (a k))
    (hc : ∀ k, HasCompactSupport (a k)) :
    ∃ F : (Fin d → ℝ) × ℝ → V, ContDiff ℝ ∞ F ∧
      (∀ k x, iteratedDeriv k (fun t => F (x, t)) 0 = a k x) ∧
      ∀ x t, (∀ k, a k x = 0) → F (x, t) = 0 := by
  have hGa : ∀ k j, ∃ G : ℝ, 0 ≤ G ∧ ∀ x, ‖iteratedFDeriv ℝ j (a k) x‖ ≤ G := by
    intro k j
    have hc' : Continuous (fun s => ‖iteratedFDeriv ℝ j (a k) s‖) :=
      ((ha k).continuous_iteratedFDeriv (by simp)).norm
    have hs : HasCompactSupport (fun s => ‖iteratedFDeriv ℝ j (a k) s‖) :=
      ((hc k).iteratedFDeriv j).norm
    obtain ⟨C, hC⟩ := hc'.bounded_above_of_compact_support hs
    exact ⟨max C 0, le_max_right _ _, fun s =>
      (by simpa using hC s : ‖iteratedFDeriv ℝ j (a k) s‖ ≤ C).trans (le_max_left _ _)⟩
  choose Ga hGa0 hGa using hGa
  choose Bp hBp0 hBp using phi_bound
  set K : ℕ → ℝ := fun k => ∑ n ∈ Finset.range (k+1), ∑ i ∈ Finset.range (n+1),
    (n.choose i : ℝ) * Bp k i * Ga k (n - i) with hK
  have hKnn : ∀ k n i, 0 ≤ (n.choose i : ℝ) * Bp k i * Ga k (n - i) := fun k n i =>
    mul_nonneg (mul_nonneg (by positivity) (hBp0 _ _)) (hGa0 _ _)
  have hKle : ∀ k n i, n ≤ k → i ≤ n → (n.choose i : ℝ) * Bp k i * Ga k (n - i) ≤ K k := by
    intro k n i hn hi
    calc _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * Bp k i * Ga k (n - i) :=
          Finset.single_le_sum (f := fun i => (n.choose i : ℝ) * Bp k i * Ga k (n - i))
            (fun i _ => hKnn k n i) (Finset.mem_range.2 (by omega))
      _ ≤ K k := Finset.single_le_sum
          (f := fun n => ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * Bp k i * Ga k (n - i))
          (fun n _ => Finset.sum_nonneg fun i _ => hKnn k n i) (Finset.mem_range.2 (by omega))
  have hK0 : ∀ k, 0 ≤ K k := fun k =>
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun i _ => hKnn k n i
  set ε : ℕ → ℝ := fun k => min 1 ((1/2 : ℝ) ^ k / (K k + 1)) with hε
  have hεpos : ∀ k, 0 < ε k := fun k => lt_min one_pos (by have := hK0 k; positivity)
  have hε1 : ∀ k, ε k ≤ 1 := fun k => min_le_left _ _
  have hεK : ∀ k, ε k * K k ≤ (1/2 : ℝ) ^ k := by
    intro k
    have h1 : ε k ≤ (1/2 : ℝ) ^ k / (K k + 1) := min_le_right _ _
    have := hK0 k
    calc ε k * K k ≤ ε k * (K k + 1) := by nlinarith [hεpos k]
      _ ≤ (1/2 : ℝ) ^ k / (K k + 1) * (K k + 1) := by gcongr
      _ = _ := div_mul_cancel₀ _ (by positivity)
  -- 2-variable bound
  have hb2 : ∀ k n : ℕ, n < k → ∀ p : (Fin d → ℝ) × ℝ,
      ‖iteratedFDeriv ℝ n (fun p : (Fin d → ℝ) × ℝ => ff k (ε k) p.2 • a k p.1) p‖
        ≤ (1/2 : ℝ) ^ k := by
    intro k n hn p
    have hf : ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => ff k (ε k) p.2) :=
      (ff_contDiff k (ε k)).comp contDiff_snd
    have hg : ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ => a k p.1) := (ha k).comp contDiff_fst
    have hKin : ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * Bp k i * Ga k (n - i) ≤ K k :=
      Finset.single_le_sum
          (f := fun n => ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * Bp k i * Ga k (n - i))
          (fun n _ => Finset.sum_nonneg fun i _ => hKnn k n i) (Finset.mem_range.2 (by omega))
    refine (norm_iteratedFDeriv_smul_le (N := ∞) hf hg p (by exact_mod_cast le_top)).trans ?_
    have hterm : ∀ i ∈ Finset.range (n+1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun p : (Fin d → ℝ) × ℝ => ff k (ε k) p.2) p‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun p : (Fin d → ℝ) × ℝ => a k p.1) p‖ ≤
        ε k * ((n.choose i : ℝ) * Bp k i * Ga k (n - i)) := by
      intro i hi
      have hi' : i < k := by have := Finset.mem_range.1 hi; omega
      have h1 : ‖iteratedFDeriv ℝ i (fun p : (Fin d → ℝ) × ℝ => ff k (ε k) p.2) p‖ ≤
          ε k * Bp k i :=
        (norm_iteratedFDeriv_comp_proj_le (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ)
          (ContinuousLinearMap.norm_snd_le ℝ _ _) (ff_contDiff k (ε k)) i p).trans
          (ff_bound k (hεpos k) (hε1 k) hi' (hBp k i) _)
      have h2 : ‖iteratedFDeriv ℝ (n - i) (fun p : (Fin d → ℝ) × ℝ => a k p.1) p‖ ≤
          Ga k (n - i) :=
        (norm_iteratedFDeriv_comp_proj_le (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ)
          (ContinuousLinearMap.norm_fst_le ℝ _ _) (ha k) (n - i) p).trans (hGa k _ _)
      have hn0 : (0:ℝ) ≤ (n.choose i : ℝ) := by positivity
      calc _ ≤ (n.choose i : ℝ) * (ε k * Bp k i) * Ga k (n - i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hn0) h2 (norm_nonneg _)
              (mul_nonneg hn0 (mul_nonneg (hεpos k).le (hBp0 _ _)))
        _ = _ := by ring
    calc _ ≤ ∑ i ∈ Finset.range (n+1), ε k * ((n.choose i : ℝ) * Bp k i * Ga k (n - i)) :=
          Finset.sum_le_sum hterm
      _ = ε k * ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * Bp k i * Ga k (n - i) := by
          rw [Finset.mul_sum]
      _ ≤ ε k * K k := by gcongr; exact (hεpos k).le
      _ ≤ _ := hεK k
  have hb1 : ∀ (x : Fin d → ℝ) (k j : ℕ), j < k → ∀ t : ℝ,
      ‖iteratedFDeriv ℝ j (fun t => ff k (ε k) t • a k x) t‖ ≤ (1/2 : ℝ) ^ k := by
    intro x k j hj t
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_smul_const ((ff_contDiff _ _).contDiffAt.of_le (by simp)), norm_smul]
    have h1 : ‖iteratedDeriv j (ff k (ε k)) t‖ ≤ ε k * Bp k j := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact ff_bound k (hεpos k) (hε1 k) hj (hBp k j) t
    have h2 : ‖a k x‖ ≤ Ga k 0 := by simpa using hGa k 0 x
    have h3 := hKle k j j hj.le le_rfl
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at h3
    calc _ ≤ (ε k * Bp k j) * Ga k 0 :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hεpos k).le (hBp0 _ _))
      _ = ε k * (Bp k j * Ga k 0) := by ring
      _ ≤ ε k * K k := by gcongr; exact (hεpos k).le
      _ ≤ _ := hεK k
  refine ⟨fun p => ∑' k, ff k (ε k) p.2 • a k p.1, ?_, ?_, ?_⟩
  · refine contDiff_infty.2 fun N => ?_
    have := contDiff_tsum_of_eventually (𝕜 := ℝ) (N := (N : ℕ∞))
      (f := fun (k : ℕ) (p : (Fin d → ℝ) × ℝ) => ff k (ε k) p.2 • a k p.1)
      (v := fun _ k => (1/2 : ℝ) ^ k)
      (fun k => ((((ff_contDiff k (ε k)).comp contDiff_snd).smul
        ((ha k).comp contDiff_fst))).of_le (by simp))
      (fun _ _ => summable_geometric_two)
      (fun m hm => by
        rw [Nat.cofinite_eq_atTop, Filter.eventually_atTop]
        refine ⟨m + 1, fun k hk p => hb2 k m (by omega) p⟩)
    exact_mod_cast this
  · intro k x
    exact jets_1d hεpos (fun k j hj t => hb1 x k j hj t) k
  · intro x t h
    simp [h]

end core

section general
variable {d : ℕ}

/-- Cutoff of radius `R+1`. -/
def bump (d R : ℕ) : ContDiffBump (0 : Fin d → ℝ) :=
  ⟨R + 1, 2 * (R + 1), by positivity, by nlinarith [(Nat.cast_nonneg R : (0:ℝ) ≤ R)]⟩

/-- Dyadic partition of unity pieces. -/
def chi (d : ℕ) : ℕ → (Fin d → ℝ) → ℝ
  | 0 => fun x => bump d 0 x
  | R + 1 => fun x => bump d (R + 1) x - bump d R x

theorem chi_contDiff (R : ℕ) : ContDiff ℝ ∞ (chi d R) := by
  cases R with
  | zero => exact (bump d 0).contDiff
  | succ R => exact (bump d (R+1)).contDiff.sub (bump d R).contDiff

theorem chi_compact (R : ℕ) : HasCompactSupport (chi d R) := by
  cases R with
  | zero => exact (bump d 0).hasCompactSupport
  | succ R => exact (bump d (R+1)).hasCompactSupport.sub (bump d R).hasCompactSupport

theorem chi_sum (m : ℕ) (x : Fin d → ℝ) : ∑ R ∈ Finset.range (m + 1), chi d R x = bump d m x := by
  induction m with
  | zero => simp [chi]
  | succ m ih => rw [Finset.sum_range_succ, ih]; simp [chi]

theorem chi_eq_zero {R : ℕ} {x : Fin d → ℝ} (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) : chi d R x = 0 := by
  obtain ⟨R, rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have h1 : bump d (R+1) x = 1 := (bump d (R+1)).one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_zero_right, bump]; push_cast at hx ⊢; linarith)
  have h2 : bump d R x = 1 := (bump d R).one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_zero_right, bump]; push_cast at hx ⊢; linarith)
  simp [chi, h1, h2]

/-- **B1** `borel_parametric`: Borel's lemma with parameters. -/
theorem borel_parametric (a : ℕ → (Fin d → ℝ) → V) (ha : ∀ k, ContDiff ℝ ∞ (a k)) :
    ∃ F : (Fin d → ℝ) × ℝ → V, ContDiff ℝ ∞ F ∧
      ∀ k x, iteratedDeriv k (fun t => F (x, t)) 0 = a k x := by
  have hcore : ∀ R : ℕ, ∃ F : (Fin d → ℝ) × ℝ → V, ContDiff ℝ ∞ F ∧
      (∀ k x, iteratedDeriv k (fun t => F (x, t)) 0 = chi d R x • a k x) ∧
      ∀ x t, (∀ k, chi d R x • a k x = 0) → F (x, t) = 0 := fun R =>
    borel_core (fun k x => chi d R x • a k x)
      (fun k => (chi_contDiff R).smul (ha k))
      (fun k => (chi_compact R).smul_right)
  choose FR hFR hjet hzero using hcore
  have hvan : ∀ (R : ℕ) (x : Fin d → ℝ) (t : ℝ), 1 ≤ R → ‖x‖ ≤ R → FR R (x, t) = 0 := by
    intro R x t hR hx
    exact hzero R x t (fun k => by simp [chi_eq_zero hR hx])
  have hfin : ∀ (N : ℕ) (x : Fin d → ℝ) (t : ℝ), 1 ≤ N → ‖x‖ ≤ N →
      ∑' R, FR R (x, t) = ∑ R ∈ Finset.range N, FR R (x, t) := by
    intro N x t hN hx
    refine tsum_eq_sum (fun R hR => ?_)
    have : N ≤ R := by simpa using hR
    exact hvan R x t (by omega) (hx.trans (by exact_mod_cast this))
  refine ⟨fun p => ∑' R, FR R p, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    obtain ⟨N, hN⟩ := exists_nat_gt ‖p.1‖
    have hN1 : 1 ≤ N + 1 := by omega
    have hev : (fun q : (Fin d → ℝ) × ℝ => ∑' R, FR R q) =ᶠ[𝓝 p]
        fun q => ∑ R ∈ Finset.range (N + 1), FR R q := by
      have hopen : IsOpen {q : (Fin d → ℝ) × ℝ | ‖q.1‖ < N} :=
        isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
      filter_upwards [hopen.mem_nhds (show p ∈ {q : (Fin d → ℝ) × ℝ | ‖q.1‖ < N} from hN)]
        with q hq
      exact hfin (N+1) q.1 q.2 hN1 (by have : ‖q.1‖ < N := hq; push_cast; linarith)
    exact ((ContDiff.sum fun R _ => hFR R).contDiffAt).congr_of_eventuallyEq hev
  · intro k x
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    have hfun : (fun t => ∑' R, FR R (x, t)) = fun t => ∑ R ∈ Finset.range (N + 1), FR R (x, t) :=
      funext fun t => hfin (N+1) x t (by omega) (by push_cast; linarith)
    simp only [hfun]
    have hsl : ∀ R, ContDiff ℝ ∞ (fun t => FR R (x, t)) := fun R =>
      (hFR R).comp (contDiff_const.prodMk contDiff_id)
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_fun_sum_apply
      (fun R _ => ((hsl R).of_le (by simp)).contDiffAt), sum_apply]
    have : ∀ R ∈ Finset.range (N + 1),
        (iteratedFDeriv ℝ k (fun t => FR R (x, t)) 0) (fun _ => 1) = chi d R x • a k x := by
      intro R _
      rw [← iteratedDeriv_eq_iteratedFDeriv]; exact hjet R k x
    rw [Finset.sum_congr rfl this, ← Finset.sum_smul, chi_sum]
    have : bump d N x = 1 := (bump d N).one_of_mem_closedBall (by
      simp only [Metric.mem_closedBall, dist_zero_right, bump]; push_cast; linarith)
    rw [this, one_smul]

end general

end LocalCalderon.GlobalN1.Borel
