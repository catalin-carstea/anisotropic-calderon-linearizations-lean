module
public import Proof.LocalCalderon.ENodeE1Id8
import Mathlib

/-! # E1: pointwise bounds on the commutator coefficients

`|Wₖ| ≤ 2n a₀ t₁`, `|∂ₖWₖ| ≤ 2n (a₁ t₁ + a₀ t₂)`, `|V| ≤ n² a₀ t₂ + n b₀ t₁` from bounds
`a₀, a₁, b₀` on the coefficients and `t₁, t₂` on the derivatives of the cutoff
(`e12_W_bound`, `e12_pdW_bound`, `e12_V_bound`); the derivatives of `θ` are bounded by its
iterated derivatives (`e12_pd_le`, `e12_pd2_le`). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.E12
open Set MeasureTheory Filter TopologicalSpace LocalCalderon.Thm21 LocalCalderon.Thm21.Geom
  LocalCalderon.Thm21.PU
open scoped ContDiff Topology ENNReal

variable {n : ℕ}

theorem e12_norm_axis (i : Fin n) : ‖(axis i : E n)‖ = 1 := by
  simp [axis, EuclideanSpace.single, PiLp.norm_single]

theorem e12_norm_dirv (s : Fin n ⊕ Fin n) : ‖(dirv s : P n)‖ = 1 := by
  rcases s with i | i <;> simp [dirv, Prod.norm_def, e12_norm_axis]

theorem e12_pd_le (f : P n → ℂ) (s : Fin n ⊕ Fin n) (p : P n) :
    ‖pd f s p‖ ≤ ‖iteratedFDeriv ℝ 1 f p‖ := by
  rw [norm_iteratedFDeriv_one]
  unfold pd
  calc ‖fderiv ℝ f p (dirv s)‖ ≤ ‖fderiv ℝ f p‖ * ‖(dirv s : P n)‖ := (fderiv ℝ f p).le_opNorm _
    _ = _ := by rw [e12_norm_dirv, mul_one]

theorem e12_pd2_le {f : P n → ℂ} {p : P n} (hf : ContDiffAt ℝ 2 f p) (s t : Fin n ⊕ Fin n) :
    ‖pd (pd f t) s p‖ ≤ ‖iteratedFDeriv ℝ 2 f p‖ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : pd (pd f t) s p = iteratedFDeriv ℝ 2 f p ![dirv s, dirv t] := by
    rw [iteratedFDeriv_two_apply]
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e]
  calc ‖iteratedFDeriv ℝ 2 f p ![dirv s, dirv t]‖
      ≤ ‖iteratedFDeriv ℝ 2 f p‖ * ∏ i, ‖(![dirv s, dirv t] : Fin 2 → P n) i‖ :=
        (iteratedFDeriv ℝ 2 f p).le_opNorm _
    _ = _ := by simp [Fin.prod_univ_two, e12_norm_dirv]

theorem e12_Th_iter_le (C : Collar n) {θ₀ : ℝ → ℝ} {m : ℕ} {s : ℝ}
    (hreg : ContDiffOn ℝ ∞ (C.cut θ₀ m s) (e12Z C)) {p : P n} (hp : p ∈ e12Z C) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (e12Th C θ₀ m s) p‖ ≤ ‖iteratedFDeriv ℝ k (C.cut θ₀ m s) p‖ := by
  have hc : ContDiffAt ℝ ∞ (C.cut θ₀ m s) p := hreg.contDiffAt ((e12_Z_open C).mem_nhds hp)
  have := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (n := k) hc (by exact_mod_cast le_top)
  rw [Complex.ofRealCLM_norm, one_mul] at this
  exact this

theorem e12_W_bound {A : P n → Matrix (Fin n) (Fin n) ℂ} {Θ : P n → ℂ}
    {σ : Fin n → Fin n ⊕ Fin n} {p : P n} {a₀ t₁ : ℝ} (hA : ∀ i k, ‖A p i k‖ ≤ a₀)
    (hΘ : ∀ i, ‖pd Θ (σ i) p‖ ≤ t₁) (k : Fin n) :
    ‖e12W A Θ σ k p‖ ≤ n * (2 * a₀ * t₁) := by
  unfold e12W
  have ht : 0 ≤ t₁ := (norm_nonneg _).trans (hΘ k)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(A p i k + A p k i) * pd Θ (σ i) p‖ ≤ ∑ _i : Fin n, 2 * a₀ * t₁ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul]
        have h1 : ‖A p i k + A p k i‖ ≤ 2 * a₀ :=
          (norm_add_le _ _).trans (by linarith [hA i k, hA k i])
        exact mul_le_mul h1 (hΘ i) (norm_nonneg _) (by linarith [(norm_nonneg _).trans (hA i k)])
    _ = _ := by simp

theorem e12_V_bound {A : P n → Matrix (Fin n) (Fin n) ℂ} {b : P n → Fin n → ℂ} {Θ : P n → ℂ}
    {σ : Fin n → Fin n ⊕ Fin n} {p : P n} {a₀ b₀ t₁ t₂ : ℝ} (hA : ∀ i k, ‖A p i k‖ ≤ a₀)
    (hb : ∀ i, ‖b p i‖ ≤ b₀) (hΘ : ∀ i, ‖pd Θ (σ i) p‖ ≤ t₁)
    (hΘ2 : ∀ i k, ‖pd (pd Θ (σ k)) (σ i) p‖ ≤ t₂) :
    ‖e12V A b Θ σ p‖ ≤ n * (n * (a₀ * t₂)) + n * (b₀ * t₁) := by
  unfold e12V
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ k, A p i k * pd (pd Θ (σ k)) (σ i) p‖ ≤ ∑ _i : Fin n, n * (a₀ * t₂) := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
          calc ∑ k, ‖A p i k * pd (pd Θ (σ k)) (σ i) p‖ ≤ ∑ _k : Fin n, a₀ * t₂ := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [norm_mul]
                exact mul_le_mul (hA i k) (hΘ2 i k) (norm_nonneg _)
                  ((norm_nonneg _).trans (hA i k))
            _ = _ := by simp
      _ = _ := by simp
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖b p i * pd Θ (σ i) p‖ ≤ ∑ _i : Fin n, b₀ * t₁ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul]
          exact mul_le_mul (hb i) (hΘ i) (norm_nonneg _) ((norm_nonneg _).trans (hb i))
      _ = _ := by simp

theorem e12_pd_sum {ι : Type*} (t : Finset ι) {f : ι → P n → ℂ} {p : P n}
    (hf : ∀ i ∈ t, DifferentiableAt ℝ (f i) p) (s : Fin n ⊕ Fin n) :
    pd (fun q => ∑ i ∈ t, f i q) s p = ∑ i ∈ t, pd (f i) s p := by
  unfold pd
  rw [fderiv_fun_sum hf]
  simp

theorem e12_pdW_bound {A : P n → Matrix (Fin n) (Fin n) ℂ} {Θ : P n → ℂ}
    {σ : Fin n → Fin n ⊕ Fin n} {p : P n} {a₀ a₁ t₁ t₂ : ℝ} (hA : ∀ i k, ‖A p i k‖ ≤ a₀)
    (hAd : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) p)
    (hA1 : ∀ i k s, ‖pd (fun q => A q i k) s p‖ ≤ a₁)
    (hΘd : ∀ i, DifferentiableAt ℝ (pd Θ (σ i)) p)
    (hΘ : ∀ i, ‖pd Θ (σ i) p‖ ≤ t₁) (hΘ2 : ∀ i k, ‖pd (pd Θ (σ k)) (σ i) p‖ ≤ t₂) (k : Fin n) :
    ‖pd (e12W A Θ σ k) (σ k) p‖ ≤ n * (2 * a₁ * t₁ + 2 * a₀ * t₂) := by
  have ha0 : 0 ≤ a₀ := (norm_nonneg _).trans (hA k k)
  have ha1 : 0 ≤ a₁ := (norm_nonneg _).trans (hA1 k k (σ k))
  have hsd : ∀ i, DifferentiableAt ℝ (fun q => A q i k + A q k i) p := fun i =>
    (hAd i k).add (hAd k i)
  have e : pd (e12W A Θ σ k) (σ k) p = ∑ i, ((pd (fun q => A q i k) (σ k) p +
      pd (fun q => A q k i) (σ k) p) * pd Θ (σ i) p +
      (A p i k + A p k i) * pd (pd Θ (σ i)) (σ k) p) := by
    unfold e12W
    rw [e12_pd_sum Finset.univ (f := fun i q => (A q i k + A q k i) * pd Θ (σ i) q)
      (fun i _ => (hsd i).fun_mul (hΘd i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e12_pd_mul (f := fun q => A q i k + A q k i) (hsd i) (hΘd i),
      e12_pd_add (hAd i k) (hAd k i)]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖(pd (fun q => A q i k) (σ k) p + pd (fun q => A q k i) (σ k) p) * pd Θ (σ i) p +
        (A p i k + A p k i) * pd (pd Θ (σ i)) (σ k) p‖
      ≤ ∑ _i : Fin n, (2 * a₁ * t₁ + 2 * a₀ * t₂) := by
        refine Finset.sum_le_sum fun i _ => (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          refine mul_le_mul ((norm_add_le _ _).trans (by linarith [hA1 i k (σ k), hA1 k i (σ k)]))
            (hΘ i) (norm_nonneg _) (by linarith)
        · rw [norm_mul]
          refine mul_le_mul ((norm_add_le _ _).trans (by linarith [hA i k, hA k i]))
            (hΘ2 k i) (norm_nonneg _) (by linarith)
    _ = _ := by simp; ring

theorem e12_F_bound {A : P n → Matrix (Fin n) (Fin n) ℂ} {b : P n → Fin n → ℂ} {Θ H : P n → ℂ}
    {DH : P n → P n →L[ℝ] ℂ} {σ : Fin n → Fin n ⊕ Fin n} {p : P n} {cW cdW cV : ℝ}
    (hW : ∀ k, ‖e12W A Θ σ k p‖ ≤ cW) (hdW : ∀ k, ‖pd (e12W A Θ σ k) (σ k) p‖ ≤ cdW)
    (hV : ‖e12V A b Θ σ p‖ ≤ cV) :
    ‖e12F A b σ Θ H DH p‖ ≤ n * cW * ‖DH p‖ + (n * cdW + cV) * ‖H p‖ := by
  unfold e12F
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖e12W A Θ σ k p * DH p (dirv (σ k))‖ ≤ ∑ _k : Fin n, cW * ‖DH p‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          refine mul_le_mul (hW k) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hW k))
          calc ‖DH p (dirv (σ k))‖ ≤ ‖DH p‖ * ‖(dirv (σ k) : P n)‖ := (DH p).le_opNorm _
            _ = ‖DH p‖ := by rw [e12_norm_dirv, mul_one]
      _ = _ := by simp; ring
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ hV)) (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖pd (e12W A Θ σ k) (σ k) p‖ ≤ ∑ _k : Fin n, cdW := Finset.sum_le_sum fun k _ => hdW k
      _ = _ := by simp

end LocalCalderon.Thm21.E12
