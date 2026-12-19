module
public import Proof.LocalCalderon.ENodeE3GT
public import Proof.LocalCalderon.ENodeE3Beta
import Proof.LocalCalderon.Thm21CrossEnergy
import Mathlib

/-! `L²` limits of product pairings and the `L²` bound of `Bφ` (E3). -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
variable {n : ℕ}

theorem e3_memLp_iff_lint {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≠ ⊤) : MemLp f 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
  rw [e3_lint_sq hf] at h
  exact lt_top_iff_ne_top.2 fun ht => h (by rw [ht]; simp)

/-- The basic product estimate. -/
theorem e3_lint_prod_le {D Q : Set (E n)} {F g : E n → ℂ} {Cg : ℝ}
    (hF : AEStronglyMeasurable F (volume.restrict D))
    (hg : AEStronglyMeasurable g (volume.restrict Q)) (hgb : ∀ᵐ y ∂(volume.restrict Q), ‖g y‖ ≤ Cg) :
    ∫⁻ p in D ×ˢ Q, ‖F p.1 * g p.2‖ₑ ^ 2 ≤
      (∫⁻ x in D, ‖F x‖ₑ ^ 2) * (ENNReal.ofReal Cg ^ 2 * volume Q) := by
  rw [Cross.volume_restrict_rect]
  have e : ∀ p : P n, ‖F p.1 * g p.2‖ₑ ^ 2 = ‖F p.1‖ₑ ^ 2 * ‖g p.2‖ₑ ^ 2 := fun p => by
    rw [eNorm_mul, mul_pow]
  simp only [e]
  rw [lintegral_prod_mul (hF.eNorm.pow_const 2) (hg.eNorm.pow_const 2)]
  gcongr
  calc ∫⁻ y in Q, ‖g y‖ₑ ^ 2 ≤ ∫⁻ y in Q, ENNReal.ofReal Cg ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hgb] with y hy
        gcongr
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hy
    _ = ENNReal.ofReal Cg ^ 2 * volume Q := by
        rw [setLIntegral_const]

/-- Limit of `∫ R(p) f_k(p.1) g(p.2)` along `L²` convergence of `f_k`. -/
theorem e3_lim_prod {R : P n → ℂ} {D Q : Set (E n)}
    (hQ : IsCompact Q) {W : Set (P n)} (hW : W ⊆ D ×ˢ Q)
    (hR : MemLp R 2 (volume.restrict W)) {g : E n → ℂ} {Cg : ℝ}
    (hg : AEStronglyMeasurable g volume) (hgb : ∀ᵐ y ∂(volume : Measure (E n)), ‖g y‖ ≤ Cg)
    (hsupp : ∀ p : P n, R p ≠ 0 → g p.2 ≠ 0 → p ∈ W)
    {f : ℕ → E n → ℂ} {f₀ : E n → ℂ} (hf : ∀ k, MemLp (f k) 2 (volume.restrict D))
    (hf₀ : MemLp f₀ 2 (volume.restrict D))
    (hlim : Tendsto (fun k => ∫⁻ x in D, ‖f k x - f₀ x‖ₑ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ p, R p * (f k p.1 * g p.2)) atTop
      (𝓝 (∫ p, R p * (f₀ p.1 * g p.2))) := by
  have hrw : ∀ F : E n → ℂ, ∫ p, R p * (F p.1 * g p.2) = ∫ p in W, R p * (F p.1 * g p.2) := by
    intro F
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro p hp
    by_cases hR0 : R p = 0
    · simp [hR0]
    by_cases hg0 : g p.2 = 0
    · simp [hg0]
    exact absurd (hsupp p hR0 hg0) hp
  simp only [hrw]
  have hQf : volume Q ≠ ⊤ := hQ.measure_lt_top.ne
  have hgQ : AEStronglyMeasurable g (volume.restrict Q) := hg.restrict
  have hgbQ : ∀ᵐ y ∂(volume.restrict Q), ‖g y‖ ≤ Cg := ae_restrict_of_ae hgb
  have hWle : volume.restrict W ≤ volume.restrict (D ×ˢ Q) := Measure.restrict_mono hW le_rfl
  have hfg : ∀ F : E n → ℂ, AEStronglyMeasurable F (volume.restrict D) →
      AEStronglyMeasurable (fun p : P n => F p.1 * g p.2) (volume.restrict (D ×ˢ Q)) := by
    intro F hF
    rw [Cross.volume_restrict_rect]
    exact hF.comp_fst.mul hgQ.comp_snd
  have hbound : ∀ F : E n → ℂ, AEStronglyMeasurable F (volume.restrict D) →
      ∫⁻ p in W, ‖F p.1 * g p.2‖ₑ ^ 2 ≤
        (∫⁻ x in D, ‖F x‖ₑ ^ 2) * (ENNReal.ofReal Cg ^ 2 * volume Q) := fun F hF =>
    (lintegral_mono' hWle le_rfl).trans (e3_lint_prod_le hF hgQ hgbQ)
  have hmem : ∀ F : E n → ℂ, MemLp F 2 (volume.restrict D) →
      MemLp (fun p : P n => F p.1 * g p.2) 2 (volume.restrict W) := by
    intro F hF
    refine e3_memLp_iff_lint ((hfg F hF.aestronglyMeasurable).mono_measure hWle) ?_
    refine ne_top_of_le_ne_top ?_ (hbound F hF.aestronglyMeasurable)
    refine ENNReal.mul_ne_top ?_ (ENNReal.mul_ne_top (by simp) hQf)
    rw [e3_lint_sq hF.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hF.eLpNorm_ne_top
  refine e3_tendsto_pair' hR (fun k => hmem _ (hf k)) (hmem _ hf₀) ?_
  have h2 : Tendsto (fun k => (∫⁻ x in D, ‖f k x - f₀ x‖ₑ ^ 2) *
      (ENNReal.ofReal Cg ^ 2 * volume Q)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hlim (Or.inr (ENNReal.mul_ne_top (by simp) hQf))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) ?_
  intro k
  have := hbound (fun x => f k x - f₀ x)
    ((hf k).aestronglyMeasurable.sub hf₀.aestronglyMeasurable)
  refine le_trans (le_of_eq ?_) this
  refine lintegral_congr fun p => ?_
  simp only [sub_mul]

theorem e3_cn_memLp (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {Q : Set (E n)}
    (hQ : IsCompact Q) (hQΩ : Q ⊆ S.C.Ω) : MemLp (e3cn c2 c1 c0) 2 (volume.restrict Q) := by
  have h1 : MemLp (fun y => ∑ i, ∑ k, ‖c2 y i k‖) 2 (volume.restrict Q) :=
    memLp_finsetSum Finset.univ fun i _ => memLp_finsetSum Finset.univ fun k _ =>
      (hB.2.1 i k Q hQΩ hQ).norm
  have h2 : MemLp (fun y => ∑ i, ‖c1 y i‖) 2 (volume.restrict Q) :=
    memLp_finsetSum Finset.univ fun i _ => (hB.2.2.1 i Q hQΩ hQ).norm
  have h3 : MemLp (fun y => ‖c0 y‖) 2 (volume.restrict Q) := (hB.2.2.2.1 Q hQΩ hQ).norm
  exact (h1.add h2).add h3

theorem e3_cn_nonneg {c2 : E n → Matrix (Fin n) (Fin n) ℂ} {c1 : E n → Fin n → ℂ}
    {c0 : E n → ℂ} (y : E n) : 0 ≤ e3cn c2 c1 c0 y := by
  unfold e3cn; positivity

/-- `Bφ` for a test function. -/
theorem e3_Bphi (S : Setting n) {c2 : E n → Matrix (Fin n) (Fin n) ℂ}
    {c1 : E n → Fin n → ℂ} {c0 : E n → ℂ} (hB : S.BForm c2 c1 c0) {φ : E n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ S.C.Ω) :
    (∀ y ∉ tsupport φ, S.B φ y = 0) ∧ MemLp (S.B φ) 2 (volume.restrict (tsupport φ)) := by
  set Q := tsupport φ
  have hvan : ∀ y ∉ Q, (∀ i, d1 φ i y = 0) ∧ (∀ i k, d2 φ i k y = 0) ∧ φ y = 0 := by
    intro y hy
    have hev : φ =ᶠ[𝓝 y] 0 := Cross.ev_zero_of_notMem hy
    exact ⟨fun i => PU.d1_eq_zero_of_eventuallyEq hev i,
      fun i k => PU.d2_eq_zero_of_eventuallyEq hev i k, image_eq_zero_of_notMem_tsupport hy⟩
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hvan y hy
    rw [hB.1 φ hφ y]; simp [h1, h2, h3]
  set N : E n → ℝ := fun y => (∑ i, ∑ k, ‖d2 φ i k y‖) + (∑ i, ‖d1 φ i y‖) + ‖φ y‖
  have hN : Continuous N :=
    ((continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun k _ =>
        (Cross.continuous_d2 hφ i k).norm).add
      (continuous_finsetSum Finset.univ fun i _ => (Cross.continuous_d1 hφ i).norm)).add
      hφ.continuous.norm
  obtain ⟨M, hM⟩ := e3_bdd_of_vanish hN hφc fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hvan y hy
    simp [N, h1, h2, h3]
  have hb : ∀ y, ‖S.B φ y‖ ≤ M * e3cn c2 c1 c0 y := by
    intro y
    have hb2 : ∀ i k, ‖d2 φ i k y‖ ≤ M := fun i k => by
      refine le_trans ?_ (hM y)
      have h1 : ‖d2 φ i k y‖ ≤ ∑ k', ‖d2 φ i k' y‖ :=
        Finset.single_le_sum (f := fun k' => ‖d2 φ i k' y‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ k)
      have h2 : ∑ k', ‖d2 φ i k' y‖ ≤ ∑ i', ∑ k', ‖d2 φ i' k' y‖ :=
        Finset.single_le_sum (f := fun i' => ∑ k', ‖d2 φ i' k' y‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      have : 0 ≤ (∑ i, ‖d1 φ i y‖) + ‖φ y‖ := by positivity
      simp only [N]; linarith
    have hb1 : ∀ i, ‖d1 φ i y‖ ≤ M := fun i => by
      refine le_trans ?_ (hM y)
      have h1 : ‖d1 φ i y‖ ≤ ∑ i', ‖d1 φ i' y‖ :=
        Finset.single_le_sum (f := fun i' => ‖d1 φ i' y‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)
      have : 0 ≤ ∑ i, ∑ k, ‖d2 φ i k y‖ := by positivity
      have : 0 ≤ ‖φ y‖ := norm_nonneg _
      simp only [N]; linarith
    have hb0 : ‖φ y‖ ≤ M := by
      refine le_trans ?_ (hM y)
      have : 0 ≤ ∑ i, ∑ k, ‖d2 φ i k y‖ := by positivity
      have : 0 ≤ ∑ i, ‖d1 φ i y‖ := by positivity
      simp only [N]; linarith
    rw [hB.1 φ hφ y]
    calc ‖-(∑ i, ∑ k, c2 y i k * d2 φ i k y) + ∑ i, c1 y i * d1 φ i y + c0 y * φ y‖
        ≤ (∑ i, ∑ k, ‖c2 y i k‖ * M) + (∑ i, ‖c1 y i‖ * M) + ‖c0 y‖ * M := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ?_ ?_)) ?_)
          · rw [norm_neg]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb2 i k) (norm_nonneg _)
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb1 i) (norm_nonneg _)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left hb0 (norm_nonneg _)
      _ = M * e3cn c2 c1 c0 y := by
          simp only [e3cn, ← Finset.sum_mul]; ring
  have hcn := e3_cn_memLp S hB hφc hφΩ
  have hm : AEStronglyMeasurable (S.B φ) (volume.restrict Q) := by
    have heq : S.B φ = fun y =>
        -(∑ i, ∑ k, c2 y i k * d2 φ i k y) + ∑ i, c1 y i * d1 φ i y + c0 y * φ y :=
      funext fun y => hB.1 φ hφ y
    rw [heq]
    refine AEStronglyMeasurable.add (AEStronglyMeasurable.add ?_ ?_) ?_
    · refine AEStronglyMeasurable.neg ?_
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      exact (hB.2.1 i k Q hφΩ hφc).aestronglyMeasurable.mul
        (Cross.continuous_d2 hφ i k).aestronglyMeasurable
    · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      exact (hB.2.2.1 i Q hφΩ hφc).aestronglyMeasurable.mul
        (Cross.continuous_d1 hφ i).aestronglyMeasurable
    · exact (hB.2.2.2.1 Q hφΩ hφc).aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable
  refine (hcn.const_mul M).of_le hm (ae_of_all _ fun y => ?_)
  refine (hb y).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ?_ (e3_cn_nonneg y))]
  exact (norm_nonneg _).trans ((hb y).trans (le_refl _)) |> fun _ =>
    (show 0 ≤ N 0 by positivity).trans (hM 0)

end LocalCalderon.Thm21.Geom
