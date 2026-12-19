module

public import Proof.LocalCalderon.DirichletAbstract
import Mathlib

@[expose] public section
noncomputable section

namespace LocalCalderon.Global.CapPotential
open Set Filter
open scoped InnerProductSpace Topology

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Compactness upgrades a bounded approximate null sequence to norm convergence. -/
theorem compact_null_sequence (B : H →L[ℂ] H) (K : H →L[ℂ] V)
    (hK : IsCompactOperator K) {c C : ℝ} (hc : 0 < c)
    (hG : ∀ u, c * ‖u‖ ^ 2 ≤ (⟪B u, u⟫_ℂ).re + C * ‖K u‖ ^ 2)
    (u : ℕ → H) (hu : ∀ k, ‖u k‖ = 1)
    (hBu : Tendsto (B ∘ u) atTop (𝓝 0)) :
    ∃ x : H, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (u ∘ ψ) atTop (𝓝 x) := by
  have hcpt := (isCompactOperator_iff_isCompact_closure_image_ball K.toLinearMap
    (show (0 : ℝ) < 2 by norm_num)).1 hK
  obtain ⟨z, -, ψ, hψ, hz⟩ := hcpt.tendsto_subseq (x := K ∘ u) fun k =>
    subset_closure ⟨u k, by simp [Metric.mem_ball, hu], rfl⟩
  have hB := hBu.comp hψ.tendsto_atTop
  let v := u ∘ ψ
  have hKv : Tendsto (K ∘ v) atTop (𝓝 z) := hz
  have hBv : Tendsto (B ∘ v) atTop (𝓝 0) := hB
  have hvc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδ : 0 < c * ε ^ 2 / (8 * (|C| + 1)) := by positivity
    have hδ' : 0 < min 1 (c * ε ^ 2 / (8 * (|C| + 1))) := lt_min zero_lt_one hδ
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hKv) _ hδ'
    obtain ⟨L, hL⟩ := (Metric.tendsto_atTop.mp hBv) _ (show 0 < c * ε ^ 2 / 8 by positivity)
    refine ⟨max N L, fun i hi j hj => ?_⟩
    have hiN := le_trans (le_max_left N L) hi
    have hjN := le_trans (le_max_left N L) hj
    have hiL := le_trans (le_max_right N L) hi
    have hjL := le_trans (le_max_right N L) hj
    have hv (k) : ‖v k‖ = 1 := hu _
    have hvij : ‖v i - v j‖ ≤ 2 := by
      calc
        _ ≤ ‖v i‖ + ‖v j‖ := norm_sub_le _ _
        _ = 2 := by rw [hv, hv]; norm_num
    have hbij : ‖B (v i - v j)‖ < c * ε ^ 2 / 4 := by
      rw [map_sub]
      have ha := hL i hiL
      have hb := hL j hjL
      change dist (B (v i)) 0 < _ at ha
      change dist (B (v j)) 0 < _ at hb
      rw [dist_zero_right] at ha hb
      linarith [norm_sub_le (B (v i)) (B (v j))]
    have hki : dist (K (v i)) z < min 1 (c * ε ^ 2 / (8 * (|C| + 1))) := hN i hiN
    have hkj : dist (K (v j)) z < min 1 (c * ε ^ 2 / (8 * (|C| + 1))) := hN j hjN
    have hkd := dist_triangle_right (K (v i)) (K (v j)) z
    rw [dist_eq_norm, ← map_sub] at hkd
    have hk1 : ‖K (v i - v j)‖ < 2 := by
      linarith [hki.trans_le (min_le_left ..), hkj.trans_le (min_le_left ..)]
    have hk2 : ‖K (v i - v j)‖ < c * ε ^ 2 / (4 * (|C| + 1)) := by
      have he : c * ε ^ 2 / (4 * (|C| + 1)) = 2 * (c * ε ^ 2 / (8 * (|C| + 1))) := by
        have hd : |C| + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [he]
      linarith only [hkd, hki.trans_le (min_le_right ..), hkj.trans_le (min_le_right ..)]
    have hk3 : ‖K (v i - v j)‖ * (4 * (|C| + 1)) < c * ε ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp hk2
    have hinner : (⟪B (v i - v j), v i - v j⟫_ℂ).re < c * ε ^ 2 / 2 := by
      calc
        _ ≤ ‖B (v i - v j)‖ * ‖v i - v j‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ ‖B (v i - v j)‖ * 2 :=
          mul_le_mul_of_nonneg_left hvij (norm_nonneg _)
        _ < _ := by linarith
    have hpot : C * ‖K (v i - v j)‖ ^ 2 < c * ε ^ 2 / 2 := by
      calc
        _ ≤ |C| * ‖K (v i - v j)‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ |C| * (‖K (v i - v j)‖ * 2) := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk1.le (norm_nonneg _)) (abs_nonneg _)
        _ ≤ (|C| + 1) * (‖K (v i - v j)‖ * 2) := by gcongr; linarith
        _ < _ := by linarith
    rw [dist_eq_norm]
    by_contra! hh
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hh 2) hc.le
    linarith [hG (v i - v j)]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hvc
  exact ⟨x, ψ, hψ, hx⟩


/-- A perturbation with nondegenerate pairing on the null spaces eliminates the kernel
for every sufficiently small nonzero real parameter. -/
theorem small_perturbation (B D : H →L[ℂ] H) (K : H →L[ℂ] V)
    (hK : IsCompactOperator K) {c C : ℝ} (hc : 0 < c)
    (hG : ∀ u, c * ‖u‖ ^ 2 ≤ (⟪B u, u⟫_ℂ).re + C * ‖K u‖ ^ 2)
    (hpair : ∀ u, B u = 0 → (∀ w, (∀ x, ⟪B x, w⟫_ℂ = 0) →
      ⟪D u, w⟫_ℂ = 0) → u = 0) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε →
      ∀ u, B u + (t : ℂ) • D u = 0 → u = 0 := by
  classical
  by_contra! h
  let r : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  choose t ht ht' u hu hne using fun k => h (r k) (hr k)
  let v : ℕ → H := fun k => ((‖u k‖ : ℂ)⁻¹) • u k
  have hv (k : ℕ) : ‖v k‖ = 1 := by
    dsimp [v]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne k))
  have he (k : ℕ) : B (v k) + (t k : ℂ) • D (v k) = 0 := by
    simp only [v, map_smul, smul_comm (t k : ℂ) ((‖u k‖ : ℂ)⁻¹), ← smul_add, hu, smul_zero]
  have hrt : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have htt : Tendsto t atTop (𝓝 0) := squeeze_zero (fun k => (ht k).le) (fun k => (ht' k).le) hrt
  have hBv : Tendsto (B ∘ v) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (g := fun k => t k * ‖D‖) (fun _ => norm_nonneg _) (fun k => ?_) ?_
    · change ‖B (v k)‖ ≤ t k * ‖D‖
      rw [eq_neg_of_add_eq_zero_left (he k), norm_neg, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (ht k)]
      exact mul_le_mul_of_nonneg_left (by simpa [hv] using D.le_opNorm (v k)) (ht k).le
    · simpa using htt.mul_const ‖D‖
  obtain ⟨x, ψ, hψ, hx⟩ := compact_null_sequence B K hK hc hG v hv hBv
  have hBx : B x = 0 :=
    tendsto_nhds_unique (B.continuous.continuousAt.tendsto.comp hx) (hBv.comp hψ.tendsto_atTop)
  have hnorm : ‖x‖ = 1 := tendsto_nhds_unique (hx.norm) (by simp [hv])
  have hDx (w : H) (hw : ∀ y, ⟪B y, w⟫_ℂ = 0) : ⟪D x, w⟫_ℂ = 0 := by
    have hz (k : ℕ) : ⟪D (v k), w⟫_ℂ = 0 := by
      have hh := congrArg (fun y => ⟪y, w⟫_ℂ) (he k)
      simp only [inner_add_left, hw, zero_add, inner_smul_left, inner_zero_left] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by simpa using (ht k).ne')
    have hlim : Tendsto (fun k => ⟪D (v (ψ k)), w⟫_ℂ) atTop (𝓝 ⟪D x, w⟫_ℂ) := (D.continuous.continuousAt.tendsto.comp hx).inner tendsto_const_nhds
    exact tendsto_nhds_unique hlim (by simp [hz])
  have hx0 := hpair x hBx hDx
  simp [hx0] at hnorm


/-- The same elimination criterion in the bilinear convention of the Dirichlet forms. -/
theorem small_bilinear_perturbation (σ : H ≃ₗᵢ⋆[ℂ] H) (hσ : ∀ u, σ (σ u) = u)
    (B D : H →L[ℂ] H →L[ℂ] ℂ) (K : H →L[ℂ] V)
    (hK : IsCompactOperator K) {c C : ℝ} (hc : 0 < c)
    (hG : ∀ u, c * ‖u‖ ^ 2 ≤ (B u (σ u)).re + C * ‖K u‖ ^ 2)
    (hpair : ∀ u, (∀ v, B u v = 0) → (∀ w, (∀ x, B x w = 0) → D u w = 0) → u = 0) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 < t → t < ε →
      ∀ u, (∀ v, B u v + (t : ℂ) * D u v = 0) → u = 0 := by
  have hg : ∀ u, c * ‖u‖ ^ 2 ≤ (⟪(bilinOp σ B).adjoint u, u⟫_ℂ).re + C * ‖K u‖ ^ 2 := by
    intro u
    rw [inner_adjoint_bilinOp]
    simpa using hG u
  have hp : ∀ u, (bilinOp σ B).adjoint u = 0 →
      (∀ w, (∀ x, ⟪(bilinOp σ B).adjoint x, w⟫_ℂ = 0) →
        ⟪(bilinOp σ D).adjoint u, w⟫_ℂ = 0) → u = 0 := by
    intro u hu h
    refine hpair u ((adjoint_bilinOp_eq_zero_iff σ B hσ u).mp hu) fun w hw => ?_
    have hz := h (σ w) fun x => by rw [inner_adjoint_bilinOp, hσ, hw]; simp
    rw [inner_adjoint_bilinOp, hσ] at hz
    simpa using hz
  obtain ⟨ε, hε, h⟩ := small_perturbation _ _ K hK hc hg hp
  refine ⟨ε, hε, fun t ht htε u hu => h t ht htε u ?_⟩
  apply ext_inner_right ℂ
  intro w
  have he := congrArg (starRingEnd ℂ) (hu (σ w))
  rw [map_add, map_mul, map_zero] at he
  rw [inner_add_left, inner_smul_left, inner_adjoint_bilinOp, inner_adjoint_bilinOp, inner_zero_left]
  exact he

/-- Pointwise difference of two bounded complex bilinear forms. -/
def bilinearDifference (B D : H →L[ℂ] H →L[ℂ] ℂ) : H →L[ℂ] H →L[ℂ] ℂ := B - D

theorem bilinearDifference_apply (B D : H →L[ℂ] H →L[ℂ] ℂ) (a b : H) :
    bilinearDifference B D a b = B a b - D a b := rfl

end LocalCalderon.Global.CapPotential

#print axioms LocalCalderon.Global.CapPotential.small_bilinear_perturbation
