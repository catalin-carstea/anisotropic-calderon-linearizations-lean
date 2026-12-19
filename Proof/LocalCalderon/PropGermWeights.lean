module

public import Proof.LocalCalderon.PropGermGap
import Mathlib

/-! Existence of the weights `ψ₁, ψ₂` and the gap (TeX 2581–2590): assembly of C4, the polynomial
weights, strictness near the point and the quadratic gap. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.PG
open Set Filter Topology Matrix
open scoped ContDiff

variable {n : ℕ}

theorem eq_sum_axis' (v : E n) : v = ∑ j, v j • (axis j : E n) := by
  ext i
  simp [axis_coord]

theorem clm_expand (L : E n →L[ℝ] ℝ) (v : E n) : L v = ∑ i, v i * L (axis i) := by
  conv_lhs => rw [eq_sum_axis' v]
  simp [map_sum]

theorem prod_expand (L : P n →L[ℝ] ℝ) (W : P n) :
    L W = (∑ i, W.1 i * L (ex i)) + ∑ i, W.2 i * L (ey i) := by
  have : W = ∑ i, W.1 i • (ex i : P n) + ∑ i, W.2 i • (ey i : P n) := by
    refine Prod.ext ?_ ?_
    · conv_lhs => rw [eq_sum_axis' W.1]
      simp [ex, ey, Prod.fst_sum, Prod.snd_sum]
    · conv_lhs => rw [eq_sum_axis' W.2]
      simp [ex, ey, Prod.fst_sum, Prod.snd_sum]
  conv_lhs => rw [this]
  simp [map_sum, map_add]

theorem sum_swap_mul (a b : Fin n → ℝ) (f : Fin n → Fin n → ℝ) :
    ∑ j, a j * ∑ i, b i * f i j = ∑ i, ∑ j, b i * a j * f i j := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bil_expand_E (Hb : E n →L[ℝ] E n →L[ℝ] ℝ) (v : E n) :
    Hb v v = ∑ i, ∑ j, v i * v j * Hb (axis i) (axis j) := by
  have h2 : ∀ j, Hb v (axis j) = ∑ i, v i * Hb (axis i) (axis j) := fun j => by
    have := clm_expand (Hb.flip (axis j)) v
    simpa using this
  rw [clm_expand (Hb v) v]
  simp only [h2]
  rw [sum_swap_mul]

theorem bil_expand_P (Hb : P n →L[ℝ] P n →L[ℝ] ℝ) (W : P n) :
    Hb W W = (∑ i, ∑ j, W.1 i * W.1 j * Hb (ex i) (ex j)) +
      (∑ i, ∑ j, W.1 i * W.2 j * Hb (ex i) (ey j)) +
      (∑ i, ∑ j, W.2 i * W.1 j * Hb (ey i) (ex j)) +
      ∑ i, ∑ j, W.2 i * W.2 j * Hb (ey i) (ey j) := by
  have h1 : ∀ e : P n, Hb W e = (∑ i, W.1 i * Hb (ex i) e) + ∑ i, W.2 i * Hb (ey i) e := fun e =>
    prod_expand (Hb.flip e) W
  rw [prod_expand (Hb W) W]
  simp only [h1, mul_add, Finset.sum_add_distrib]
  rw [sum_swap_mul W.1 W.1 (fun i j => Hb (ex i) (ex j)),
    sum_swap_mul W.1 W.2 (fun i j => Hb (ey i) (ex j)),
    sum_swap_mul W.2 W.1 (fun i j => Hb (ex i) (ey j)),
    sum_swap_mul W.2 W.2 (fun i j => Hb (ey i) (ey j))]
  ring

theorem hess_rho_expand {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ)
    (p W : P n) :
    fderiv ℝ (fderiv ℝ ρ) p W W = QF g₁ g₂ ρ p (fun i => W.1 i) (fun i => W.2 i) +
      (∑ i, ∑ j, W.1 i * W.1 j * ∑ k, christoffel g₁ p.1 k i j * rx ρ p k) +
      ∑ i, ∑ j, W.2 i * W.2 j * ∑ k, christoffel g₂ p.2 k i j * ry ρ p k := by
  rw [bil_expand_P]
  have e1 : ∀ i j, fderiv ℝ (fderiv ℝ ρ) p (ex i) (ex j) =
      hxx g₁ ρ p i j + ∑ k, christoffel g₁ p.1 k i j * rx ρ p k := fun i j => by
    unfold hxx; rw [fderiv_slot_eq hρ]; ring
  have e2 : ∀ i j, fderiv ℝ (fderiv ℝ ρ) p (ex i) (ey j) = hxy ρ p i j := fun i j => by
    unfold hxy; rw [fderiv_slot_eq hρ]
  have e3 : ∀ i j, fderiv ℝ (fderiv ℝ ρ) p (ey i) (ex j) = hxy ρ p j i := fun i j => by
    rw [fderiv_symm hρ, e2]
  have e4 : ∀ i j, fderiv ℝ (fderiv ℝ ρ) p (ey i) (ey j) =
      hyy g₂ ρ p i j + ∑ k, christoffel g₂ p.2 k i j * ry ρ p k := fun i j => by
    unfold hyy; rw [fderiv_slot_eq hρ]; ring
  simp only [e1, e2, e3, e4, QF, mul_add, Finset.sum_add_distrib]
  have hc : ∑ i, ∑ j, W.2 i * W.1 j * hxy ρ p j i = ∑ i, ∑ j, W.1 i * W.2 j * hxy ρ p i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hd : ∑ i, ∑ j, W.1 i * W.2 j * hxy ρ p i j = ∑ i, ∑ j, hxy ρ p i j * W.1 i * W.2 j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he : ∀ (h : Fin n → Fin n → ℝ), ∑ i, ∑ j, W.1 i * W.1 j * h i j = ∑ i, ∑ j, h i j * W.1 i * W.1 j :=
    fun h => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hf : ∀ (h : Fin n → Fin n → ℝ), ∑ i, ∑ j, W.2 i * W.2 j * h i j = ∑ i, ∑ j, h i j * W.2 i * W.2 j :=
    fun h => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hc, he (hxx g₁ ρ p), hf (hyy g₂ ρ p), hd]
  ring

/-- `P + Γ·ℓ`: the Euclidean Hessian matrix of the weight at the centre. -/
def Bm (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (P : Matrix (Fin n) (Fin n) ℝ)
    (ℓ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => P i j + ∑ k, christoffel g x k i j * ℓ k

theorem Bm_symm {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hs : ∀ᶠ z in 𝓝 x, ∀ i j, g z i j = g z j i) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, P i j = P j i) (ℓ : Fin n → ℝ) (i j : Fin n) :
    Bm g x P ℓ i j = Bm g x P ℓ j i := by
  simp only [Bm, Matrix.of_apply, hP i j, christoffel_symm hs _ i j]

theorem d1_center (c : E n) (ℓ : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    d1 (poly c ℓ B) k c = ℓ k := by
  rw [d1_poly]; simp

theorem d2_center {c : E n} {ℓ : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i j, B i j = B j i) (i k : Fin n) : d2 (poly c ℓ B) i k c = B i k := by
  rw [d2_poly, hB k i]; ring

theorem hessM_center {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hs : ∀ᶠ z in 𝓝 x, ∀ i j, g z i j = g z j i) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, P i j = P j i) (ℓ : Fin n → ℝ) (i j : Fin n) :
    hessM g (poly x ℓ (Bm g x P ℓ)) x i j = P i j := by
  simp only [hessM, Matrix.of_apply, d2_center (Bm_symm hs hP ℓ), d1_center]
  simp [Bm]

theorem hess_poly_center {g : E n → Matrix (Fin n) (Fin n) ℝ} {x : E n}
    (hs : ∀ᶠ z in 𝓝 x, ∀ i j, g z i j = g z j i) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : ∀ i j, P i j = P j i) (ℓ : Fin n → ℝ) (v : E n) :
    fderiv ℝ (fderiv ℝ (poly x ℓ (Bm g x P ℓ))) x v v =
      qf P (fun i => v i) (fun i => v i) +
        ∑ i, ∑ j, v i * v j * ∑ k, christoffel g x k i j * ℓ k := by
  rw [bil_expand_E]
  have : ∀ i j, fderiv ℝ (fderiv ℝ (poly x ℓ (Bm g x P ℓ))) x (axis i) (axis j) =
      Bm g x P ℓ i j := fun i j => by
    rw [← fderiv_slot_eq' (contDiff_poly x ℓ (Bm g x P ℓ)) x (axis i) (axis j)]
    exact d2_center (Bm_symm hs hP ℓ) i j
  simp only [this]
  simp only [Bm, Matrix.of_apply, qf, mul_add, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem continuousAt_d1 {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ ∞ f x) (k : Fin n) :
    ContinuousAt (d1 f k) x := by
  unfold d1
  have := (hf.fderiv_right (m := 0) (by simp)).clm_apply (contDiffAt_const (c := (axis k : E n)))
  exact this.continuousAt

theorem continuousAt_christoffel {g : E n → Matrix (Fin n) (Fin n) ℝ} {U : Set (E n)}
    (hU : IsOpen U) (hg : SmoothElliptic U g) {x : E n} (hx : x ∈ U) (k i j : Fin n) :
    ContinuousAt (fun z => christoffel g z k i j) x := by
  have hc : ∀ i j, ContDiffAt ℝ ∞ (fun z => g z i j) x := fun i j =>
    (hg.1 i j).contDiffAt (hU.mem_nhds hx)
  have hgc : ∀ i j, ContinuousAt (fun z => g z i j) x := fun i j => (hc i j).continuousAt
  have hi : ∀ l, ContinuousAt (fun z => (g z)⁻¹ k l) x := fun l =>
    continuousAt_inv_matrix (hg.2 x hx) hgc k l
  have hd : ∀ a b c, ContinuousAt (fun z => d1 (fun w => g w a b) c z) x := fun a b c =>
    continuousAt_d1 (hc a b) c
  unfold christoffel
  fun_prop

theorem symm_nhds {g : E n → Matrix (Fin n) (Fin n) ℝ} {U : Set (E n)} (hU : IsOpen U)
    (hg : SmoothElliptic U g) {x : E n} (hx : x ∈ U) : ∀ᶠ z in 𝓝 x, ∀ i j, g z i j = g z j i := by
  filter_upwards [hU.mem_nhds hx] with z hz i j
  simpa using ((hg.2 z hz).isHermitian.apply i j).symm

/-- The weights `ψ₁, ψ₂` and the gap (TeX 2581–2590). -/
theorem weights {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {U₁ U₂ : Set (E n)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hg₁ : SmoothElliptic U₁ g₁) (hg₂ : SmoothElliptic U₂ g₂)
    {ρ : P n → ℝ} (hρ : ContDiff ℝ ∞ ρ) {p : P n} (hp₁ : p.1 ∈ U₁) (hp₂ : p.2 ∈ U₂)
    (hρ0 : ρ p = 0) (htest : MixedTest g₁ g₂ ρ p) :
    ∃ (ψ₁ ψ₂ : E n → ℝ) (K c r : ℝ), ContDiff ℝ ∞ ψ₁ ∧ ContDiff ℝ ∞ ψ₂ ∧ ψ₁ p.1 = 0 ∧
      ψ₂ p.2 = 0 ∧ (∀ i, d1 ψ₁ i p.1 = rx ρ p i) ∧ (∀ i, d1 ψ₂ i p.2 = ry ρ p i) ∧
      0 < K ∧ 0 < c ∧ 0 < r ∧
      (∀ x ∈ Metric.closedBall p.1 r, StrictAt g₁ ψ₁ x) ∧
      (∀ y ∈ Metric.closedBall p.2 r, StrictAt g₂ ψ₂ y) ∧
      ∀ q ∈ Metric.closedBall p r, ψ₁ q.1 + ψ₂ q.2 + c * (‖q.1 - p.1‖ ^ 2 + ‖q.2 - p.2‖ ^ 2) ≤
        ρ q + K / 2 * (ρ q * ρ q) := by
  have hG₁ := hg₁.2 _ hp₁
  have hG₂ := hg₂.2 _ hp₂
  have hs₁ := symm_nhds hU₁ hg₁ hp₁
  have hs₂ := symm_nhds hU₂ hg₂ hp₂
  obtain ⟨P₁, P₂, K, hK, hP₁s, hP₂s, hc₁, hc₂, hpos⟩ := c4 hρ hG₁ hG₂ hs₁ hs₂ htest
  obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, -⟩ := mixedTest_iff.1 htest
  set ψ₁ := poly p.1 (rx ρ p) (Bm g₁ p.1 P₁ (rx ρ p)) with hψ₁
  set ψ₂ := poly p.2 (ry ρ p) (Bm g₂ p.2 P₂ (ry ρ p)) with hψ₂
  have h₁ : ContDiff ℝ ∞ ψ₁ := contDiff_poly _ _ _
  have h₂ : ContDiff ℝ ∞ ψ₂ := contDiff_poly _ _ _
  have hd₁ : ∀ k, d1 ψ₁ k p.1 = rx ρ p k := fun k => d1_center _ _ _ k
  have hd₂ : ∀ k, d1 ψ₂ k p.2 = ry ρ p k := fun k => d1_center _ _ _ k
  have hr₁ : ∃ i, d1 ψ₁ i p.1 ≠ 0 := ⟨i₁, by rw [hd₁]; exact hi₁⟩
  have hr₂ : ∃ i, d1 ψ₂ i p.2 ≠ 0 := ⟨i₂, by rw [hd₂]; exact hi₂⟩
  have hfun₁ : (fun l => d1 ψ₁ l p.1) = rx ρ p := funext hd₁
  have hfun₂ : (fun l => d1 ψ₂ l p.2) = ry ρ p := funext hd₂
  have st₁ : StrictAt g₁ ψ₁ p.1 :=
    strictAt_of_cone hG₁ hr₁ P₁ (hessM_center hs₁ hP₁s _) (by rw [hfun₁]; exact hc₁)
  have st₂ : StrictAt g₂ ψ₂ p.2 :=
    strictAt_of_cone hG₂ hr₂ P₂ (hessM_center hs₂ hP₂s _) (by rw [hfun₂]; exact hc₂)
  have hn₁ := strictAt_nhds h₁ hG₁ (fun i j => ((hg₁.1 i j).contDiffAt (hU₁.mem_nhds hp₁)).continuousAt)
    (fun k i j => continuousAt_christoffel hU₁ hg₁ hp₁ k i j) hr₁ st₁
  have hn₂ := strictAt_nhds h₂ hG₂ (fun i j => ((hg₂.1 i j).contDiffAt (hU₂.mem_nhds hp₂)).continuousAt)
    (fun k i j => continuousAt_christoffel hU₂ hg₂ hp₂ k i j) hr₂ st₂
  obtain ⟨ε₁, hε₁, hε₁'⟩ := Metric.eventually_nhds_iff_ball.1 hn₁
  obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff_ball.1 hn₂
  -- the gap
  have hθ0 : theta ρ ψ₁ ψ₂ K p = 0 := by
    simp [theta, hρ0, hψ₁, hψ₂, poly_center]
  have hdρ : ∀ W : P n, fderiv ℝ ρ p W = (∑ i, W.1 i * rx ρ p i) + ∑ i, W.2 i * ry ρ p i :=
    fun W => prod_expand (fderiv ℝ ρ p) W
  have hdψ₁ : ∀ v : E n, fderiv ℝ ψ₁ p.1 v = ∑ i, v i * rx ρ p i := fun v => by
    rw [clm_expand (fderiv ℝ ψ₁ p.1) v]
    exact Finset.sum_congr rfl fun i _ => by rw [← hd₁ i]; rfl
  have hdψ₂ : ∀ v : E n, fderiv ℝ ψ₂ p.2 v = ∑ i, v i * ry ρ p i := fun v => by
    rw [clm_expand (fderiv ℝ ψ₂ p.2) v]
    exact Finset.sum_congr rfl fun i _ => by rw [← hd₂ i]; rfl
  have hDθ0 : fderiv ℝ (theta ρ ψ₁ ψ₂ K) p = 0 := by
    refine ContinuousLinearMap.ext fun W => ?_
    rw [fderiv_theta_apply hρ h₁ h₂ K p W, hρ0, hdρ, hdψ₁, hdψ₂]
    simp
  have hHpos : ∀ W : P n, W ≠ 0 → 0 < fderiv ℝ (fderiv ℝ (theta ρ ψ₁ ψ₂ K)) p W W := by
    intro W hW
    rw [theta_hess hρ h₁ h₂ K hρ0, hess_rho_expand hρ g₁ g₂ p W, hψ₁, hψ₂,
      hess_poly_center hs₁ hP₁s (rx ρ p) W.1, hess_poly_center hs₂ hP₂s (ry ρ p) W.2, hdρ]
    have hne : (fun i => W.1 i) ≠ 0 ∨ (fun i => W.2 i) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply hW
      refine Prod.ext ?_ ?_
      · ext i; exact congrFun hcon.1 i
      · ext i; exact congrFun hcon.2 i
    have := hpos _ _ hne
    have hdot : (rx ρ p ⬝ᵥ fun i => W.1 i) + (ry ρ p ⬝ᵥ fun i => W.2 i) =
        (∑ i, W.1 i * rx ρ p i) + ∑ i, W.2 i * ry ρ p i := by
      simp only [dotProduct]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdot] at this
    linarith
  obtain ⟨c, r₃, hc, hr₃, -, hlow⟩ := Taylor.exists_quadratic_lower_of_hessian_positive
    isOpen_univ (contDiff_theta hρ h₁ h₂ K).contDiffOn (mem_univ p) hθ0 hDθ0 hHpos
  refine ⟨ψ₁, ψ₂, K, c / 2, min r₃ (min (ε₁ / 2) (ε₂ / 2)), h₁, h₂, ?_, ?_, hd₁, hd₂, hK,
    by positivity, by positivity, ?_, ?_, ?_⟩
  · simp [hψ₁, poly_center]
  · simp [hψ₂, poly_center]
  · intro x hx
    refine hε₁' x ?_
    rw [Metric.mem_ball]
    have := Metric.mem_closedBall.1 hx
    have h2 : min r₃ (min (ε₁ / 2) (ε₂ / 2)) ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  · intro y hy
    refine hε₂' y ?_
    rw [Metric.mem_ball]
    have := Metric.mem_closedBall.1 hy
    have h2 : min r₃ (min (ε₁ / 2) (ε₂ / 2)) ≤ ε₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  · intro q hq
    have hq3 : q ∈ Metric.closedBall p r₃ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hq
    have h := hlow q hq3
    unfold theta at h
    have hn1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by
      have := norm_fst_le (q - p)
      simpa using this
    have hn2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := by
      have := norm_snd_le (q - p)
      simpa using this
    have hsq : ‖q.1 - p.1‖ ^ 2 + ‖q.2 - p.2‖ ^ 2 ≤ 2 * ‖q - p‖ ^ 2 := by
      have a1 : ‖q.1 - p.1‖ ^ 2 ≤ ‖q - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
      have a2 : ‖q.2 - p.2‖ ^ 2 ≤ ‖q - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
      linarith
    nlinarith

end LocalCalderon.Thm21.PG
