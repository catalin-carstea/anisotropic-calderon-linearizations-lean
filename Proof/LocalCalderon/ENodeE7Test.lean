module

public import Proof.LocalCalderon.ENodeE7Taylor
import Proof.LocalCalderon.InteriorH2Calc
import Proof.LocalCalderon.InteriorH2Setup
import Proof.LocalCalderon.ProductUCPTranspose
import Mathlib

/-! # E7: from integral tests to pointwise jets

Local integration by parts in a ball, iterated coordinate derivatives `dL` (on the function)
and `dR` (on the test), scaled bumps `bumpS η y ε`, vanishing moments and the point
evaluation `|∫ G · bumpS - G(y)| ≤ M ε^{N+1} ∫ |η|`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.E7
open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-! ## Local integration by parts -/

theorem tsupport_d1_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E n → F)
    (k : Fin n) : tsupport (d1 g k) ⊆ tsupport g :=
  tsupport_fderiv_apply_subset ℝ (axis k)

theorem ibp_loc {c : E n} {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) {f g : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f (ball c ρ)) (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ closedBall c r)
    (k : Fin n) : ∫ x, f x * d1 g k x = -∫ x, d1 f k x * g x := by
  let χ : ContDiffBump c := ⟨(2 * r + ρ) / 3, (r + 2 * ρ) / 3, by linarith, by linarith⟩
  let fc : E n → ℂ := fun x => ((χ x : ℝ) : ℂ) * f x
  have hχc : ContDiff ℝ ∞ (fun x => ((χ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hχs : tsupport (fun x => ((χ x : ℝ) : ℂ)) ⊆ ball c ρ := by
    have : tsupport (fun x => ((χ x : ℝ) : ℂ)) = tsupport χ := by
      simp [tsupport, Function.support]
    rw [this, χ.tsupport_eq]
    exact closedBall_subset_ball (by simp [χ]; linarith)
  have hfc : ContDiff ℝ ∞ fc :=
    IH.contDiff_of_ts isOpen_ball (hχc.contDiffOn.mul hf)
      (tsupport_mul_subset_left.trans hχs)
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall c r).of_isClosed_subset (isClosed_tsupport g) hgs
  have hone : ∀ x ∈ ball c ((2 * r + ρ) / 3), fc x = f x := by
    intro x hx
    simp only [fc]
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx)]; simp
  have hin : ∀ x ∈ tsupport g, ball c ((2 * r + ρ) / 3) ∈ 𝓝 x := fun x hx =>
    isOpen_ball.mem_nhds (by
      have := hgs hx; rw [mem_closedBall] at this; rw [mem_ball]; linarith)
  have h := IH.ibp (hfc.of_le (by simp)) (hg.of_le (by simp)) hgc k
  have e1 : (fun x => fc x * d1 g k x) = fun x => f x * d1 g k x := by
    funext x
    by_cases hx : x ∈ tsupport g
    · rw [hone x (mem_of_mem_nhds (hin x hx))]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_d1_subset g k h))]; simp
  have e2 : (fun x => d1 fc k x * g x) = fun x => d1 f k x * g x := by
    funext x
    by_cases hx : x ∈ tsupport g
    · have hev : fc =ᶠ[𝓝 x] f := Filter.mem_of_superset (hin x hx) fun z hz => hone z hz
      unfold d1; rw [hev.fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  rw [e1, e2] at h
  exact h

/-! ## Iterated coordinate derivatives -/

/-- `dL k r g = ∂_{r 0} ∂_{r 1} ⋯ g` (outer index first). -/
def dL : (k : ℕ) → (Fin k → Fin n) → (E n → ℂ) → E n → ℂ
  | 0, _, g => g
  | k + 1, r, g => d1 (dL k (Fin.tail r) g) (r 0)

/-- `dR k r g`: the same derivatives applied innermost-first (for test functions). -/
def dR : (k : ℕ) → (Fin k → Fin n) → (E n → ℂ) → E n → ℂ
  | 0, _, g => g
  | k + 1, r, g => dR k (Fin.tail r) (d1 g (r 0))

theorem contDiffOn_dL {O : Set (E n)} (hO : IsOpen O) {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f O) : ∀ (k : ℕ) (r : Fin k → Fin n), ContDiffOn ℝ ∞ (dL k r f) O
  | 0, _ => hf
  | k + 1, r => PU.contDiffOn_d1 hO (contDiffOn_dL hO hf k (Fin.tail r)) (r 0)

theorem contDiff_dR : ∀ (k : ℕ) (r : Fin k → Fin n) {g : E n → ℂ}, ContDiff ℝ ∞ g →
    ContDiff ℝ ∞ (dR k r g)
  | 0, _, _, hg => hg
  | k + 1, r, _, hg => contDiff_dR k (Fin.tail r) (IH.contDiff_d1_top hg (r 0))

theorem tsupport_dR : ∀ (k : ℕ) (r : Fin k → Fin n) (g : E n → ℂ),
    tsupport (dR k r g) ⊆ tsupport g
  | 0, _, _ => le_rfl
  | k + 1, r, g => (tsupport_dR k (Fin.tail r) (d1 g (r 0))).trans (tsupport_d1_subset g (r 0))

theorem ibp_iter {c : E n} {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f (ball c ρ)) : ∀ (k : ℕ) (q : Fin k → Fin n) {g : E n → ℂ},
    ContDiff ℝ ∞ g → tsupport g ⊆ closedBall c r →
    ∫ x, f x * dR k q g x = (-1) ^ k * ∫ x, dL k q f x * g x
  | 0, _, _, _, _ => by simp [dR, dL]
  | k + 1, q, g, hg, hgs => by
    have ih := ibp_iter hr hrρ hf k (Fin.tail q) (IH.contDiff_d1_top hg (q 0))
      ((tsupport_d1_subset g (q 0)).trans hgs)
    have h2 := ibp_loc hr hrρ (contDiffOn_dL isOpen_ball hf k (Fin.tail q)) hg hgs (q 0)
    simp only [dR, dL]
    rw [ih, h2, pow_succ]; ring

theorem norm_iteratedFDeriv_d1_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} {x : E n} {b : ℕ} (hf : ContDiffAt ℝ (b + 1) f x) (i : Fin n) :
    ‖iteratedFDeriv ℝ b (d1 f i) x‖ ≤ ‖iteratedFDeriv ℝ (b + 1) f x‖ := by
  have hfd : ContDiffAt ℝ b (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  have h := (ContinuousLinearMap.apply ℝ F (axis i)).norm_iteratedFDeriv_comp_left hfd le_rfl
  have hL : ‖ContinuousLinearMap.apply ℝ F (axis i)‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_)
    simp only [ContinuousLinearMap.apply_apply]
    refine (T.le_opNorm _).trans ?_
    rw [show ‖(axis i : E n)‖ = 1 by simp [axis]]; simp
  rw [norm_iteratedFDeriv_fderiv] at h
  calc ‖iteratedFDeriv ℝ b (d1 f i) x‖
      = ‖iteratedFDeriv ℝ b (⇑(ContinuousLinearMap.apply ℝ F (axis i)) ∘ fderiv ℝ f) x‖ := rfl
    _ ≤ _ := h
    _ ≤ 1 * ‖iteratedFDeriv ℝ (b + 1) f x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = _ := one_mul _

theorem norm_iteratedFDeriv_dR_le : ∀ (k : ℕ) (q : Fin k → Fin n) {g : E n → ℂ},
    ContDiff ℝ ∞ g → ∀ (b : ℕ) (x : E n),
    ‖iteratedFDeriv ℝ b (dR k q g) x‖ ≤ ‖iteratedFDeriv ℝ (b + k) g x‖
  | 0, _, _, _, b, x => le_rfl
  | k + 1, q, g, hg, b, x => by
    refine (norm_iteratedFDeriv_dR_le k (Fin.tail q) (IH.contDiff_d1_top hg (q 0)) b x).trans ?_
    rw [← add_assoc]
    exact norm_iteratedFDeriv_d1_le (hg.contDiffAt.of_le (by exact_mod_cast le_top)) (q 0)

theorem norm_iteratedFDeriv_dL_le {O : Set (E n)} (hO : IsOpen O) {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f O) : ∀ (k : ℕ) (q : Fin k → Fin n) (b : ℕ) (x : E n), x ∈ O →
    ‖iteratedFDeriv ℝ b (dL k q f) x‖ ≤ ‖iteratedFDeriv ℝ (b + k) f x‖
  | 0, _, b, x, _ => le_rfl
  | k + 1, q, b, x, hx => by
    have h1 := norm_iteratedFDeriv_d1_le (b := b)
      (((contDiffOn_dL hO hf k (Fin.tail q)).contDiffAt (hO.mem_nhds hx)).of_le
        (by exact_mod_cast le_top)) (q 0)
    refine h1.trans ?_
    have := norm_iteratedFDeriv_dL_le hO hf k (Fin.tail q) (b + 1) x hx
    rwa [show b + 1 + k = b + (k + 1) by ring] at this

theorem iteratedFDeriv_axis {O : Set (E n)} (hO : IsOpen O) {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f O) : ∀ (k : ℕ) (q : Fin k → Fin n) (z : E n), z ∈ O →
    iteratedFDeriv ℝ k f z (fun j => axis (q j)) = dL k q f z
  | 0, _, z, _ => by simp [dL]
  | k + 1, q, z, hz => by
    rw [iteratedFDeriv_succ_apply_left]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z :=
      ((hf.contDiffAt (hO.mem_nhds hz)).iteratedFDeriv_right (m := 1) (i := k)
        (by exact_mod_cast le_top)).differentiableAt (by simp)
    rw [← fderiv_continuousMultilinear_apply_const_apply hd]
    have hev : (fun w => iteratedFDeriv ℝ k f w (Fin.tail (fun j => axis (q j)))) =ᶠ[𝓝 z]
        dL k (Fin.tail q) f := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact iteratedFDeriv_axis hO hf k (Fin.tail q) w hw
    simp only [dL, d1]
    rw [hev.fderiv_eq]

theorem axis_expand (x : E n) : x = ∑ i, x i • (axis i : E n) := by
  ext j
  simp [axis, Pi.single_apply]

/-- A multilinear map is bounded by its values on coordinate vectors. -/
theorem norm_le_sum_axis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) F) :
    ‖M‖ ≤ ∑ q : Fin k → Fin n, ‖M (fun j => axis (q j))‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  have hm : M m = ∑ q : Fin k → Fin n, (∏ j, m j (q j)) • M (fun j => axis (q j)) := by
    conv_lhs => rw [show m = fun j => ∑ i, m j i • (axis i : E n) from
      funext fun j => axis_expand (m j)]
    rw [M.map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [M.map_smul_univ]
  rw [hm, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => PiLp.norm_apply_le (m j) (q j)

theorem norm_iteratedFDeriv_le_sum_dL {O : Set (E n)} (hO : IsOpen O) {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f O) (k : ℕ) {z : E n} (hz : z ∈ O) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ ∑ q : Fin k → Fin n, ‖dL k q f z‖ := by
  refine (norm_le_sum_axis _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [iteratedFDeriv_axis hO hf k q z hz]

/-! ## Scaled bumps -/

/-- `bumpS η y ε x = ε^{-n} η((x - y)/ε)`. -/
def bumpS (η : E n → ℝ) (y : E n) (ε : ℝ) : E n → ℂ :=
  fun x => (((ε ^ n)⁻¹ * η (ε⁻¹ • (x - y)) : ℝ) : ℂ)

theorem contDiff_bumpS {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (y : E n) (ε : ℝ) :
    ContDiff ℝ ∞ (bumpS η y ε) := by
  unfold bumpS
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hη.comp
    ((contDiff_id.sub contDiff_const).const_smul _)))

theorem tsupport_bumpS {η : E n → ℝ} (hη : tsupport η ⊆ ball 0 1) (y : E n) {ε : ℝ}
    (hε : 0 < ε) : tsupport (bumpS η y ε) ⊆ closedBall y ε := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have h1 : η (ε⁻¹ • (x - y)) ≠ 0 := by
    intro h; apply hx; simp [bumpS, h]
  have h2 := hη (subset_tsupport η h1)
  rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε] at h2
  rw [mem_closedBall, dist_eq_norm]
  have := (inv_mul_lt_iff₀ hε).1 h2
  linarith

theorem norm_iteratedFDeriv_bumpS_le {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (y : E n) {ε : ℝ}
    (hε : 0 < ε) (a : ℕ) (x : E n) :
    ‖iteratedFDeriv ℝ a (bumpS η y ε) x‖ ≤
      (ε ^ n)⁻¹ * (ε⁻¹) ^ a * ‖iteratedFDeriv ℝ a η (ε⁻¹ • (x - y))‖ := by
  let g : E n →L[ℝ] E n := ε⁻¹ • ContinuousLinearMap.id ℝ (E n)
  let L : ℝ →L[ℝ] ℂ := ((ε ^ n)⁻¹ : ℝ) • Complex.ofRealCLM
  have hfun : bumpS η y ε = fun x => L ((η ∘ g) (x - y)) := by
    funext x; simp [bumpS, L, g]
  have hηg : ContDiff ℝ ∞ (η ∘ g) := hη.comp g.contDiff
  have hsh : ContDiff ℝ ∞ (fun x => (η ∘ g) (x - y)) := hηg.comp (contDiff_id.sub contDiff_const)
  rw [hfun]
  have h1 := L.norm_iteratedFDeriv_comp_left (hsh.contDiffAt (x := x)) (n := a)
    (by exact_mod_cast le_top)
  have hL : ‖L‖ ≤ (ε ^ n)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
    simp [L, abs_of_pos hε]
  have h2 : iteratedFDeriv ℝ a (fun x => (η ∘ g) (x - y)) x =
      iteratedFDeriv ℝ a (η ∘ g) (x - y) := iteratedFDeriv_comp_sub a y x
  have h3 := g.iteratedFDeriv_comp_right hη (x - y) (i := a) (by exact_mod_cast le_top)
  have hg : ‖g‖ ≤ ε⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
    simp [g, norm_smul, abs_of_pos hε]
  have h4 : ‖iteratedFDeriv ℝ a (η ∘ g) (x - y)‖ ≤
      ‖iteratedFDeriv ℝ a η (ε⁻¹ • (x - y))‖ * (ε⁻¹) ^ a := by
    rw [h3]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (le_of_eq (by simp [g])) (pow_le_pow_left₀ (norm_nonneg _) hg a)
      (by positivity) (norm_nonneg _)
  calc ‖iteratedFDeriv ℝ a (fun x => L ((η ∘ g) (x - y))) x‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ a (fun x => (η ∘ g) (x - y)) x‖ := h1
    _ ≤ (ε ^ n)⁻¹ * (‖iteratedFDeriv ℝ a η (ε⁻¹ • (x - y))‖ * (ε⁻¹) ^ a) := by
        rw [h2]; exact mul_le_mul hL h4 (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem exists_bound_iteratedFDeriv {η : E n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (a : ℕ) : ∃ C, ∀ w, ‖iteratedFDeriv ℝ a η w‖ ≤ C := by
  have hc : Continuous (fun w => ‖iteratedFDeriv ℝ a η w‖) :=
    (hη.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hs : HasCompactSupport (fun w => ‖iteratedFDeriv ℝ a η w‖) :=
    (hηc.iteratedFDeriv a).norm
  obtain ⟨C, hC⟩ := hc.bddAbove_range_of_hasCompactSupport hs
  exact ⟨C, fun w => hC ⟨w, rfl⟩⟩

/-- `C²`-norm of a derivative of a scaled bump. -/
theorem c2norm_dR_bumpS_le {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) {Cη : ℝ}
    (hCη : ∀ a ≤ 5, ∀ w, ‖iteratedFDeriv ℝ a η w‖ ≤ Cη) (y : E n) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {k : ℕ} (hk : k ≤ 3) (q : Fin k → Fin n) :
    c2norm (dR k q (bumpS η y ε)) ≤ ENNReal.ofReal (3 * Cη * (ε⁻¹) ^ (n + 5)) := by
  have hb := contDiff_bumpS hη y ε
  have hone : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε, hε1⟩
  have hterm : ∀ b ≤ 2, ∀ x, ‖iteratedFDeriv ℝ b (dR k q (bumpS η y ε)) x‖ ≤
      Cη * (ε⁻¹) ^ (n + 5) := by
    intro b hb2 x
    refine (norm_iteratedFDeriv_dR_le k q hb b x).trans ?_
    refine (norm_iteratedFDeriv_bumpS_le hη y hε (b + k) x).trans ?_
    have hC := hCη (b + k) (by omega) (ε⁻¹ • (x - y))
    have hCη0 : 0 ≤ Cη := (norm_nonneg _).trans hC
    have e1 : (ε ^ n)⁻¹ = (ε⁻¹) ^ n := (inv_pow ε n).symm
    rw [e1]
    calc (ε⁻¹) ^ n * (ε⁻¹) ^ (b + k) * ‖iteratedFDeriv ℝ (b + k) η (ε⁻¹ • (x - y))‖
        ≤ (ε⁻¹) ^ n * (ε⁻¹) ^ (b + k) * Cη := by gcongr
      _ = Cη * (ε⁻¹) ^ (n + (b + k)) := by rw [pow_add]; ring
      _ ≤ Cη * (ε⁻¹) ^ (n + 5) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by omega)) hCη0
  unfold c2norm
  refine iSup_le fun x => ?_
  have e0 := hterm 0 (by norm_num) x
  have e1 := hterm 1 (by norm_num) x
  have e2 := hterm 2 le_rfl x
  rw [norm_iteratedFDeriv_zero] at e0
  rw [norm_iteratedFDeriv_one] at e1
  have hCn : 0 ≤ Cη * (ε⁻¹) ^ (n + 5) := (norm_nonneg _).trans e0
  rw [show 3 * Cη * (ε⁻¹) ^ (n + 5) =
    Cη * (ε⁻¹) ^ (n + 5) + Cη * (ε⁻¹) ^ (n + 5) + Cη * (ε⁻¹) ^ (n + 5) by ring,
    ENNReal.ofReal_add (by positivity) hCn, ENNReal.ofReal_add hCn hCn]
  gcongr
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal e0
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal e1
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal e2

end LocalCalderon.Thm21.Geom.E7
