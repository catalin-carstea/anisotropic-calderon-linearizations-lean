module

public import Proof.LocalCalderon.ENodeC8MTCore
public import Proof.LocalCalderon.PropGermWeights
import Mathlib

/-! # C8 levels `c > 0`: the mixed test for `ρ_c = c ‖x - y‖_{g₁(0)} - ρ_I(y)`

Calculus of the level function (`level_formula`, `level_rx`, `level_ry`, `level_QF`), the bridge
`mixedTest_of_MTB` from the matrix form, and the main result `mixedTest_level`: near the origin,
uniformly in `c ∈ [δ, A]`, every smooth `ρ` agreeing near `p = (x, y)` with
`c ‖x - y‖_{g₁(0)} - ρ_I(y)` satisfies `MixedTest g₁ g₂ ρ p` when `x ≠ y` and `ρ_I(y) ≤ ρ_I(x)`. -/

@[expose] public section
noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.MT
open Filter Topology

/-- Second derivative along a line, in `HasDerivAt` form. -/
theorem line_deriv2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {p : F}
    (hg : ContDiffAt ℝ 2 g p) (W : F) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => g (p + t • W)) (fderiv ℝ g (p + t • W) W) t) ∧
    HasDerivAt (fun t : ℝ => fderiv ℝ g (p + t • W) W) (fderiv ℝ (fderiv ℝ g) p W W) 0 := by
  have hev : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ g z := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hline : Tendsto (fun t : ℝ => p + t • W) (𝓝 0) (𝓝 p) := by
    have : Continuous (fun t : ℝ => p + t • W) := by fun_prop
    simpa using this.tendsto 0
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • W) W t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const W).const_add p
  refine ⟨?_, ?_⟩
  · filter_upwards [hline.eventually hev] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hl t)
  · have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ g (p + t • W)) (fderiv ℝ (fderiv ℝ g) p W) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0) (by simp)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) W)
    simpa using this

theorem line_second {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {p : F}
    (hg : ContDiffAt ℝ 2 g p) (W : F) :
    deriv (deriv (fun t : ℝ => g (p + t • W))) 0 = fderiv ℝ (fderiv ℝ g) p W W := by
  obtain ⟨h1, h2⟩ := line_deriv2 hg W
  have : deriv (fun t : ℝ => g (p + t • W)) =ᶠ[𝓝 0] fun t => fderiv ℝ g (p + t • W) W := by
    filter_upwards [h1] with t ht; exact ht.deriv
  rw [this.deriv_eq]; exact h2.deriv

theorem deriv2_comb {u v ku kv : ℝ → ℝ} {u2 v2 : ℝ} (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (ku t) t)
    (hku : HasDerivAt ku u2 0) (hv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt v (kv t) t)
    (hkv : HasDerivAt kv v2 0) (c : ℝ) :
    deriv (deriv (fun t => c * u t - v t)) 0 = c * u2 - v2 := by
  have : deriv (fun t => c * u t - v t) =ᶠ[𝓝 0] fun t => c * ku t - kv t := by
    filter_upwards [hu, hv] with t h1 h2; exact ((h1.const_mul c).sub h2).deriv
  rw [this.deriv_eq]; exact ((hku.const_mul c).sub hkv).deriv

/-- First and second derivative of `√(a + 2tb + t²c)` at `0`. -/
theorem sqrt_quad {a b c : ℝ} (ha : 0 < a) :
    (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t => Real.sqrt (a + 2 * t * b + t ^ 2 * c))
      ((2 * b + 2 * t * c) / (2 * Real.sqrt (a + 2 * t * b + t ^ 2 * c))) t) ∧
    HasDerivAt (fun t => (2 * b + 2 * t * c) / (2 * Real.sqrt (a + 2 * t * b + t ^ 2 * c)))
      ((c - b ^ 2 / a) / Real.sqrt a) 0 := by
  have hq : ∀ t : ℝ, HasDerivAt (fun t => a + 2 * t * b + t ^ 2 * c) (2 * b + 2 * t * c) t :=
    fun t => by
      have h1 := ((hasDerivAt_id t).const_mul 2).mul_const b
      have h2 := (hasDerivAt_pow 2 t).mul_const c
      have := (h1.const_add a).add h2
      convert this using 1
      · ext s; simp only [Pi.add_apply, id]
      · simp
  have hcont : Continuous (fun t : ℝ => a + 2 * t * b + t ^ 2 * c) := by fun_prop
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < a + 2 * t * b + t ^ 2 * c := by
    have := hcont.continuousAt (x := 0)
    exact this.eventually (lt_mem_nhds (by simpa using ha))
  refine ⟨?_, ?_⟩
  · filter_upwards [hpos] with t ht
    exact (hq t).sqrt ht.ne'
  · have hs := (hq 0).sqrt (by simp; exact ha.ne')
    have hden := hs.const_mul 2
    have hnum : HasDerivAt (fun t : ℝ => 2 * b + 2 * t * c) (2 * c) 0 := by
      have := (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const c).const_add (2 * b)
      convert this using 1 <;> simp
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have := hnum.div hden (by simp; exact hsa.ne')
    convert this using 1
    have e0 : a + 2 * 0 * b + 0 ^ 2 * c = a := by ring
    rw [e0]
    have e : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hsa' := hsa.ne'
    field_simp
    rw [e]; ring

end LocalCalderon.Thm21.Geom.C8.MT

noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.MT
open Matrix Filter Topology
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21

variable {n : ℕ}

/-- The `G`-norm on `E n`. -/
def nrm (G : Matrix (Fin n) (Fin n) ℝ) (v : E n) : ℝ := Real.sqrt (qd G (fun i => v i))

theorem contDiff_qd (G : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun q : P n => qd G (fun i => (q.1 - q.2) i)) := by
  unfold qd bf dotProduct mulVec dotProduct
  fun_prop

/-- First and second derivatives of `c ‖x - y‖_G - ρI(y)` in direction `W`. -/
theorem level_formula {G : Matrix (Fin n) (Fin n) ℝ} (hS : Gᵀ = G) (c : ℝ) {ρI : E n → ℝ}
    (hI : ContDiff ℝ ∞ ρI) {p : P n} (ha : 0 < qd G (fun i => (p.1 - p.2) i)) (W : P n) :
    fderiv ℝ (fun q : P n => c * nrm G (q.1 - q.2) - ρI q.2) p W =
      c * (bf G (fun i => (p.1 - p.2) i) (fun i => (W.1 - W.2) i) /
        Real.sqrt (qd G (fun i => (p.1 - p.2) i))) - fderiv ℝ ρI p.2 W.2 ∧
    fderiv ℝ (fderiv ℝ (fun q : P n => c * nrm G (q.1 - q.2) - ρI q.2)) p W W =
      c * ((qd G (fun i => (W.1 - W.2) i) - bf G (fun i => (p.1 - p.2) i)
        (fun i => (W.1 - W.2) i) ^ 2 / qd G (fun i => (p.1 - p.2) i)) /
        Real.sqrt (qd G (fun i => (p.1 - p.2) i))) - fderiv ℝ (fderiv ℝ ρI) p.2 W.2 W.2 := by
  set φ := fun q : P n => c * nrm G (q.1 - q.2) - ρI q.2 with hφ
  set w : Fin n → ℝ := fun i => (p.1 - p.2) i
  set h : Fin n → ℝ := fun i => (W.1 - W.2) i
  set a := qd G w
  set b := bf G w h
  set c' := qd G h
  have hφc : ContDiffAt ℝ 2 φ p := by
    have h1 : ContDiffAt ℝ 2 (fun q : P n => qd G (fun i => (q.1 - q.2) i)) p :=
      (contDiff_infty.mp (contDiff_qd G) 2).contDiffAt
    have h2 := h1.sqrt ha.ne'
    have h3 : ContDiffAt ℝ 2 (fun q : P n => ρI q.2) p :=
      ((contDiff_infty.mp hI 2).comp contDiff_snd).contDiffAt
    exact (h2.const_smul c).sub h3
  have hline : (fun t : ℝ => φ (p + t • W)) =
      fun t => c * Real.sqrt (a + 2 * t * b + t ^ 2 * c') - ρI (p.2 + t • W.2) := by
    funext t
    have e : (fun i => ((p + t • W).1 - (p + t • W).2) i) = w + t • h := by
      funext i; simp [w, h]; ring
    simp only [hφ, nrm, e, qd_add_smul G hS]
    rfl
  have hI2 : ContDiffAt ℝ 2 ρI p.2 := (contDiff_infty.mp hI 2).contDiffAt
  obtain ⟨hs1, hs2⟩ := sqrt_quad (b := b) (c := c') ha
  obtain ⟨hr1, hr2⟩ := line_deriv2 hI2 W.2
  obtain ⟨hp1, -⟩ := line_deriv2 hφc W
  constructor
  · have hA : HasDerivAt (fun t : ℝ => φ (p + t • W)) (fderiv ℝ φ p W) 0 := by
      have := hp1.self_of_nhds; simpa using this
    rw [hline] at hA
    have hB := ((hs1.self_of_nhds).const_mul c).sub (hr1.self_of_nhds)
    have := hA.unique hB
    rw [this]; simp
    left; field_simp
  · rw [← line_second hφc W, hline]
    rw [deriv2_comb hs1 hs2 hr1 hr2 c]

end LocalCalderon.Thm21.Geom.C8.MT

noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.MT
open Matrix Filter Topology
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21

variable {n : ℕ}

theorem mixedTest_of_MTB {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ} {ρ : P n → ℝ} {p : P n}
    (h : MTB (g₁ p.1) (g₂ p.2) (PG.rx ρ p) (PG.ry ρ p) (PG.QF g₁ g₂ ρ p)) :
    MixedTest g₁ g₂ ρ p := by
  rw [PG.mixedTest_iff]
  have e : ∀ (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n) (r : Fin n → ℝ),
      PG.aF g x r = aV (g x) r := by
    intro g x r; simp only [PG.aF, aV, PG.gInner_eq, bf, PG.grF_eq]
  simp only [e, PG.gInner_eq]
  exact h

theorem abs_gamma_term (u r : Fin n → ℝ) (Γf : Fin n → Fin n → Fin n → ℝ) {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hΓ : ∀ k i j, |Γf k i j| ≤ C) (hr : ∀ k, |r k| ≤ B) :
    |∑ i, ∑ j, u i * u j * ∑ k, Γf k i j * r k| ≤ (n : ℝ) ^ 3 * C * B * ‖u‖ ^ 2 := by
  have hk : ∀ i j, |∑ k, Γf k i j * r k| ≤ n * (C * B) := fun i j => by
    calc |∑ k, Γf k i j * r k| ≤ ∑ k, |Γf k i j * r k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, C * B := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul (hΓ k i j) (hr k) (abs_nonneg _) hC
      _ = n * (C * B) := by simp
  have ht : ∀ i j, |u i * u j * ∑ k, Γf k i j * r k| ≤ ‖u‖ ^ 2 * (n * (C * B)) := fun i j => by
    rw [abs_mul, abs_mul, sq]
    exact mul_le_mul (mul_le_mul (abs_le_norm u i) (abs_le_norm u j) (abs_nonneg _)
      (norm_nonneg _)) (hk i j) (abs_nonneg _) (by positivity)
  calc _ ≤ ∑ i, |∑ j, u i * u j * ∑ k, Γf k i j * r k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |u i * u j * ∑ k, Γf k i j * r k| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖u‖ ^ 2 * (n * (C * B)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = (n : ℝ) ^ 3 * C * B * ‖u‖ ^ 2 := by simp; ring

theorem norm_toLp_sq_le (v : Fin n → ℝ) : ‖(WithLp.toLp 2 v : E n)‖ ^ 2 ≤ n * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  calc ∑ i, ‖(WithLp.toLp 2 v : E n).ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
          have := abs_le_norm v i
          nlinarith [abs_nonneg (v i), sq_abs (v i)]
    _ = n * ‖v‖ ^ 2 := by simp

theorem norm_sq_le_coord (x : E n) : ‖x‖ ^ 2 ≤ n * ‖(fun i => x i : Fin n → ℝ)‖ ^ 2 := by
  simpa using norm_toLp_sq_le (fun i => x i)

theorem norm_coord_le (x : E n) : ‖(fun i => x i : Fin n → ℝ)‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have := PiLp.norm_apply_le x i
  simpa using this

theorem clm_expand (L : E n →L[ℝ] ℝ) (v : E n) : L v = ∑ i, v i * L (axis i) := by
  have hv : v = ∑ i, v i • axis i := by
    ext j; simp [axis, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-- Second-order Taylor bound on a ball. -/
theorem taylor_abs {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) {r C : ℝ}
    (hC : ∀ z ∈ Metric.ball (0 : E n) r, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) {x y : E n}
    (hx : x ∈ Metric.ball (0 : E n) r) (hy : y ∈ Metric.ball (0 : E n) r) :
    |f x - f y - fderiv ℝ f y (x - y)| ≤ C * ‖x - y‖ ^ 2 := by
  have hconv := convex_ball (0 : E n) r
  have hd1 : ∀ z, HasFDerivAt f (fderiv ℝ f z) z := fun z =>
    ((hf.differentiable (by simp)) z).hasFDerivAt
  have hd2 : ∀ z, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z := fun z =>
    ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) z).hasFDerivAt
  -- `‖Df z - Df y‖ ≤ C ‖z - y‖` on the ball
  have hlip : ∀ z ∈ Metric.ball (0 : E n) r, ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ C * ‖z - y‖ :=
    fun z hz => hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ => (hd2 w).hasFDerivWithinAt) hC hy hz
  -- the remainder `g z = f z - Df y z`
  set g := fun z => f z - fderiv ℝ f y z
  have hg : ∀ z, HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f y) z := fun z =>
    (hd1 z).sub (fderiv ℝ f y).hasFDerivAt
  have hseg : segment ℝ y x ⊆ Metric.ball (0 : E n) r := hconv.segment_subset hy hx
  have hbd : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ C * ‖x - y‖ := by
    intro z hz
    have h1 := hlip z (hseg hz)
    have h2 : ‖z - y‖ ≤ ‖x - y‖ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      have : a • y + b • x - y = b • (x - y) := by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      have : b ≤ 1 := by linarith
      nlinarith [norm_nonneg (x - y)]
    have hC0 : 0 ≤ C := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) y)) (hC y hy)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC0)
  have := (convex_segment y x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hg z).hasFDerivWithinAt) hbd (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  simp only [g, map_sub] at this
  have h3 : |f x - fderiv ℝ f y x - (f y - fderiv ℝ f y y)| ≤ C * ‖x - y‖ * ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using this
  rw [map_sub]
  have e : f x - f y - (fderiv ℝ f y x - fderiv ℝ f y y) =
      f x - fderiv ℝ f y x - (f y - fderiv ℝ f y y) := by ring
  rw [e, sq, ← mul_assoc]; exact h3

end LocalCalderon.Thm21.Geom.C8.MT

noncomputable section
namespace LocalCalderon.Thm21.Geom.C8.MT
open Matrix Filter Topology
open scoped ContDiff
open LocalCalderon LocalCalderon.Thm21

variable {n : ℕ}

theorem le_of_sq_le_one_add {x R : ℝ} (hx : 0 ≤ x) (hR : 0 ≤ R) (h : x ^ 2 ≤ R) : x ≤ 1 + R := by
  by_cases h1 : x ≤ 1
  · linarith
  · push Not at h1; nlinarith

theorem le_triple_sum (F : Fin n → Fin n → Fin n → ℝ) (hF : ∀ k i j, 0 ≤ F k i j) (k i j : Fin n) :
    F k i j ≤ ∑ k, ∑ i, ∑ j, F k i j := by
  have h1 : F k i j ≤ ∑ j, F k i j :=
    Finset.single_le_sum (f := fun j => F k i j) (fun j _ => hF k i j) (Finset.mem_univ j)
  have h2 : ∑ j, F k i j ≤ ∑ i, ∑ j, F k i j :=
    Finset.single_le_sum (f := fun i => ∑ j, F k i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hF k i j) (Finset.mem_univ i)
  have h3 : ∑ i, ∑ j, F k i j ≤ ∑ k, ∑ i, ∑ j, F k i j :=
    Finset.single_le_sum (f := fun k => ∑ i, ∑ j, F k i j)
      (fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hF k i j)
      (Finset.mem_univ k)
  linarith

theorem chord_small {N a r D s : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D) (hs : 0 ≤ s)
    (ha : a ≤ N * s ^ 2) (hs2 : s ≤ 2 * r) (hrd : r ≤ D / (2 * (N + 1))) : Real.sqrt a ≤ D := by
  have h1 : 2 * r * (N + 1) ≤ D := by
    have := (le_div_iff₀ (by positivity)).mp hrd; linarith
  have h2 : s * (N + 1) ≤ D := le_trans (mul_le_mul_of_nonneg_right hs2 (by linarith)) h1
  have h3 : (s * (N + 1)) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : N * s ^ 2 ≤ (s * (N + 1)) ^ 2 := by nlinarith [sq_nonneg s, sq_nonneg N]
  calc Real.sqrt a ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = D := Real.sqrt_sq hD

theorem eventually_abs_le {f : E n → ℝ} (hf : ContinuousAt f 0) :
    ∀ᶠ z in 𝓝 (0 : E n), |f z| ≤ |f 0| + 1 := by
  have := hf.eventually (Metric.closedBall_mem_nhds (f 0) one_pos)
  filter_upwards [this] with z hz
  rw [Real.dist_eq] at hz
  have := abs_sub_abs_le_abs_sub (f z) (f 0)
  linarith

theorem eventually_entry_close {g : E n → Matrix (Fin n) (Fin n) ℝ} {η : ℝ} (hη : 0 < η)
    (hc : ∀ i j, ContinuousAt (fun z => g z i j) 0) :
    ∀ᶠ z in 𝓝 (0 : E n), ∀ i j, |g z i j - g 0 i j| ≤ η := by
  rw [eventually_all]; intro i; rw [eventually_all]; intro j
  have := (hc i j).eventually (Metric.closedBall_mem_nhds (g 0 i j) hη)
  filter_upwards [this] with z hz
  simpa [Metric.mem_closedBall, Real.dist_eq] using hz

theorem bf_single (G : Matrix (Fin n) (Fin n) ℝ) (hS : Gᵀ = G) (w : Fin n → ℝ) (k : Fin n) :
    bf G w (fun i => (axis k : E n) i) = (G *ᵥ w) k := by
  rw [bf_symm G hS]
  have : (fun i => (axis k : E n) i) = Pi.single k 1 := by
    funext i; simp [axis, Pi.single_apply]
  rw [this]; unfold bf; simp

section level
variable {G : Matrix (Fin n) (Fin n) ℝ} (hS : Gᵀ = G) (c : ℝ) {ρI : E n → ℝ}
  (hI : ContDiff ℝ ∞ ρI) {p : P n} (ha : 0 < qd G (fun i => (p.1 - p.2) i)) {ρ : P n → ℝ}
  (hloc : ρ =ᶠ[𝓝 p] fun q => c * nrm G (q.1 - q.2) - ρI q.2)
include hS hI ha hloc

theorem level_rx : PG.rx ρ p = G *ᵥ (c • ((Real.sqrt (qd G (fun i => (p.1 - p.2) i)))⁻¹ •
    (fun i => (p.1 - p.2) i))) + 0 := by
  funext k
  unfold PG.rx
  rw [hloc.fderiv_eq, (level_formula hS c hI ha (ex k)).1]
  have e : (fun i => ((ex k : P n).1 - (ex k : P n).2) i) = fun i => (axis k : E n) i := by
    funext i; simp [ex]
  rw [e, bf_single G hS]
  simp only [ex, map_zero, sub_zero, Pi.add_apply, Pi.zero_apply, add_zero, mulVec_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem level_ry (hG : G.PosDef) : PG.ry ρ p = G *ᵥ (-(c • ((Real.sqrt (qd G (fun i => (p.1 - p.2) i)))⁻¹ •
    (fun i => (p.1 - p.2) i)) + G⁻¹ *ᵥ (fun i => fderiv ℝ ρI p.2 (axis i)))) + 0 := by
  funext k
  unfold PG.ry
  rw [hloc.fderiv_eq, (level_formula hS c hI ha (ey k)).1]
  have e : (fun i => ((ey k : P n).1 - (ey k : P n).2) i) = -(fun i => (axis k : E n) i) := by
    funext i; simp [ey]
  rw [e, bf_neg_right, bf_single G hS]
  simp only [ey, mulVec_neg, mulVec_add, mulVec_smul, mulVec_inv_mulVec hG, Pi.add_apply,
    Pi.neg_apply, Pi.zero_apply, add_zero, Pi.smul_apply, smul_eq_mul]
  ring

theorem level_QF (hρ : ContDiff ℝ ∞ ρ) (g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) :
    PG.QF g₁ g₂ ρ p u v = c / Real.sqrt (qd G (fun i => (p.1 - p.2) i)) *
        pq G ((Real.sqrt (qd G (fun i => (p.1 - p.2) i)))⁻¹ • (fun i => (p.1 - p.2) i)) (u - v)
      - fderiv ℝ (fderiv ℝ ρI) p.2 (WithLp.toLp 2 v) (WithLp.toLp 2 v)
      - (∑ i, ∑ j, u i * u j * ∑ k, christoffel g₁ p.1 k i j * PG.rx ρ p k)
      - ∑ i, ∑ j, v i * v j * ∑ k, christoffel g₂ p.2 k i j * PG.ry ρ p k := by
  have hess := PG.hess_rho_expand hρ g₁ g₂ p (WithLp.toLp 2 u, WithLp.toLp 2 v)
  have hl := (level_formula hS c hI ha (WithLp.toLp 2 u, WithLp.toLp 2 v)).2
  rw [hloc.fderiv.fderiv_eq] at hess
  rw [hl] at hess
  simp only [PiLp.toLp_apply] at hess
  have e : (fun i => ((WithLp.toLp 2 u : E n) - WithLp.toLp 2 v) i) = u - v := by
    funext i; simp
  simp only [e] at hess
  have e2 : (fun i => (u - v) i) = u - v := rfl
  rw [e2] at hess
  have hu : (fun i => (WithLp.toLp 2 u : E n) i) = u := by funext i; simp
  have hv : (fun i => (WithLp.toLp 2 v : E n) i) = v := by funext i; simp
  rw [hu, hv] at hess
  set a := qd G (fun i => (p.1 - p.2) i)
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have key : c / Real.sqrt a * pq G ((Real.sqrt a)⁻¹ • (fun i => (p.1 - p.2) i)) (u - v) =
      c * ((qd G (u - v) - bf G (fun i => (p.1 - p.2) i) (u - v) ^ 2 / a) / Real.sqrt a) := by
    unfold pq pb; rw [bf_smul_left]; unfold qd
    obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt a := ⟨_, rfl⟩
    rw [← ht] at hsa hs0 ⊢
    rw [← hsa]; field_simp
  rw [key]; linarith

end level

/-- **MixedTest at positive levels.**  Let `G₀ = g₁(0) = g₂(0)`, `0 < δ ≤ A`.  There is `r > 0`
such that for every level `c ∈ [δ, A]` and every smooth `ρ` agreeing near `p` with
`c ‖x - y‖_{G₀} - ρ_I(y)`, `MixedTest g₁ g₂ ρ p` holds at every `p = (x, y)` with `‖x‖, ‖y‖ < r`,
`x ≠ y` and `ρ_I(y) ≤ ρ_I(x)`. -/
theorem mixedTest_level (I : Interface n) {g₁ g₂ : E n → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : SmoothElliptic (I.U : Set (E n)) g₁) (hg₂ : SmoothElliptic (I.U : Set (E n)) g₂)
    (h0 : g₁ 0 = g₂ 0) {δ A : ℝ} (hδ : 0 < δ) (hδA : δ ≤ A) :
    ∃ r > 0, ∀ (c : ℝ) (ρ : P n → ℝ) (p : P n), δ ≤ c → c ≤ A → ContDiff ℝ ∞ ρ →
      ‖p.1‖ < r → ‖p.2‖ < r → p.1 ≠ p.2 → I.ρ p.2 ≤ I.ρ p.1 →
      ρ =ᶠ[𝓝 p] (fun q => c * nrm (g₁ 0) (q.1 - q.2) - I.ρ q.2) → MixedTest g₁ g₂ ρ p := by
  classical
  set G₀ := g₁ 0 with hG₀def
  have hU : IsOpen (I.U : Set (E n)) := I.U.isOpen
  have h0U : (0 : E n) ∈ (I.U : Set (E n)) := I.zero_mem
  have hG₀ : G₀.PosDef := hg₁.2 0 h0U
  have hS₀ := transpose_eq_of_posDef hG₀
  have hP₀ := qd_nonneg_of_posDef hG₀
  obtain ⟨R₀, hR₀, hl₀⟩ := posdef_lower hG₀
  set M₀ := ∑ k, ∑ l, |G₀ k l| with hM₀
  have hM₀0 : 0 ≤ M₀ := hM₀ ▸ sum_abs_nonneg G₀
  have hG₀M : ∀ i j, |G₀ i j| ≤ M₀ := hM₀ ▸ entry_le_sum G₀
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- the gradient of the interface
  set β : E n → Fin n → ℝ := fun z i => fderiv ℝ I.ρ z (axis i) with hβ
  set γ : E n → Fin n → ℝ := fun z => G₀⁻¹ *ᵥ β z with hγ
  have hGγ : ∀ z, G₀ *ᵥ γ z = β z := fun z => mulVec_inv_mulVec hG₀ (β z)
  have hγ0 : γ 0 ≠ 0 := by
    intro h
    apply I.regular
    ext v
    rw [clm_expand]
    have hb : β 0 = 0 := by rw [← hGγ 0, h, mulVec_zero]
    show _ = (0 : ℝ)
    refine Finset.sum_eq_zero fun i _ => ?_
    have : β 0 i = 0 := by rw [hb]; rfl
    simp only [hβ] at this; rw [this, mul_zero]
  have hq₀ : 0 < qd G₀ (γ 0) := by
    have := hG₀.dotProduct_mulVec_pos hγ0; simpa [qd, bf] using this
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = qd G₀ (γ 0) / 2 := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ x : ℝ, x = 2 * qd G₀ (γ 0) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκΓ : κ ≤ Γ := by rw [hκ, hΓ]; linarith
  -- uniform bounds near `0`
  obtain ⟨CΓ, hCΓ⟩ : ∃ x : ℝ, x = 1 + ∑ k, ∑ i, ∑ j, (|christoffel g₁ 0 k i j| + |christoffel g₂ 0 k i j|) := ⟨_, rfl⟩
  have hCΓ0 : 0 ≤ CΓ := by
    rw [hCΓ]
    have : 0 ≤ ∑ k, ∑ i, ∑ j, (|christoffel g₁ 0 k i j| + |christoffel g₂ 0 k i j|) :=
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  obtain ⟨CI, hCI⟩ : ∃ x : ℝ, x = 1 + ‖fderiv ℝ (fderiv ℝ I.ρ) 0‖ := ⟨_, rfl⟩
  have hCI0 : 0 ≤ CI := by rw [hCI]; positivity
  obtain ⟨Bω, hBω⟩ : ∃ x : ℝ, x = 1 + R₀ := ⟨_, rfl⟩
  obtain ⟨Bγ, hBγ⟩ : ∃ x : ℝ, x = 1 + R₀ * Γ := ⟨_, rfl⟩
  obtain ⟨Brx, hBrx⟩ : ∃ x : ℝ, x = n * M₀ * (A * Bω) := ⟨_, rfl⟩
  obtain ⟨Bry, hBry⟩ : ∃ x : ℝ, x = n * M₀ * (A * Bω + Bγ) := ⟨_, rfl⟩
  have hA0 : 0 < A := lt_of_lt_of_le hδ hδA
  have hR₀0 : 0 ≤ R₀ := hR₀.le
  have hBω0 : 0 ≤ Bω := by rw [hBω]; positivity
  have hΓ0 : 0 ≤ Γ := by rw [hΓ]; positivity
  have hBγ0 : 0 ≤ Bγ := by rw [hBγ]; positivity
  have hBrx0 : 0 ≤ Brx := by rw [hBrx]; exact mul_nonneg (mul_nonneg hn0 hM₀0) (mul_nonneg hA0.le hBω0)
  have hBry0 : 0 ≤ Bry := by rw [hBry]; exact mul_nonneg (mul_nonneg hn0 hM₀0) (add_nonneg (mul_nonneg hA0.le hBω0) hBγ0)
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = (n : ℝ) ^ 3 * CΓ * (Brx + Bry) + n * CI := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨η₀, hη₀, d₀, hd₀, hC⟩ := lemC hG₀ hδ hδA hκ0 hκΓ hK0
  -- continuity
  have hc₁ : ∀ i j, ContinuousAt (fun z => g₁ z i j) 0 := fun i j =>
    ((hg₁.1 i j).continuousOn).continuousAt (hU.mem_nhds h0U)
  have hc₂ : ∀ i j, ContinuousAt (fun z => g₂ z i j) 0 := fun i j =>
    ((hg₂.1 i j).continuousOn).continuousAt (hU.mem_nhds h0U)
  have hG₂0 : (g₂ 0).PosDef := hg₂.2 0 h0U
  have hci₁ := PG.continuousAt_inv_matrix hG₀ hc₁
  have hci₂ := PG.continuousAt_inv_matrix hG₂0 hc₂
  have hcD1 : Continuous (fderiv ℝ I.ρ) := I.smooth.continuous_fderiv (by simp)
  have hcD2 : Continuous (fderiv ℝ (fderiv ℝ I.ρ)) :=
    (I.smooth.fderiv_right (m := 1) (by simp)).continuous_fderiv (by simp)
  have hcq : Continuous (fun z => qd G₀ (γ z)) := by
    simp only [hγ, hβ, qd, bf, dotProduct, mulVec]
    fun_prop
  have ev1 := eventually_entry_close hη₀ hc₁
  have ev2 := eventually_entry_close (g := fun z => (g₁ z)⁻¹) hη₀ hci₁
  have ev3 := eventually_entry_close hη₀ hc₂
  have ev4 := eventually_entry_close (g := fun z => (g₂ z)⁻¹) hη₀ hci₂
  have ev5 : ∀ᶠ z in 𝓝 (0 : E n), κ < qd G₀ (γ z) ∧ qd G₀ (γ z) < Γ :=
    hcq.continuousAt.eventually (Ioo_mem_nhds (by rw [hκ]; linarith)
      (by rw [hΓ]; linarith))
  have ev6 : ∀ᶠ z in 𝓝 (0 : E n), ∀ k i j, |christoffel g₁ z k i j| ≤ CΓ ∧
      |christoffel g₂ z k i j| ≤ CΓ := by
    rw [eventually_all]; intro k; rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have a1 := eventually_abs_le (PG.continuousAt_christoffel hU hg₁ h0U k i j)
    have a2 := eventually_abs_le (PG.continuousAt_christoffel hU hg₂ h0U k i j)
    have t := le_triple_sum (fun k i j => |christoffel g₁ 0 k i j| + |christoffel g₂ 0 k i j|)
      (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) k i j
    have w1 := abs_nonneg (christoffel g₁ 0 k i j)
    have w2 := abs_nonneg (christoffel g₂ 0 k i j)
    filter_upwards [a1, a2] with z h1 h2
    rw [hCΓ]
    constructor <;> linarith
  have ev7 : ∀ᶠ z in 𝓝 (0 : E n), ‖fderiv ℝ (fderiv ℝ I.ρ) z‖ ≤ CI := by
    have := eventually_abs_le (f := fun z => ‖fderiv ℝ (fderiv ℝ I.ρ) z‖)
      (((continuous_norm (E := E n →L[ℝ] E n →L[ℝ] ℝ)).comp hcD2).continuousAt)
    filter_upwards [this] with z hz
    have e1 := le_abs_self ‖fderiv ℝ (fderiv ℝ I.ρ) z‖
    have e2 : |‖fderiv ℝ (fderiv ℝ I.ρ) 0‖| = ‖fderiv ℝ (fderiv ℝ I.ρ) 0‖ :=
      abs_of_nonneg (norm_nonneg (E := E n →L[ℝ] E n →L[ℝ] ℝ) _)
    rw [hCI]; linarith
  have ev8 : ∀ᶠ z in 𝓝 (0 : E n), z ∈ (I.U : Set (E n)) := hU.mem_nhds h0U
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.mp
    (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and (ev7.and ev8)))))))
  -- the radius
  obtain ⟨dmax, hdmax⟩ : ∃ x : ℝ, x = min d₀ (η₀ / (CI * n * R₀ + 1)) := ⟨_, rfl⟩
  have hdmax0 : 0 < dmax := by
    rw [hdmax]
    have : 0 < η₀ / (CI * n * R₀ + 1) := by positivity
    exact lt_min hd₀ this
  obtain ⟨r, hr⟩ : ∃ x : ℝ, x = min r₁ (dmax / (2 * ((n : ℝ) * (n * M₀) + 1))) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ lt_min hr₁ (by positivity)
  refine ⟨r, hr0, ?_⟩
  intro c ρ p hc hcA hρ hx hy hxy hlow hloc
  have hrr₁ : r ≤ r₁ := hr ▸ min_le_left _ _
  have hrd : r ≤ dmax / (2 * ((n : ℝ) * (n * M₀) + 1)) := hr ▸ min_le_right _ _
  have hdd₀ : dmax ≤ d₀ := hdmax ▸ min_le_left _ _
  have hdη : dmax ≤ η₀ / (CI * n * R₀ + 1) := hdmax ▸ min_le_right _ _
  obtain ⟨x, y⟩ := p
  simp only at hx hy hxy hlow
  obtain ⟨h1x, h2x, -, -, -, hΓx, -, hUx⟩ := hball (show dist x 0 < r₁ by
    rw [dist_zero_right]; linarith)
  obtain ⟨-, -, h3y, h4y, h5y, hΓy, h7y, hUy⟩ := hball (show dist y 0 < r₁ by
    rw [dist_zero_right]; linarith)
  -- the chord
  set w : Fin n → ℝ := fun i => (x - y) i with hw
  have hw0 : w ≠ 0 := by
    intro h; apply hxy
    have : x - y = 0 := by
      ext i; have := congrFun h i; simpa [hw] using this
    exact sub_eq_zero.mp this
  obtain ⟨a, ha⟩ : ∃ t : ℝ, t = qd G₀ w := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]; have := hG₀.dotProduct_mulVec_pos hw0; simpa [qd, bf] using this
  obtain ⟨d, hd⟩ : ∃ t : ℝ, t = Real.sqrt a := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ Real.sqrt_pos.mpr ha0
  have hdd : d ^ 2 = a := by rw [hd, Real.sq_sqrt ha0.le]
  obtain ⟨om, hom⟩ : ∃ t : Fin n → ℝ, t = d⁻¹ • w := ⟨_, rfl⟩
  have hqω : qd G₀ om = 1 := by
    rw [hom, qd_smul, ← ha, ← hdd]; field_simp
  -- size of the chord
  have hwn : ‖w‖ ≤ ‖x - y‖ := norm_coord_le (x - y)
  have hxyn : ‖x - y‖ < 2 * r := by
    have := norm_sub_le x y; linarith
  have hdmax' : d ≤ dmax := by
    have h1 : a ≤ n * (n * M₀) * ‖w‖ ^ 2 := ha ▸ qd_le hM₀0 hG₀M w
    rw [hd]
    exact chord_small (by positivity) hdmax0.le (norm_nonneg _) h1 (by linarith) hrd
  -- the interface slope along the chord
  have hball' : ∀ z ∈ Metric.ball (0 : E n) r₁, ‖fderiv ℝ (fderiv ℝ I.ρ) z‖ ≤ CI :=
    fun z hz => (hball hz).2.2.2.2.2.2.1
  have hxb : x ∈ Metric.ball (0 : E n) r₁ := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hyb : y ∈ Metric.ball (0 : E n) r₁ := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have htay := taylor_abs I.smooth hball' hxb hyb
  have hbw : bf G₀ w (γ y) = fderiv ℝ I.ρ y (x - y) := by
    rw [clm_expand (fderiv ℝ I.ρ y) (x - y)]
    unfold bf; rw [hGγ y]; simp only [hβ, dotProduct, hw]
  have hxy2 : ‖x - y‖ ^ 2 ≤ n * R₀ * d ^ 2 := by
    have h1 := norm_sq_le_coord (x - y)
    have h2 := hl₀ w
    rw [hdd, ha]
    calc ‖x - y‖ ^ 2 ≤ n * ‖w‖ ^ 2 := h1
      _ ≤ n * (R₀ * qd G₀ w) := mul_le_mul_of_nonneg_left h2 hn0
      _ = _ := by ring
  have hlam : -η₀ ≤ bf G₀ om (γ y) := by
    rw [hom, bf_smul_left, hbw]
    have t1 := (abs_le.mp htay).2
    have hCnR : 0 ≤ CI * n * R₀ := by positivity
    have t2 : CI * ‖x - y‖ ^ 2 ≤ CI * (n * R₀ * d ^ 2) := mul_le_mul_of_nonneg_left hxy2 hCI0
    have t3 : (CI * n * R₀ + 1) * d ≤ η₀ := by
      have := (le_div_iff₀ (by positivity)).mp (le_trans hdmax' hdη); linarith
    have t4 : -(CI * n * R₀ * d ^ 2) ≤ fderiv ℝ I.ρ y (x - y) := by
      have : CI * (n * R₀ * d ^ 2) = CI * n * R₀ * d ^ 2 := by ring
      linarith
    have t5 : d⁻¹ * fderiv ℝ I.ρ y (x - y) ≥ d⁻¹ * (-(CI * n * R₀ * d ^ 2)) :=
      mul_le_mul_of_nonneg_left t4 (inv_nonneg.mpr hd0.le)
    have t6 : d⁻¹ * (-(CI * n * R₀ * d ^ 2)) = -(CI * n * R₀ * d) := by field_simp
    nlinarith
  -- first derivatives and the form
  have ha' : 0 < qd G₀ (fun i => ((x, y).1 - (x, y).2) i) := ha ▸ ha0
  have hrx : PG.rx ρ (x, y) = G₀ *ᵥ (c • om) + 0 := by
    rw [level_rx hS₀ c I.smooth ha' hloc, hom, hd, ha]
  have hry : PG.ry ρ (x, y) = G₀ *ᵥ (-(c • om + γ y)) + 0 := by
    rw [level_ry hS₀ c I.smooth ha' hloc hG₀, hom, hd, ha]
  have homn : ‖om‖ ≤ Bω := by
    rw [hBω]; apply le_of_sq_le_one_add (norm_nonneg _) hR₀0
    have := hl₀ om; rw [hqω] at this; linarith
  have hγn : ‖γ y‖ ≤ Bγ := by
    rw [hBγ]; apply le_of_sq_le_one_add (norm_nonneg _) (by positivity)
    have := hl₀ (γ y)
    have := mul_le_mul_of_nonneg_left h5y.2.le hR₀0
    linarith
  have hcn : ‖c • om‖ ≤ A * Bω := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hδ hc)]
    exact mul_le_mul hcA homn (norm_nonneg _) hA0.le
  have hrxb : ∀ k, |PG.rx ρ (x, y) k| ≤ Brx := by
    intro k; rw [hrx, add_zero, hBrx]
    refine le_trans (abs_le_norm _ k) (le_trans (norm_mulVec_le hM₀0 hG₀M _) ?_)
    exact mul_le_mul_of_nonneg_left hcn (by positivity)
  have hryb : ∀ k, |PG.ry ρ (x, y) k| ≤ Bry := by
    intro k; rw [hry, add_zero, hBry]
    refine le_trans (abs_le_norm _ k) (le_trans (norm_mulVec_le hM₀0 hG₀M _) ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [norm_neg]
    exact le_trans (norm_add_le _ _) (add_le_add hcn hγn)
  have hQ : ∀ u v, c / d * pq G₀ om (u - v) - (K + η₀ / d) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      PG.QF g₁ g₂ ρ (x, y) u v := by
    intro u v
    have hq : PG.QF g₁ g₂ ρ (x, y) u v = c / d * pq G₀ om (u - v)
        - fderiv ℝ (fderiv ℝ I.ρ) y (WithLp.toLp 2 v) (WithLp.toLp 2 v)
        - (∑ i, ∑ j, u i * u j * ∑ k, christoffel g₁ x k i j * PG.rx ρ (x, y) k)
        - ∑ i, ∑ j, v i * v j * ∑ k, christoffel g₂ y k i j * PG.ry ρ (x, y) k := by
      rw [hom, hd, ha]; exact level_QF hS₀ c I.smooth ha' hloc hρ g₁ g₂ u v
    have t1 := abs_gamma_term u _ (christoffel g₁ x) hCΓ0 hBrx0 (fun k i j => (hΓx k i j).1) hrxb
    have t2 := abs_gamma_term v _ (christoffel g₂ y) hCΓ0 hBry0 (fun k i j => (hΓy k i j).2) hryb
    have t3 : |fderiv ℝ (fderiv ℝ I.ρ) y (WithLp.toLp 2 v) (WithLp.toLp 2 v)| ≤ CI * (n * ‖v‖ ^ 2) := by
      rw [← Real.norm_eq_abs]
      refine le_trans (ContinuousLinearMap.le_opNorm₂ _ _ _) ?_
      have := norm_toLp_sq_le v
      rw [mul_assoc, ← sq]
      exact mul_le_mul h7y this (sq_nonneg _) hCI0
    have a1 := (abs_le.mp t1).2
    have a2 := (abs_le.mp t2).2
    have a3 := (abs_le.mp t3).2
    have hu2 := sq_nonneg ‖u‖
    have hv2 := sq_nonneg ‖v‖
    have hηd : 0 ≤ η₀ / d * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by positivity
    have hn3 : 0 ≤ (n : ℝ) ^ 3 * CΓ := by positivity
    have b1 : (n : ℝ) ^ 3 * CΓ * Bry * ‖u‖ ^ 2 ≥ 0 := by positivity
    have b2 : (n : ℝ) ^ 3 * CΓ * Brx * ‖v‖ ^ 2 ≥ 0 := by positivity
    have b3 : n * CI * ‖u‖ ^ 2 ≥ 0 := by positivity
    have eK : (K + η₀ / d) * (‖u‖ ^ 2 + ‖v‖ ^ 2) =
        (n : ℝ) ^ 3 * CΓ * Brx * ‖u‖ ^ 2 + (n : ℝ) ^ 3 * CΓ * Bry * ‖u‖ ^ 2 +
        (n : ℝ) ^ 3 * CΓ * Brx * ‖v‖ ^ 2 + (n : ℝ) ^ 3 * CΓ * Bry * ‖v‖ ^ 2 +
        n * CI * ‖u‖ ^ 2 + CI * (n * ‖v‖ ^ 2) + η₀ / d * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      rw [hK]; ring
    rw [hq, eK]
    linarith
  have hmtb := hC (g₁ x) (g₂ y) om (γ y) 0 0 c d η₀ (PG.QF g₁ g₂ ρ (x, y)) (hg₁.2 x hUx)
    (hg₂.2 y hUy) hqω h5y.1.le h5y.2.le hc hcA hη₀.le le_rfl hlam h1x h2x
    (by rw [h0]; exact h3y) (by rw [h0]; exact h4y) (by simp [hη₀.le]) (by simp [hη₀.le])
    hd0 (le_trans hdmax' hdd₀) hQ
  rw [← hrx, ← hry] at hmtb
  exact mixedTest_of_MTB hmtb


end LocalCalderon.Thm21.Geom.C8.MT
